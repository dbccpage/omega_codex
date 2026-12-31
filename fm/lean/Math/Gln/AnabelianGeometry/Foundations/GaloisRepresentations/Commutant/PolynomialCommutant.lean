import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.NoHalfDimensionalSubspace
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.StableSpanCommutant

set_option maxHeartbeats 800000 in
theorem commutant {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    {P : A → Prop} {e : A → Module.End K E} (hRB : RBh K E A P e) (g' : A → Module.End K V)
    (hg : ∀ σ, P σ → Function.Bijective (g' σ)) (a : Module.End K V) (G0 : Set (Module.End K V)) (hP : ∀ σ, P σ → g' σ ∈ G0)
    (hG0a : ∀ x ∈ G0, Commute x a)
    (SL : Submodule K (V →ₗ[K] E)) (hSLe : ∀ j ∈ SL, ∀ σ, P σ → j ∘ₗ g' σ = e σ ∘ₗ j) (D : ℕ) (hD : 0 < D)
    (hSL : Module.finrank K SL = 4 * D) (hV : Module.finrank K V = 2 * D)
    (q : Polynomial K) (hq : Irreducible q) (haq : Polynomial.aeval a q = 0) (hqD : q.natDegree = D)
    (hNo : ∀ W : Submodule K V, (∀ w ∈ W, a w ∈ W) → (∀ x ∈ G0, ∀ w ∈ W, x w ∈ W) → Module.finrank K W ≠ D)
    (h3 : ∀ η : Module.End K V, Commute η a → (∀ x ∈ G0, Commute η x) → (∀ j ∈ SL, j ∘ₗ η ∈ SL) →
      ∃ c : Polynomial K, ∀ j ∈ SL, j ∘ₗ η = j ∘ₗ Polynomial.aeval a c) :
    ∀ η : Module.End K V, Commute η a → (∀ x ∈ G0, Commute η x) → ∃ c : Polynomial K, η = Polynomial.aeval a c := by
  intro η hηa hηG
  haveI : Module.Finite K SL := Module.finite_of_finrank_pos (by rw [hSL]; omega)
  have hjη : ∀ j ∈ SL, j ∘ₗ η ∈ SL := by
    intro j hj
    let U := SL ⊔ Submodule.span K {j ∘ₗ η}
    have hUe : U ≤ eqv P e g' := by
      refine sup_le (fun x hx => (mem_eqv P e g' x).2 (hSLe x hx)) (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_))
      rw [SetLike.mem_coe, mem_eqv]
      intro σ hσ
      have hc : η ∘ₗ g' σ = g' σ ∘ₗ η := (hηG _ (hP σ hσ)).eq
      rw [LinearMap.comp_assoc, hc, ← LinearMap.comp_assoc, hSLe j hj σ hσ, LinearMap.comp_assoc]
    have hU := finrank_equivariant_le_two_mul_finrank hRB g' hg U (fun x hx => hUe hx)
    have heq : SL = U := Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [hSL]; omega)
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := h3 η hηa hηG hjη
  have hδa : Commute (η - Polynomial.aeval a c) a := hηa.sub_left (PadicSections.G.AdjoinRootFinrank.comm_aeval a a (Commute.refl a) c).symm
  have hδG : ∀ x ∈ G0, Commute (η - Polynomial.aeval a c) x := fun x hx =>
    (hηG x hx).sub_left (PadicSections.G.AdjoinRootFinrank.comm_aeval a x (hG0a x hx) c).symm
  have hjδ : ∀ j ∈ SL, j ∘ₗ (η - Polynomial.aeval a c) = 0 := by
    intro j hj; rw [LinearMap.comp_sub, hc j hj, sub_self]
  let W := LinearMap.ker (η - Polynomial.aeval a c)
  have hWa : ∀ w ∈ W, a w ∈ W := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := LinearMap.congr_fun hδa.eq w
    rw [Module.End.mul_apply, Module.End.mul_apply, hw, map_zero] at this
    exact this
  have hWG : ∀ x ∈ G0, ∀ w ∈ W, x w ∈ W := by
    intro x hx w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := LinearMap.congr_fun (hδG x hx).eq w
    rw [Module.End.mul_apply, Module.End.mul_apply, hw, map_zero] at this
    exact this
  obtain ⟨t, ht⟩ := dvd_stable q hq a haq W hWa
  rw [hqD] at ht
  have hle : Module.finrank K W ≤ 2 * D := hV ▸ Submodule.finrank_le W
  have ht2 : t ≤ 2 := by
    rw [ht] at hle
    exact Nat.le_of_mul_le_mul_left (by linarith) hD
  interval_cases t
  · exfalso
    have hW0 : W = ⊥ := Submodule.finrank_eq_zero.1 (by rw [ht]; ring)
    have hinj : Function.Injective (η - Polynomial.aeval a c) := LinearMap.ker_eq_bot.1 hW0
    have hsurj := LinearMap.injective_iff_surjective.1 hinj
    have hSL0 : SL = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro j hj
      refine LinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := hsurj v
      have := LinearMap.congr_fun (hjδ j hj) u
      simpa using this
    rw [hSL0, finrank_bot] at hSL
    omega
  · exact absurd (by rw [ht]; ring) (hNo W hWa hWG)
  · have hWt : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [ht, hV]; ring)
    exact ⟨c, sub_eq_zero.1 (LinearMap.ker_eq_top.1 hWt)⟩
end PadicSections.G.StableSpanCommutant
