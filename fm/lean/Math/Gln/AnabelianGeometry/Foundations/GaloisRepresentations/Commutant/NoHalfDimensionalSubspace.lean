import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Commutant.StableSubspaceDimension
noncomputable section
open Classical
set_option linter.style.haveILetI false
namespace PadicSections.G.StableSpanCommutant

def RBh (K E A : Type) [Field K] [AddCommGroup E] [Module K E] (P : A → Prop) (e : A → Module.End K E) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module K M] [FiniteDimensional K M] (I : Type) [Fintype I] (h : A → Module.End K M)
    (j : I → M →ₗ[K] E), (∀ σ, P σ → Function.Bijective (h σ)) → (∀ i σ, P σ → j i ∘ₗ h σ = e σ ∘ₗ j i) →
    LinearIndependent K j → Fintype.card I ≤ 2 * Module.finrank K M

theorem finrank_equivariant_le_two_mul_finrank {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    {P : A → Prop} {e : A → Module.End K E} (hRB : RBh K E A P e) (g' : A → Module.End K V)
    (hg : ∀ σ, P σ → Function.Bijective (g' σ)) (U : Submodule K (V →ₗ[K] E)) [Module.Finite K U]
    (hU : ∀ j ∈ U, ∀ σ, P σ → j ∘ₗ g' σ = e σ ∘ₗ j) : Module.finrank K U ≤ 2 * Module.finrank K V := by
  let b := Module.finBasis K U
  have := hRB V (Fin (Module.finrank K U)) g' (fun i => (b i : V →ₗ[K] E)) hg (fun i σ hσ => hU _ (b i).2 σ hσ)
    (b.linearIndependent.map' U.subtype (Submodule.ker_subtype U))
  simpa using this

def eqv {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    (P : A → Prop) (e : A → Module.End K E) (g' : A → Module.End K V) : Submodule K (V →ₗ[K] E) where
  carrier := {j | ∀ σ, P σ → j ∘ₗ g' σ = e σ ∘ₗ j}
  add_mem' := by
    intro x y hx hy σ hσ
    rw [LinearMap.add_comp, LinearMap.comp_add, hx σ hσ, hy σ hσ]
  zero_mem' := by
    intro σ _
    rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := by
    intro c x hx σ hσ
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hx σ hσ]

theorem mem_eqv {K V E A : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E]
    (P : A → Prop) (e : A → Module.End K E) (g' : A → Module.End K V) (j : V →ₗ[K] E) :
    j ∈ eqv P e g' ↔ ∀ σ, P σ → j ∘ₗ g' σ = e σ ∘ₗ j := Iff.rfl

set_option maxHeartbeats 800000 in
theorem no_line {K V E A ι4 : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup E] [Module K E]
    {P : A → Prop} {e : A → Module.End K E} (hRB : RBh K E A P e) (g' : A → Module.End K V)
    (hg : ∀ σ, P σ → Function.Bijective (g' σ)) (a : Module.End K V) (G0 : Set (Module.End K V)) (hP : ∀ σ, P σ → g' σ ∈ G0)
    (SL : Submodule K (V →ₗ[K] E)) (hSLe : ∀ j ∈ SL, ∀ σ, P σ → j ∘ₗ g' σ = e σ ∘ₗ j) (D : ℕ) (hD : 0 < D)
    (hSL : Module.finrank K SL = 4 * D) (hV : Module.finrank K V = 2 * D)
    (gE : ι4 → Module.End K E) (s : ι4 → Module.End K V) (hs : ∀ i, s i = 1 ∨ s i ∈ G0)
    (hsimp : ∀ N ≤ SL, (∀ j ∈ N, j ∘ₗ a ∈ N ∧ ∀ i, gE i ∘ₗ j ∘ₗ s i ∈ N) → N = ⊥ ∨ N = SL)
    (hSLa : ∀ j ∈ SL, j ∘ₗ a ∈ SL) (hSLT : ∀ j ∈ SL, ∀ i, gE i ∘ₗ j ∘ₗ s i ∈ SL)
    (W : Submodule K V) (hWa : ∀ w ∈ W, a w ∈ W) (hWG : ∀ x ∈ G0, ∀ w ∈ W, x w ∈ W) : Module.finrank K W ≠ D := by
  intro hWD
  haveI : Module.Finite K SL := Module.finite_of_finrank_pos (by rw [hSL]; omega)
  let N := SL ⊓ LinearMap.ker (LinearMap.lcomp K E W.subtype)
  have hmemN : ∀ j, j ∈ N ↔ j ∈ SL ∧ ∀ w ∈ W, j w = 0 := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun w hw => ?_⟩
      have := LinearMap.congr_fun (LinearMap.mem_ker.1 h2) ⟨w, hw⟩
      simpa using this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)⟩
      simpa using h2 w.1 w.2
  have hsW : ∀ i, ∀ w ∈ W, s i w ∈ W := by
    intro i w hw
    rcases hs i with h1 | h1
    · rw [h1]; exact hw
    · exact hWG _ h1 w hw
  have hN : ∀ j ∈ N, j ∘ₗ a ∈ N ∧ ∀ i, gE i ∘ₗ j ∘ₗ s i ∈ N := by
    intro j hj
    rw [hmemN] at hj
    refine ⟨(hmemN _).2 ⟨hSLa j hj.1, fun w hw => ?_⟩, fun i => (hmemN _).2 ⟨hSLT j hj.1 i, fun w hw => ?_⟩⟩
    · rw [LinearMap.comp_apply]; exact hj.2 _ (hWa w hw)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hj.2 _ (hsW i w hw), map_zero]
  have hstab : ∀ σ, P σ → ∀ w ∈ W, g' σ w ∈ W := fun σ hσ => hWG _ (hP σ hσ)
  let b := Module.finBasis K SL
  rcases hsimp N inf_le_left hN with h0 | h1
  ·
    let hW : A → Module.End K W := fun σ => if hσ : ∀ w ∈ W, g' σ w ∈ W then (g' σ).restrict hσ else 0
    have hbij : ∀ σ, P σ → Function.Bijective (hW σ) := by
      intro σ hσ
      have hinj : Function.Injective (hW σ) := by
        intro x y hxy
        simp only [hW, dif_pos (hstab σ hσ)] at hxy
        apply Subtype.ext
        apply (hg σ hσ).1
        have := congrArg Subtype.val hxy
        simpa [LinearMap.restrict_apply] using this
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    let R : SL →ₗ[K] (W →ₗ[K] E) := (LinearMap.lcomp K E W.subtype) ∘ₗ SL.subtype
    have hker : LinearMap.ker R = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have hxN : (x : V →ₗ[K] E) ∈ N := ⟨x.2, LinearMap.mem_ker.2 hx⟩
      rw [h0, Submodule.mem_bot] at hxN
      exact Subtype.ext hxN
    have := hRB W (Fin (Module.finrank K SL)) hW (fun i => R (b i)) hbij (fun i σ hσ => by
        refine LinearMap.ext fun w => ?_
        simp only [R, hW, dif_pos (hstab σ hσ), LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.subtype_apply,
          LinearMap.restrict_apply]
        exact LinearMap.congr_fun (hSLe _ (b i).2 σ hσ) w)
      (b.linearIndependent.map' R hker)
    simp only [Fintype.card_fin] at this
    omega
  ·
    have hvan : ∀ i, W ≤ LinearMap.ker (b i : V →ₗ[K] E) := by
      intro i w hw
      have hbN : (b i : V →ₗ[K] E) ∈ N := by rw [h1]; exact (b i).2
      exact LinearMap.mem_ker.2 (((hmemN _).1 hbN).2 w hw)
    let hQ : A → Module.End K (V ⧸ W) := fun σ => if hσ : W ≤ W.comap (g' σ) then W.mapQ W (g' σ) hσ else 0
    have hstab' : ∀ σ, P σ → W ≤ W.comap (g' σ) := fun σ hσ w hw => hstab σ hσ w hw
    have hbij : ∀ σ, P σ → Function.Bijective (hQ σ) := by
      intro σ hσ
      have hsurj : Function.Surjective (hQ σ) := by
        intro y
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective W y
        obtain ⟨u, rfl⟩ := (hg σ hσ).2 v
        refine ⟨W.mkQ u, ?_⟩
        simp only [hQ, dif_pos (hstab' σ hσ), Submodule.mkQ_apply, Submodule.mapQ_apply]
      exact ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
    let jQ : Fin (Module.finrank K SL) → (V ⧸ W) →ₗ[K] E := fun i => W.liftQ (b i : V →ₗ[K] E) (hvan i)
    have hli : LinearIndependent K jQ := by
      apply LinearIndependent.of_comp (LinearMap.lcomp K E W.mkQ)
      have e1 : (LinearMap.lcomp K E W.mkQ) ∘ jQ = fun i => (b i : V →ₗ[K] E) := by
        funext i
        simp only [Function.comp_apply, jQ, LinearMap.lcomp_apply', Submodule.liftQ_mkQ]
      rw [e1]
      exact b.linearIndependent.map' SL.subtype (Submodule.ker_subtype SL)
    have := hRB (V ⧸ W) (Fin (Module.finrank K SL)) hQ jQ hbij (fun i σ hσ => by
        refine Submodule.linearMap_qext W (LinearMap.ext fun v => ?_)
        simp only [jQ, hQ, dif_pos (hstab' σ hσ), LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
          Submodule.liftQ_apply]
        exact LinearMap.congr_fun (hSLe _ (b i).2 σ hσ) v) hli
    have hq := Submodule.finrank_quotient_add_finrank W
    simp only [Fintype.card_fin] at this
    omega

end PadicSections.G.StableSpanCommutant
