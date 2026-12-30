import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.EigenspaceTransitivity

noncomputable section

namespace PadicSections.G.HeisenbergEigenspaceIrreducible
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar PadicSections.G.HeisenbergCharacterExtension PadicSections.G.HeisenbergEndomorphismBasis PadicSections.G.HeisenbergEigenspaces PadicSections.G.HeisenbergEigenTransitivity

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem card_W_ne [Finite G] (hy : Hy e T) (W : AddSubgroup G) : (Nat.card W : k) ≠ 0 := by
  obtain ⟨m, hm⟩ := AddSubgroup.card_addSubgroup_dvd_card W
  intro h0
  apply hy.card
  rw [hm, Nat.cast_mul, h0, zero_mul]

theorem irred [Finite G] [FiniteDimensional k V] (hy : Hy e T) (W : AddSubgroup G)
    (α : G → k) (h : JointEigenspace₅ T W α ≠ ⊥) (U : Submodule k V) (hUle : U ≤ JointEigenspace₅ T W α)
    (hU : ∀ b, (∀ a ∈ W, e a b = 1) → U.map (T b : V →ₗ[k] V) ≤ U) :
    U = ⊥ ∨ U = JointEigenspace₅ T W α := by
  have := nontriv hy
  have : Fintype G := Fintype.ofFinite G
  have : Fintype W := Fintype.ofFinite W
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  right
  refine le_antisymm hUle fun w hw => ?_
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have hue := hUle hu
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f u ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hu0 ((Module.forall_dual_apply_eq_zero_iff k u).mp hc)
  let ψ : Module.End k V := (f u)⁻¹ • f.smulRight w
  have hψ : ψ u = w := by simp [ψ, smul_smul, hf]
  let φ : Module.End k V := ∑ a : W, ((T a).symm : V →ₗ[k] V) ∘ₗ ψ ∘ₗ (T a : V →ₗ[k] V)
  have hφ : ∀ v, φ v = ∑ a : W, (T a).symm (ψ (T a v)) := by
    intro v; simp [φ, LinearMap.sum_apply]
  have hinv : ∀ a ∈ W, ∀ x ∈ JointEigenspace₅ T W α, (T a).symm x = (α a)⁻¹ • x := by
    intro a ha x hx
    have h1 := (mem_simultaneousEigenspace W α x).mp hx a ha
    apply (T a).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, h1, smul_smul, inv_mul_cancel₀ (eig_ne h ha),
      one_smul]
  have hφu : φ u = (Fintype.card W : k) • w := by
    rw [hφ]
    have ht : ∀ a : W, (T a).symm (ψ (T a u)) = w := by
      intro a
      rw [(mem_simultaneousEigenspace W α u).mp hue a a.2, map_smul, hψ, map_smul, hinv a a.2 w hw, smul_smul,
        mul_inv_cancel₀ (eig_ne h a.2), one_smul]
    simp only [ht, Finset.sum_const, Finset.card_univ]
    rw [Nat.cast_smul_eq_nsmul]
  have hinvφ : ∀ a' ∈ W, ∀ v, (T a').symm (φ (T a' v)) = φ v := by
    intro a' ha' v
    rw [hφ, hφ, map_sum]
    have hterm : ∀ a : W, (T a').symm ((T a).symm (ψ (T a (T a' v)))) =
        (T ((a : G) + a')).symm (ψ (T ((a : G) + a') v)) := by
      intro a
      obtain ⟨c, hc⟩ := hy.ml a a'
      have h1 : T a (T a' v) = (c : k)⁻¹ • T ((a : G) + a') v := by
        rw [hc, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
      have h2 : ∀ y, (T a').symm ((T a).symm y) = (c : k) • (T ((a : G) + a')).symm y := by
        intro y
        apply (T ((a : G) + a')).injective
        rw [map_smul, LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      rw [h1, h2, map_smul, map_smul, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]
    rw [Fintype.sum_congr _ _ hterm]
    exact Fintype.sum_equiv (Equiv.addRight (⟨a', ha'⟩ : W)) _ _ (fun a => rfl)
  have hmem : φ ∈ Submodule.span k
      (Set.range fun b : G => ((T b : V →ₗ[k] V) : Module.End k V)) := by
    rw [span_top hy]; trivial
  obtain ⟨c, hcφ⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
  have hcoef : ∀ b, c b ≠ 0 → ∀ a ∈ W, e a b = 1 := by
    intro b hb a' ha'
    have hrel : ∑ b, (c b * (e b a' : k) - c b) • ((T b : V →ₗ[k] V) : Module.End k V) = 0 := by
      ext v
      have h5 := hinvφ a' ha' v
      rw [← hcφ] at h5
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_sum,
        map_smul, conj' hy, smul_smul] at h5
      simp only [sub_smul, Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
      rw [h5, sub_self]
    have h6 := Fintype.linearIndependent_iff.mp (lin_indep hy) _ hrel b
    have h3 : (e b a' : k) = 1 := by
      have h7 : c b * ((e b a' : k) - 1) = 0 := by rw [mul_sub, mul_one]; exact h6
      exact sub_eq_zero.mp ((mul_eq_zero.mp h7).resolve_left hb)
    have h4 : e b a' = 1 := Units.ext h3
    have h8 := e_skew hy a' b
    rw [h4, mul_one] at h8
    exact h8
  have hφU : φ u ∈ U := by
    rw [← hcφ, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : c b = 0
    · simp [hb]
    · rw [LinearMap.smul_apply]
      exact U.smul_mem _ (hU b (hcoef b hb) ⟨u, hu, rfl⟩)
  rw [hφu] at hφU
  have hW0 : (Fintype.card W : k) ≠ 0 := by
    rw [Fintype.card_eq_nat_card]; exact card_W_ne hy W
  exact (U.smul_mem_iff hW0).mp hφU

end PadicSections.G.HeisenbergEigenspaceIrreducible
