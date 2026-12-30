import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.CoefficientMembership

theorem coeff_mem {K' E : Type} [Field K'] [Field E] [Algebra K' E] (B : ValuationSubring K') (y : E)
    (hy : ∀ W : ValuationSubring E, (∀ b ∈ B, algebraMap K' E b ∈ W) → y ∈ W) (i : ℕ) :
    (minpoly K' y).coeff i ∈ B := by
  let _ : Algebra B E := ((algebraMap K' E).comp B.subtype).toAlgebra
  have _ : IsScalarTower B K' E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set s : Set E := algebraMap K' E '' (B : Set K') with hs
  have h1 : y ∈ (integralClosure (Subring.closure s) E).toSubring := by
    rw [← iInf_valuationSubring_superset]
    simp only [Subring.mem_iInf]
    rintro ⟨W, hW⟩
    exact hy W (fun b hb => hW ⟨b, hb, rfl⟩)
  have hR : Subring.closure s = (algebraMap B E).range := by
    apply le_antisymm
    · rw [Subring.closure_le]
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    · rintro _ ⟨b, rfl⟩
      exact Subring.subset_closure ⟨b.1, b.2, rfl⟩
  have hinj : Function.Injective (algebraMap B E) :=
    (algebraMap K' E).injective.comp Subtype.val_injective
  let e : B ≃+* (algebraMap B E).range := RingEquiv.ofBijective (algebraMap B E).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap B E).rangeRestrict_surjective⟩
  obtain ⟨p, hpm, hpy⟩ := (Subalgebra.mem_toSubring.mp h1 : IsIntegral (Subring.closure s) y)
  let φ : Subring.closure s →+* B := e.symm.toRingHom.comp (Subring.inclusion hR.le)
  have hφ : ∀ r : Subring.closure s, algebraMap B E (φ r) = r := by
    intro r
    have h2 := congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hR.le r))
    exact h2
  have hint : IsIntegral B y := by
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    rw [eval₂_map]
    have : (algebraMap B E).comp φ = algebraMap (Subring.closure s) E := by
      ext r; exact hφ r
    rw [this]; exact hpy
  have hmp := minpoly.isIntegrallyClosed_eq_field_fractions' K' hint
  rw [hmp, coeff_map]
  exact ((minpoly B y).coeff i).2

end PadicSections.G.CoefficientMembership
