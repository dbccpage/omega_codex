import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.FieldComplexConjugation
open Module
open SiegelZilberPink.MumfordTateComplexityBound (Fld)

abbrev cj : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem complexConj_apply_eq_star (z : ℂ) : cj z = star z := rfl

theorem complexConj_complexConj (z : ℂ) : cj (cj z) = z := by simp

theorem stab (K : Fld) : ∀ x ∈ K ⊔ K.map cj, cj x ∈ K ⊔ K.map cj := by
  have h : (K ⊔ K.map cj).map cj ≤ K ⊔ K.map cj := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [complexConj_complexConj]
    exact (le_sup_left : K ≤ K ⊔ K.map cj) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem mem_fixingGroup_iff_forall_fixed {k : Fld} {τ : RingAut ℂ} : τ ∈ FixingAutomorphisms k ↔ ∀ y ∈ k, τ y = y := by
  simp only [FixingAutomorphisms, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def cf (k : Fld) (hk : ∀ x ∈ k, cj x ∈ k) : FixingAutomorphisms k →* FixingAutomorphisms k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), mem_fixingGroup_iff_forall_fixed.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := mem_fixingGroup_iff_forall_fixed.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end AbelianUniformBounds.P.FieldComplexConjugation

open AbelianUniformBounds.P.FieldComplexConjugation in
theorem AbelianUniformBounds.P.fld : AbelianUniformBounds.CompositumDegreeBound := by
  intro k₁ k₂ h₁ h₂
  let K : SiegelZilberPink.MumfordTateComplexityBound.Fld := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map cj) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K cj).toLinearEquiv
  have hm : Module.finrank ℚ (K.map cj) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K cj).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map cj, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, cf _ (stab K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map cj) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map cj) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
