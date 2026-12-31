import Gln.AnabelianGeometry.PadicSection.RationalPoint.Defs
import Gln.AnabelianGeometry.PadicSection.Basic.Galois

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open Curve

theorem nonempty_constants {p : ℕ} [Fact p.Prime] (X : Curve p) : Nonempty (Constants X) := by
  let j : X.k →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let _ : Algebra X.k (PadicAlgCl p) := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] X.k (PadicAlgCl p) := .of_algebraMap_eq fun a => (j.commutes a).symm
  have : IsAlgClosure X.k (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) X.k⟩
  have : FiniteDimensional ℚ_[p] j.fieldRange := j.toLinearMap.finiteDimensional_range
  let e : PadicAlgCl p ≃ₐ[X.k] X.constants := IsAlgClosure.equiv _ _ _
  let ι : PadicAlgCl p →ₐ[X.k] X.Ω := X.constants.val.comp e
  have hι : Function.Injective ι := ι.injective
  have hj (b : X.k) : ι (j b) = algebraMap X.k X.Ω b := ι.commutes b
  have halg (a : X.Ω) : IsAlgebraic X.k a ↔ ∃ b, ι b = a :=
    ⟨fun h => ⟨e.symm ⟨a, mem_algebraicClosure_iff.2 h⟩, by simp [ι]⟩,
      fun ⟨b, h⟩ => h ▸ mem_algebraicClosure_iff.1 (e b).2⟩
  let r : X.Galois →* PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
    .mk' (fun σ => (e.symm.autCongr (X.restrictConstants σ)).restrictScalars ℚ_[p]) fun σ τ => by
      rw [map_mul, map_mul]; rfl
  have hr (σ a) : ι (r σ a) = σ (ι a) := by simp [r, ι]
  have hmem (σ) : r σ ∈ j.fieldRange.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨b, rfl⟩
    exact (e.symm.autCongr (X.restrictConstants σ)).commutes b
  have hc : Continuous r := SectionsAndComplements.FunctionField₂.continuous_of_isOpen_stabilizer r fun a => by
    simp only [← hι.eq_iff, hr]
    exact stabilizer_isOpen_of_isIntegral (K := X.F) (ι a)
  refine ⟨{
    ι := ι
    ι_algebraMap := fun a => by rw [← hj, j.commutes]; rfl
    isAlgebraic_iff := halg
    Γ := j.fieldRange.fixingSubgroup
    isOpen := j.fieldRange.fixingSubgroup_isOpen
    fixed_iff := fun a => ?_
    res := r.codRestrict _ hmem
    ι_res := hr
    continuous := hc.subtype_mk _
    surjective := fun γ => ?_
    ker := ?_ }⟩
  · rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]
    simp only [AlgHom.mem_fieldRange, ← hj, RingHom.coe_coe, hι.eq_iff]
  · obtain ⟨σ, hσ⟩ := (e.symm.autCongr.surjective.comp X.restrictConstants_surjective)
      { γ.1.toRingEquiv with commutes' := fun b => γ.2 ⟨j b, b, rfl⟩ }
    exact ⟨σ, Subtype.ext (AlgEquiv.ext fun a => AlgEquiv.congr_fun hσ a)⟩
  · ext σ
    rw [MonoidHom.ker_codRestrict, MonoidHom.mem_ker, mem_fixingSubgroup_geometric, AlgEquiv.ext_iff]
    simp only [halg, ← hι.eq_iff, hr, AlgEquiv.one_apply, forall_exists_index,
      forall_apply_eq_imp_iff]

end MainClauses.AnabelianReciprocity.PadicSection.Point
