import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.Existence

noncomputable section

namespace PadicSections
namespace V

open B Polynomial
open scoped TensorProduct

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : IntermediateField K Ω)

theorem natDegree_minpoly_eq_of_algebraicallyClosedIn (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) {α : Ω}
    (hα : IsIntegral K α) : (minpoly A α).natDegree = (minpoly K α).natDegree := by
  have hf := minpoly.monic hα
  have hαA : IsIntegral A α := hα.tower_top
  have hg := minpoly.monic hαA
  have hd : minpoly A α ∣ (minpoly K α).map (algebraMap K A) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map A hf hg hd
  have hl' : minpoly A α ∈ lifts (algebraMap K A) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨⟨y, hy⟩, hy'⟩ := hl n
    have hyi : IsIntegral K y := hy
    rw [← hy']
    exact hA y hyi
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl' hg
  have h1 : (minpoly K α).natDegree ≤ q.natDegree := by
    have hq0 : aeval α q = 0 := by
      rw [← aeval_map_algebraMap A, hq, minpoly.aeval]
    exact natDegree_le_of_dvd (minpoly.dvd K α hq0) hqm.ne_zero
  have h2 : (minpoly A α).natDegree ≤ (minpoly K α).natDegree := by
    have := natDegree_le_of_dvd hd ((hf.map _).ne_zero)
    rwa [hf.natDegree_map] at this
  omega


theorem linearDisjoint_adjoin_simple_of_isIntegral (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) {α : Ω}
    (hα : IsIntegral K α) : (IntermediateField.adjoin K {α}).LinearDisjoint A := by
  let pb := IntermediateField.adjoin.powerBasis hα
  have hdim : (minpoly A α).natDegree = pb.dim := by
    rw [natDegree_minpoly_eq_of_algebraicallyClosedIn A hA hα, IntermediateField.adjoin.powerBasis_dim]
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hli := (linearIndependent_pow (K := A) α).comp (Fin.cast hdim.symm) (Fin.cast_injective _)
  convert hli using 1
  funext i
  simp [pb, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen]


theorem linearDisjoint_algebraicClosure [CharZero K] (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) :
    (algebraicClosure K Ω).LinearDisjoint A := by
  rw [IntermediateField.linearDisjoint_iff]
  apply Submodule.LinearDisjoint.of_linearDisjoint_fg_left
  intro M' hM' hfg
  obtain ⟨S, rfl⟩ := hfg
  have hSi : ∀ x ∈ (S : Set Ω), IsIntegral K x := fun x hx =>
    (mem_algebraicClosure_iff' (F := K)).1 (hM' (Submodule.subset_span hx))
  let E := IntermediateField.adjoin K (S : Set Ω)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSi
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have hβi : IsIntegral K (E.val β) := (IsIntegral.of_finite K β).map E.val
  have hle : Submodule.span K (S : Set Ω) ≤
      (IntermediateField.adjoin K {E.val β}).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    intro s hs
    have hsE : s ∈ E := IntermediateField.subset_adjoin K _ hs
    have h1 : (⟨s, hsE⟩ : E) ∈ IntermediateField.adjoin K {β} := by rw [hβ]; trivial
    have h2 : E.val ⟨s, hsE⟩ ∈ (IntermediateField.adjoin K {β}).map E.val :=
      ⟨_, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    exact h2
  have hd := linearDisjoint_adjoin_simple_of_isIntegral A hA hβi
  rw [IntermediateField.linearDisjoint_iff] at hd
  exact Submodule.LinearDisjoint.of_le_left_of_flat hd hle

end


theorem constExtTensorIsDomain_holds : ConstExtTensorIsDomain := by
  intro K F _ _ _ _ hK
  let Ω := FunFieldAlgClosure F
  let f := IsScalarTower.toAlgHom K F Ω
  let A : IntermediateField K Ω := f.fieldRange
  have hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A) := by
    rintro ⟨a, x, rfl⟩ ha
    have hx : IsIntegral K x := by
      have h1 : IsIntegral K (f x) := by
        have := ha.map A.val
        simpa using this
      exact (isIntegral_algHom_iff f f.toRingHom.injective).1 h1
    obtain ⟨c, hc⟩ := hK.2.2 x hx.isAlgebraic
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap K Ω c = f x
    rw [← hc, AlgHom.commutes]
  have hd := linearDisjoint_algebraicClosure A hA
  have hd2 : (algebraicClosure K Ω).val.fieldRange.LinearDisjoint f.fieldRange := by
    rw [IntermediateField.fieldRange_val]; exact hd
  exact IntermediateField.LinearDisjoint.isDomain' hd2

end V
end PadicSections
