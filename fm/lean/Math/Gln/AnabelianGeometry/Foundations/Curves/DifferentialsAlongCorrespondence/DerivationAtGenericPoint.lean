import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.AdmissibleChoice
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace LiftedDerivationValues

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem reg {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel) {P : C'.CurvePlace₂}
    (hP : C'.IsGenericPointOver (k0 K k Ω) P) : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
  ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.mp hP

theorem val_mem {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {f : C'.F} (hf : f ∈ C'.FunctionSubfieldOver (k0 K k Ω)) :
    C'.vl P f ∈ C'.ptF (k0 K k Ω) P :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hf, reg hp hU hC' hP f hf, rfl⟩)

theorem pre {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {a : Ω} (ha : a ∈ C'.ptF (k0 K k Ω) P) :
    ∃ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), C'.vl P f = a := by
  obtain ⟨f, hf, _⟩ := (((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).2.1 hP a ha).1
  exact ⟨f, hf⟩

theorem isDerivationOnValuesAt_unique_on_pointField {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {D D' : Ω → Ω}
    (hD : IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D) (hD' : IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D') :
    ∀ a ∈ C'.ptF (k0 K k Ω) P, D a = D' a := by
  intro a ha
  obtain ⟨f, hf, rfl⟩ := pre hp hU hC' hP ha
  rw [hD f hf, hD' f hf]

theorem derOn_pointField_of_fl {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hDe2 : DerivationStatementTwo) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {D : Ω → Ω}
    (hD : IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D) : DerOn (C'.ptF (k0 K k Ω) P).toSubfield D := by
  have hF := hC'.1
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hdr : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), Δ'.dr f ∈ C'.FunctionSubfieldOver (k0 K k Ω) :=
    ((hDe2 p K k Ω hp hU C' hC' Δ').2.2.2 (k0 K k Ω)).2
  intro a ha b hb
  obtain ⟨f, hf, rfl⟩ := pre hp hU hC' hP ha
  obtain ⟨g, hg, rfl⟩ := pre hp hU hC' hP hb
  have hfP := reg hp hU hC' hP f hf
  have hgP := reg hp hU hC' hP g hg
  refine ⟨?_, ?_, ?_⟩
  · rw [hD f hf]; exact val_mem hp hU hC' hP (hdr f hf)
  · rw [← PlaceValueLinearity.value_add₂ C' hF P f g hfP hgP, hD _ (add_mem hf hg), hD f hf, hD g hg,
      map_add, PlaceValueLinearity.value_add₂ C' hF P _ _ (reg hp hU hC' hP _ (hdr f hf))
        (reg hp hU hC' hP _ (hdr g hg))]
  · rw [← PlaceValueLinearity.value_mul₃ C' hF P f g hfP hgP, hD _ (mul_mem hf hg), hD f hf, hD g hg,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PlaceValueLinearity.value_add₂ C' hF P _ _ (mul_mem hfP (reg hp hU hC' hP _ (hdr g hg)))
        (mul_mem hgP (reg hp hU hC' hP _ (hdr f hf))),
      PlaceValueLinearity.value_mul₃ C' hF P _ _ hfP (reg hp hU hC' hP _ (hdr g hg)),
      PlaceValueLinearity.value_mul₃ C' hF P _ _ hgP (reg hp hU hC' hP _ (hdr f hf))]

end LiftedDerivationValues

end PadicSections.G.Mv
