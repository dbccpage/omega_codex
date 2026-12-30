import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_derOn_pointField_placeValue {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C' : Cv K Ω) (hC' : C'.IsCurveModel) (P : C'.CurvePlace₂) (hP : C'.IsGenericPointOver (k0 K k Ω) P) (L : IntermediateField K Ω)
    (hL : L ≤ k0 K k Ω) (δ' : C'.F → C'.F) (hδ' : DerOn (C'.FunctionSubfieldOver L) δ') :
    ∃ D' : Ω → Ω, DerOn (C'.ptF L P).toSubfield D' ∧
      ∀ g ∈ C'.FunctionSubfieldOver L, D' (C'.vl P g) = C'.vl P (δ' g) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hregk : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hP
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver L, f ∈ P.1 := fun f hf => hregk f (FL_mono₂ C' hL hf)
  have hGp : C'.IsGenericPointOver L P := ((genericValuesStatement_holds p K k Ω hp hU C' hC' L).2 P).1.2 hreg
  have hex := fun a (ha : a ∈ C'.ptF L P) => (((genericValuesStatement_holds p K k Ω hp hU C' hC' L).2 P).2.1 hGp a ha).1
  let D' : Ω → Ω := fun a =>
    if h : ∃ g, g ∈ C'.FunctionSubfieldOver L ∧ C'.vl P g = a then C'.vl P (δ' (Classical.choose h)) else 0
  have hvalP : ∀ g ∈ C'.FunctionSubfieldOver L, C'.vl P g ∈ C'.ptF L P :=
    fun g hg => IntermediateField.subset_adjoin K _ (Or.inr ⟨g, hg, hreg g hg, rfl⟩)
  have hD' : ∀ g ∈ C'.FunctionSubfieldOver L, D' (C'.vl P g) = C'.vl P (δ' g) := by
    intro g hg
    have h : ∃ g', g' ∈ C'.FunctionSubfieldOver L ∧ C'.vl P g' = C'.vl P g := ⟨g, hg, rfl⟩
    simp only [D', dif_pos h]
    have := (hex _ (hvalP g hg)).unique (Classical.choose_spec h) ⟨hg, rfl⟩
    rw [this]
  refine ⟨D', fun a ha c hc => ?_, hD'⟩
  obtain ⟨g, ⟨hg, rfl⟩, -⟩ := hex a ha
  obtain ⟨g', ⟨hg', rfl⟩, -⟩ := hex c hc
  obtain ⟨h1, h2, h3⟩ := hδ' g hg g' hg'
  have hδg := (hδ' g hg g hg).1
  have hδg' := (hδ' g' hg' g' hg').1
  refine ⟨?_, ?_, ?_⟩
  · rw [hD' g hg]; exact hvalP _ hδg
  · rw [← PlaceValueLinearity.value_add₂ C' hC'.1 P _ _ (hreg g hg) (hreg g' hg'), hD' _ (add_mem hg hg'), h2,
      PlaceValueLinearity.value_add₂ C' hC'.1 P _ _ (hreg _ hδg) (hreg _ hδg'), hD' g hg, hD' g' hg']
  · rw [← PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ (hreg g hg) (hreg g' hg'), hD' _ (mul_mem hg hg'), h3,
      PlaceValueLinearity.value_add₂ C' hC'.1 P _ _ (P.1.mul_mem _ _ (hreg g hg) (hreg _ hδg'))
        (P.1.mul_mem _ _ (hreg g' hg') (hreg _ hδg)),
      PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ (hreg g hg) (hreg _ hδg'),
      PlaceValueLinearity.value_mul₃ C' hC'.1 P _ _ (hreg g' hg') (hreg _ hδg), hD' g hg, hD' g' hg']

end PadicSections.G.Mv
