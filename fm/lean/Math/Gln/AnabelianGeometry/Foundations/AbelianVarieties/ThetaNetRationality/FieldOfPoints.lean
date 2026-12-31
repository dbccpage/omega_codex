import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.LatticeProducts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.ProductMembership

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

theorem netProductsMemOfFixed_of (hC0x : C0) (hJ5 : J5) (hJ6 : J6) (hJg : PlaceDivisorFifteenthStatement) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) (hJ0 : J0)
    (hJa : CurveWithFormFirstStatement) (hJ2 : J2) (hJL : CurveWithFormSecondStatement) : NetProductsMemOfFixed := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT r X ν hν h0 hfix
  have : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  obtain ⟨-, -, -, -, -, -, -, hinf, hκpt, -, -⟩ := id hC0
  obtain ⟨Φ, d, η, i, -, hTh, -, hϑ, -, -, hfl, -⟩ := hT
  set L : IntermediateField K Ω := ⨆ j, T.fl (X j) with hLdef
  set a : Ω := ν.prod fun v n => T.ϑ (T.intLinearCombination v X) ^ n with hadef
  have hFG : L.FG := IntermediateField.fg_iSup fun j => by
    rw [hfl]
    exact (hJ5 p K k Ω hp hU C hC0 ⊥ (i (X j)) (i (X j)) (i (X j)).2 (i (X j)).2).1
  have htr := trdeg_lt_aleph0_of_fg L hFG
  have hC0' := hC0x p K k Ω hp hU
  obtain ⟨L', hCl', hLL'', halgL'⟩ := hC0'.2.2.1 L L htr htr
  have hLL' : L ≤ L' := le_sup_left.trans hLL''
  have haL' : a ∈ L' := (hC0'.2.1 L' hCl').2 a fun σ hσ => hfix σ fun c hc => hσ c (hLL' hc)
  have halg : IsAlgebraic L a := isAlgebraic_of_intermediateField_le₃ (sup_le le_rfl le_rfl) (halgL' a haL')
  obtain ⟨P, hgen⟩ := (hJ6 p K k Ω hp hU C hC0 L' hCl').1
  set L₁ : IntermediateField K Ω := L ⊔ ⨆ j, C.ptF ⊥ (P j) with hL₁def
  let L'' : IntermediateField K Ω := (separableClosure (↥L₁) Ω).restrictScalars K
  have hsep : IsSepClosed L'' :=
    (separableClosure.isSepClosure (F := ↥L₁) (E := Ω)).sep_closed
  have hL₁L'' : L₁ ≤ L'' := fun x hx => (separableClosure (↥L₁) Ω).algebraMap_mem ⟨x, hx⟩
  have hLL₁ : L ≤ L₁ := le_sup_left
  have hPt : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), C.ptF ⊥ V ≤ M → C.IsRationalPointOver M V := by
    intro M V hM
    rw [hPv p K k Ω hp hU C hC0 M V]
    intro f hf hfV
    apply hM
    have hf' : f ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl hf)
    exact IntermediateField.subset_adjoin K
      (((⊥ : IntermediateField K Ω) : Set Ω) ∪ {b | ∃ g ∈ C.FunctionSubfieldOver ⊥, g ∈ V.1 ∧ b = C.vl V g})
      (Or.inr ⟨f, hf', hfV, rfl⟩)
  have hPtmono : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), C.IsRationalPointOver ⊥ V → C.IsRationalPointOver M V := by
    intro M V h
    rw [hPv p K k Ω hp hU C hC0 M V]
    rw [hPv p K k Ω hp hU C hC0 ⊥ V] at h
    intro f hf hfV
    exact (bot_le : (⊥ : IntermediateField K Ω) ≤ M) (h f hf hfV)
  have hPj : ∀ j, C.IsRationalPointOver L'' (P j) := fun j =>
    hPt L'' (P j) ((le_sup_of_le_right (le_iSup (fun j => C.ptF ⊥ (P j)) j)).trans hL₁L'')
  have hmov : ∀ j, ∃ y ∈ B.Prin Ω C.F, ∀ V ∈ ((i (X j) : C.Dv) + y).support, C.IsRationalPointOver L'' V := by
    intro j
    refine hJg p K k Ω hp hU C hC0 L L' L'' P (i (X j)) hCl' hLL' hgen hsep (hLL₁.trans hL₁L'') hPj
      (i (X j)).2 ?_
    rw [← hfl]; exact le_iSup (fun j => T.fl (X j)) j
  choose y hyP hy using hmov
  have haL'' : a ∈ L'' :=
    theta_net_product_mem hJ0 hJa hJ2 hJL hp hU C hC0 T Φ d η i hTh hϑ L'' r X (fun j => ⟨y j, hyP j⟩) hy
      (fun V hV => hPtmono L'' V (hκpt V hV)) (hPtmono L'' _ hinf) ν hν h0
  have haL₁ : a ∈ L₁ := by
    apply hC0'.2.2.2 L₁ a (fun σ hσ => hfix σ fun c hc => hσ c (hLL₁ hc))
    exact mem_separableClosure_iff.mp haL''
  exact mem_of_isAlgebraic_of_mem_sup_generic_pointField hGv hp hU C hC0 L L' P hLL' hgen a halg haL₁

end PadicSections.G.ThetaVarieties
