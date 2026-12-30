import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.DegreeOneTraceIndependence
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

theorem res_one {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (a : Sys k) (w : Pl K)
    (h : w.asIdeal.inertiaDeg (𝓞 k) = 1) : res K a w = a (w.under (𝓞 k)) := by
  simp [res, h]

theorem main : RecurrencesAndSeparation.PlacesOverLevelProperties → RecurrencesAndSeparation.St_pt → RecurrencesAndSeparation.CyclotomicDegreeOnePlaceExists → EisensteinSums.St_i1 → AutomorphicSumClosureProperties → LiftsOfSumsAreSums → SumsEqualOfIndependentTraces → St_7b → St_8 := by
  intro hov hpt hcy hi1 ha0r haR haE h7b F K F' K' _ _ _ _ _ _ _ _ _ _ _ _ _ m N S v c d B hSq hPr hTri hStK hStF hS hv hm hc hd hB hBu
  obtain ⟨ov1, ov2, ov3, ov4, -⟩ := hov
  obtain ⟨N', hNN, hN0, h6, v', hv'v, hv'N, hv'f, hv'P⟩ := hcy F K F' K' m N S v hSq hS hv hm
  obtain ⟨t1, t2, -, -⟩ := hSq
  have := t1
  have := t2
  obtain ⟨S1, hS1⟩ := ov1 K N' hN0 (ov2 K K' N' h6)
  obtain ⟨S', hS'⟩ := ov1 K' N' hN0 h6
  obtain ⟨S0, hS0⟩ := ov1 F N' hN0 (ov2 F K' N' h6)
  have hsub : S ⊆ S1 := ov4 K N N' S S1 hS hS1 hNN
  have hO1 : Over S1 S' := ov3 K K' N' S1 S' hS1 hS'
  have hSt1 : StAt S1 S' := hStK N' S1 S' hS1 hS'
  have up : ∀ γ, Aut S γ → Aut S' (res K' γ) := fun γ h =>
    haR K K' S1 S' γ hSt1 hO1 ((ha0r K S).1 S1 γ hsub h)
  obtain ⟨B', hB', hB'u⟩ := h7b F' K' N' S' (res K' c) (res K' d) hTri hS' (up c hc) (up d hd)
  obtain ⟨B'', hB'', hB''u⟩ := up (ev B) ((ha0r K S).2.2.2.2 B hB)
  have hli := hi1 F K' S0 S' (hPr N' S0 hS0) (ov3 F K' N' S0 S' hS0 hS') (hStF N' S0 S' hS0 hS')
  have heq : B' = B'' := by
    refine haE K' S' (fun u => u ∉ S' ∧ HasResidueDegreeOne F u) B' B'' hli hB' hB'' ?_
    rintro u ⟨huS, huP⟩
    have e1 := ((hpt F F').2.2.2 K' u).2
    have e2 := ((hpt F K).2.2.2 K' u).2
    unfold HasResidueDegreeOne at huP
    rw [huP] at e1 e2
    have f1 : u.asIdeal.inertiaDeg (𝓞 F') = 1 := (_root_.mul_eq_one.mp e1.symm).2
    have f2 := _root_.mul_eq_one.mp e2.symm
    have huK : u.under (𝓞 K) ∉ S := fun h => huS ((hO1 u).2 (hsub h))
    rw [hB'u u huS f1, hB''u u huS, res_one _ _ f2.2, hBu _ huK f2.1]
    simp only [tn, res_one _ _ f2.2]
  have hv'S : v' ∉ S' := fun h => hv'N ((hS'.2.2 v').1 h)
  have a1 := hB'u v' hv'S hv'P
  have a2 := hB''u v' hv'S
  rw [heq, a2, res_one _ _ hv'f, hv'v] at a1
  rw [a1]
  simp only [tn, res_one _ _ hv'f, hv'v]

end GeneralLinearForms.Proofs₂.TransferRestriction
