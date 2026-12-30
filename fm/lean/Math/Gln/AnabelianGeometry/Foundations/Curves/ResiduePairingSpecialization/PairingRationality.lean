import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Corollaries
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Supports

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem functionsOver_mono_field {C : Cv K Ω} {L L' : IntermediateField K Ω} (h : L ≤ L') :
    C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' := by
  unfold Cv.FunctionSubfieldOver
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (fun a ha => h ha)))

theorem residue_mem_of_functionsOver (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E : IntermediateField K Ω) (hE : k0 K k Ω ≤ E) (V : C.CurvePlace₂)
    (hV : C.IsRationalPointOver (k0 K k Ω) V) (h : C.F) (hh : h ∈ C.FunctionSubfieldOver E) : Δ.rs V h ∈ E := by
  obtain ⟨t, htL, ht⟩ := hV.1
  have htE : t ∈ C.FunctionSubfieldOver E := functionsOver_mono_field hE htL
  have hdr : Δ.dr t ∈ C.FunctionSubfieldOver E := ((hDe p K k Ω hp hU C hC Δ).2.2.2 E).2 t htE
  rw [((hCa p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V h).2 t ht]
  exact (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC E 0 (fun V hV => by simp at hV)).2.1 V t
    (h / Δ.dr t) 1 (RationalSupport.pt_mono _ _ hE (placeDivisorSecondStatement_holds p K k Ω hp hU C hC) V hV) htE ht
    (div_mem hh hdr)

theorem adelePairing_dlog_mem (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E : IntermediateField K Ω) (hE : k0 K k Ω ≤ E)
    (ξ : C.CurvePlace₂ →₀ C.F) (hξ : IsRationalRepartition k C ξ) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver E) : Δ.pr ξ (Δ.dl f) ∈ E := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  refine sum_mem fun V hV => ?_
  have hdl : Δ.dl f ∈ C.FunctionSubfieldOver E := by
    unfold CoordinateDerivation₂.dl
    exact div_mem (((hDe p K k Ω hp hU C hC Δ).2.2.2 E).2 f hf) hf
  exact residue_mem_of_functionsOver hDe hCa hp hU hC Δ E hE V ((hξ V).2 (Finsupp.mem_support_iff.1 hV)) _
    (mul_mem (functionsOver_mono_field hE (hξ V).1) hdl)

end L

end PadicSections.G.Mv
