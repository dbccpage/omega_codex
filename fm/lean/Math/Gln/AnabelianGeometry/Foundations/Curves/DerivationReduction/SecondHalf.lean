import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.RegularDifferentials
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.DegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem mem_genericPlace_of_mem_functionField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hGp : C.IsGenericPointOver L P) : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1 := by
  intro f hf
  by_contra hfP
  have hf0 : f ≠ 0 := by rintro rfl; exact hfP P.1.zero_mem
  have hinv : f⁻¹ ∈ P.1 := (P.1.mem_or_inv_mem f).resolve_left hfP
  have hlt : P.1.valuation f⁻¹ < 1 := by
    rcases lt_or_eq_of_le ((P.1.valuation_le_one_iff _).2 hinv) with h | h
    · exact h
    · exfalso; apply hfP
      have : P.1.valuation f = 1 := by rw [map_inv₀] at h; exact inv_eq_one.1 h
      exact (P.1.valuation_le_one_iff _).1 this.le
  have hnc : f⁻¹ ∉ algebraMap Ω C.F '' (L : Set Ω) := by
    rintro ⟨c, -, hc⟩
    apply hfP
    have : f = algebraMap Ω C.F c⁻¹ := by rw [map_inv₀, hc, inv_inv]
    rw [this]; exact P.2.1 _
  exact hGp f⁻¹ (Subfield.inv_mem _ hf) hnc ⟨hinv, 0, L.zero_mem, by simpa using hlt⟩

theorem integralGenericValues_of_xt_jr_j8L (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8L) : IntegralGenericValues := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C' hC' P U hGp a ha hall
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C'.F := hC'.1
  have hc : C'.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C' hC'
  have hmem := mem_genericPlace_of_mem_functionField C' (k0 K k Ω) P hGp
  have hr : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), DerivationReductionDef1 C' P f := fun f hf =>
    Cv.exists_valuation_sub_algebraMap_lt_one_of_isUnif hc (isUnif_un C' hF P) (hmem f hf)
  have halg : ∀ c ∈ k0 K k Ω, algebraMap Ω C'.F c ∈ C'.FunctionSubfieldOver (k0 K k Ω) := fun c hc =>
    Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  let S : Subfield Ω :=
    { carrier := {b | ∃ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), C'.vl P f = b}
      mul_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f * g, Subfield.mul_mem _ hf hg, (derivationReduction_lemma6 C' P (hr f hf) (hr g hg)).2⟩
      one_mem' := ⟨1, Subfield.one_mem _, by simpa using (derivationReduction_lemma2 C' P 1).2⟩
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
        exact ⟨f + g, Subfield.add_mem _ hf hg, (derivationReduction_lemma1 C' P (hr f hf) (hr g hg)).2⟩
      zero_mem' := ⟨0, Subfield.zero_mem _, by simpa using (derivationReduction_lemma2 C' P 0).2⟩
      neg_mem' := by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨-f, Subfield.neg_mem _ hf, (derivationReduction_lemma7 C' P (hr f hf)).2⟩
      inv_mem' := by
        rintro _ ⟨f, hf, rfl⟩
        by_cases h0 : C'.vl P f = 0
        · refine ⟨0, Subfield.zero_mem _, ?_⟩
          rw [h0, inv_zero]; simpa using (derivationReduction_lemma2 C' P 0).2
        · exact ⟨f⁻¹, Subfield.inv_mem _ hf, (derivationReduction_lemma4 C' P (hr f hf) h0).2⟩ }
  have hk0S : ∀ c ∈ k0 K k Ω, c ∈ S := fun c hc => ⟨_, halg c hc, (derivationReduction_lemma2 C' P c).2⟩
  let SI : IntermediateField K Ω :=
    S.toIntermediateField (fun x => hk0S _ ((k0 K k Ω).algebraMap_mem x))
  have hle : C'.ptF (k0 K k Ω) P ≤ SI := by
    unfold Cv.ptF
    rw [IntermediateField.adjoin_le_iff]
    rintro b (hb | ⟨f, hf, -, rfl⟩)
    · exact hk0S b hb
    · exact ⟨f, hf, rfl⟩
  obtain ⟨f, hfL, rfl⟩ := hle ha
  let ρ₀ : (⊤ : ValuationSubring Ω) →+* Ω :=
    { toFun := fun x => x.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hloc : IsLocalHom ρ₀ := ⟨fun x hx => by
    have hx0 : (x : Ω) ≠ 0 := hx.ne_zero
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : Ω)⁻¹, ValuationSubring.mem_top _⟩, ?_⟩
    exact Subtype.ext (mul_inv_cancel₀ hx0)⟩
  let s₀ : Sp Ω := ⟨⊤, ρ₀, hloc⟩
  have hs₀ : s₀.IsSpecializationOver (k0 K k Ω) := fun c _ => ⟨ValuationSubring.mem_top _, rfl⟩
  obtain ⟨s, hs1, hs2⟩ := (hXt p K k Ω hp hU C' hC' (k0 K k Ω) P le_rfl hGp).1 s₀ U hs₀
  have hsOv : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hs1 c hc c (hs₀ c hc)
  obtain ⟨u', rd', rp', hRj⟩ := hJR p K k Ω hp hU C' hC' s hsOv
  have hrp := hs2 u' rd' rp' hRj
  have haw := hall s u' rd' rp' hsOv hRj hrp
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have key := ((hJ8 p K k Ω hp hU C' hC' s u' rd' rp' hsOv hRj).2.2 (k0 K k Ω) hCl hsOv f hfL P).1
  refine ⟨f, hfL, ?_, rfl⟩
  rw [← hrp]
  exact key.2 ⟨hmem f hfL, haw⟩

end PadicSections.G.Mv
