import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ReductionToRationalForms
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SecondHalf

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem function_eq_of_value_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hGp : C.IsGenericPointOver L P) {f g : C.F} (hf : f ∈ C.FunctionSubfieldOver L)
    (hg : g ∈ C.FunctionSubfieldOver L) (hrf : DerivationReductionDef1 C P f) (hrg : DerivationReductionDef1 C P g)
    (hv : C.vl P f = C.vl P g) : f = g := by
  have hs := derivationReduction_lemma1 C P hrf (derivationReduction_lemma7 C P hrg).1
  rw [(derivationReduction_lemma7 C P hrg).2, hv, add_neg_cancel] at hs
  have hlt := derivationReduction_lemma8 C P hs.1
  rw [hs.2, map_zero, sub_zero] at hlt
  have hfg : f + -g ∈ C.FunctionSubfieldOver L := Subfield.add_mem _ hf (Subfield.neg_mem _ hg)
  by_contra hne
  have hnc : f + -g ∉ algebraMap Ω C.F '' (L : Set Ω) := by
    rintro ⟨c, -, hc⟩
    have h2 := (derivationReduction_lemma2 C P c).2
    rw [hc, hs.2] at h2
    apply hne
    have : f + -g = 0 := by rw [← hc, ← h2, map_zero]
    linear_combination this
  exact hGp _ hfg hnc ⟨derivationReduction_lemma5 C P hs.1, 0, L.zero_mem, by simpa using hlt⟩

theorem value_pow_at_place {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (P : C.CurvePlace₂)
    {f : C.F} (hf : DerivationReductionDef1 C P f) (n : ℕ) :
    DerivationReductionDef1 C P (f ^ n) ∧ C.vl P (f ^ n) = C.vl P f ^ n := by
  induction n with
  | zero => simpa using derivationReduction_lemma2 C P 1
  | succ n ih =>
    have := derivationReduction_lemma6 C P ih.1 hf
    rw [pow_succ, pow_succ]
    exact ⟨this.1, by rw [this.2, ih.2]⟩

end PadicSections.G.Mv
