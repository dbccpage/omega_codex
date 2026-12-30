import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.TwoHalves

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem derivationReduction_lemma3 (C : Cv K Ω) (V : C.CurvePlace₂) {c : Ω} (hc : c ≠ 0) :
    V.1.valuation (algebraMap Ω C.F c) = 1 := by
  have h1 : algebraMap Ω C.F c ∈ V.1 := V.2.1 c
  have h2 : algebraMap Ω C.F c⁻¹ ∈ V.1 := V.2.1 c⁻¹
  have hne : algebraMap Ω C.F c ≠ 0 := by rwa [map_ne_zero]
  have le1 := (V.1.valuation_le_one_iff _).2 h1
  have le2 := (V.1.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at le2
  have h0 : V.1.valuation (algebraMap Ω C.F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  exact le_antisymm le1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 le2)

theorem derivationReduction_lemma9 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} {a b : Ω}
    (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1)
    (hb : V.1.valuation (f - algebraMap Ω C.F b) < 1) : a = b := by
  by_contra hne
  have hsub : a - b ≠ 0 := sub_ne_zero.2 hne
  have h1 := derivationReduction_lemma3 C V hsub
  have : algebraMap Ω C.F (a - b) = (f - algebraMap Ω C.F b) - (f - algebraMap Ω C.F a) := by
    rw [map_sub]; ring
  have hlt : V.1.valuation (algebraMap Ω C.F (a - b)) < 1 := by
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  rw [h1] at hlt
  exact lt_irrefl _ hlt

theorem derivationReduction_lemma10 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} {a : Ω}
    (ha : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, ha⟩
  unfold Cv.vl
  rw [dif_pos hex]
  exact derivationReduction_lemma9 C V (Classical.choose_spec hex) ha

def DerivationReductionDef1 (C : Cv K Ω) (V : C.CurvePlace₂) (f : C.F) : Prop :=
  ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1

theorem derivationReduction_lemma8 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} (hf : DerivationReductionDef1 C V f) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨a, ha⟩ := hf
  rw [derivationReduction_lemma10 C V ha]; exact ha

theorem derivationReduction_lemma2 (C : Cv K Ω) (V : C.CurvePlace₂) (c : Ω) :
    DerivationReductionDef1 C V (algebraMap Ω C.F c) ∧ C.vl V (algebraMap Ω C.F c) = c := by
  have h : V.1.valuation (algebraMap Ω C.F c - algebraMap Ω C.F c) < 1 := by simp
  exact ⟨⟨c, h⟩, derivationReduction_lemma10 C V h⟩

theorem derivationReduction_lemma5 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} (hf : DerivationReductionDef1 C V f) : f ∈ V.1 := by
  have h := derivationReduction_lemma8 C V hf
  have : f = (f - algebraMap Ω C.F (C.vl V f)) + algebraMap Ω C.F (C.vl V f) := by ring
  rw [this]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 h.le) (V.2.1 _)

theorem derivationReduction_lemma1 (C : Cv K Ω) (V : C.CurvePlace₂) {f g : C.F} (hf : DerivationReductionDef1 C V f)
    (hg : DerivationReductionDef1 C V g) :
    DerivationReductionDef1 C V (f + g) ∧ C.vl V (f + g) = C.vl V f + C.vl V g := by
  have h : V.1.valuation (f + g - algebraMap Ω C.F (C.vl V f + C.vl V g)) < 1 := by
    have : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
        (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
      rw [map_add]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (derivationReduction_lemma8 C V hf) (derivationReduction_lemma8 C V hg))
  exact ⟨⟨_, h⟩, derivationReduction_lemma10 C V h⟩

theorem derivationReduction_lemma7 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} (hf : DerivationReductionDef1 C V f) :
    DerivationReductionDef1 C V (-f) ∧ C.vl V (-f) = -C.vl V f := by
  have h : V.1.valuation (-f - algebraMap Ω C.F (-C.vl V f)) < 1 := by
    have : -f - algebraMap Ω C.F (-C.vl V f) = -(f - algebraMap Ω C.F (C.vl V f)) := by
      rw [map_neg]; ring
    rw [this, Valuation.map_neg]; exact derivationReduction_lemma8 C V hf
  exact ⟨⟨_, h⟩, derivationReduction_lemma10 C V h⟩

theorem derivationReduction_lemma6 (C : Cv K Ω) (V : C.CurvePlace₂) {f g : C.F} (hf : DerivationReductionDef1 C V f)
    (hg : DerivationReductionDef1 C V g) :
    DerivationReductionDef1 C V (f * g) ∧ C.vl V (f * g) = C.vl V f * C.vl V g := by
  have h : V.1.valuation (f * g - algebraMap Ω C.F (C.vl V f * C.vl V g)) < 1 := by
    have : f * g - algebraMap Ω C.F (C.vl V f * C.vl V g) =
        (f - algebraMap Ω C.F (C.vl V f)) * g +
          algebraMap Ω C.F (C.vl V f) * (g - algebraMap Ω C.F (C.vl V g)) := by
      rw [map_mul]; ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le (derivationReduction_lemma8 C V hf)
        ((V.1.valuation_le_one_iff _).2 (derivationReduction_lemma5 C V hg))
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _)))
        (derivationReduction_lemma8 C V hg)
  exact ⟨⟨_, h⟩, derivationReduction_lemma10 C V h⟩

theorem derivationReduction_lemma4 (C : Cv K Ω) (V : C.CurvePlace₂) {f : C.F} (hf : DerivationReductionDef1 C V f)
    (h0 : C.vl V f ≠ 0) :
    DerivationReductionDef1 C V f⁻¹ ∧ C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  set a := C.vl V f
  have hs := derivationReduction_lemma8 C V hf
  have ha1 := derivationReduction_lemma3 C V h0
  have hv1 : V.1.valuation f = 1 := by
    have hs' : V.1.valuation (f - algebraMap Ω C.F a) < V.1.valuation (algebraMap Ω C.F a) := by
      rw [ha1]; exact hs
    have key : V.1.valuation ((f - algebraMap Ω C.F a) + algebraMap Ω C.F a) = 1 := by
      rw [← ha1]
      exact Valuation.map_add_eq_of_lt_right _ hs'
    simpa using key
  have hf0 : f ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
  have ha0 : algebraMap Ω C.F a ≠ 0 := by rwa [map_ne_zero]
  have h : V.1.valuation (f⁻¹ - algebraMap Ω C.F a⁻¹) < 1 := by
    have : f⁻¹ - algebraMap Ω C.F a⁻¹ =
        -(f - algebraMap Ω C.F a) * (f⁻¹ * (algebraMap Ω C.F a)⁻¹) := by
      rw [map_inv₀]; field_simp; ring
    rw [this, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hv1, ha1]
    simpa using hs
  exact ⟨⟨_, h⟩, derivationReduction_lemma10 C V h⟩

end PadicSections.G.Mv
