import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.Defs
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.DegreeQuotientField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree

theorem pointField_nsmul_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type} [Field k]
    [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (X : T.M) (n : ℕ) : T.fl (n • X) ≤ T.fl X := by
  have h0 : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem
  have hn : T.fl (-X) ≤ T.fl X := by
    have := hT.o5d 0 X
    rw [zero_sub, h0, bot_sup_eq] at this
    exact this
  induction n with
  | zero => rw [zero_smul, h0]; exact bot_le
  | succ n ih =>
    have := hT.o5d (n • X) (-X)
    rw [sub_neg_eq_add, ← succ_nsmul] at this
    exact this.trans (sup_le ih hn)

theorem dgQ_of (hPp : MultiplicationByIntegerProperty) : DgQ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT X
  have hC := (Products₂.c0 p K k Ω hp hU).1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have qe : ∀ Y : T.M, SectionRatioField K k Ω T Y ≤ PointFieldOverBase K k Ω T Y := by
    intro Y
    refine sup_le le_sup_left ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro a ⟨N, f, g, hN, hf, hg, hgY, rfl⟩
    obtain ⟨B, hB, hBs, hBY⟩ := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 N 0 {Y} hN hF0
    have hd : T.ThetaTranslateProduct B Y ≠ 0 := hBY Y (Finset.mem_singleton_self Y)
    have r1 := ((hf B hB hBs).1 Y hd).1
    have r2 := ((hg B hB hBs).1 Y hd).1
    have : f Y / g Y = (f Y / T.ThetaTranslateProduct B Y) / (g Y / T.ThetaTranslateProduct B Y) := by
      field_simp
    rw [this]
    exact div_mem r1 r2
  refine ⟨qe X, ?_, sup_le_sup_left (pointField_nsmul_le T hT X p) _⟩
  refine sup_le le_sup_left ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro a ⟨N, f, g, hN, hf, hg, hgY, rfl⟩
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hf' := (hPp p K k Ω hp hU h T hT).2 (k0 K k Ω) N 0 f p hC hN hF0 hf hp1
  have hg' := (hPp p K k Ω hp hU h T hT).2 (k0 K k Ω) N 0 g p hC hN hF0 hg hp1
  rw [smul_zero] at hf' hg'
  have hN' : 2 ≤ p ^ 2 * N := le_trans hN (Nat.le_mul_of_pos_left N (by positivity))
  apply le_sup_right (a := k0 K k Ω)
  apply IntermediateField.subset_adjoin
  exact ⟨p ^ 2 * N, _, _, hN', hf', hg', hgY, rfl⟩

end PadicSections.G.DegreeQuotientField
