import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.RealInequality
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.EligibleFormCount.Count

theorem countOfH_holds : CountOfH := by
  classical
  intro hff p _ C k _ _ w ι hfam
  obtain ⟨Tw, g₁, hTw, Q, hQ, hT, c, C₀, C', hC', hev⟩ := hfam
  refine ⟨Tw, g₁, hTw, Q ^ (-(2 * (C.N : ℝ) ^ 2)) / (((C₀ + 1 : ℕ) : ℝ) * C') / ((c + 1 : ℕ) : ℝ),
    div_pos (div_pos (Real.rpow_pos_of_pos hQ _) (mul_pos (by exact_mod_cast Nat.succ_pos C₀) hC'))
      (by exact_mod_cast Nat.succ_pos c), ?_⟩
  filter_upwards [hev] with e he
  obtain ⟨he2, ι', _, t, m, hgood, hmul, hsum, hm⟩ := he
  have hfin : (Tw.Floor e).Finite := hff k Tw e
  refine ⟨hfin, ?_⟩
  set G : Set Tw.Dat := {t | t ∈ Tw.Floor e ∧ ∃ f, Good C k w ι Tw g₁ e t f} with hG
  set D : Finset Tw.Dat := Finset.univ.image t with hD
  have hD1 : D.card ≤ G.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (hfin.subset fun _ h => h.1)
    intro a ha
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨f, hf⟩ := hgood y
    exact ⟨⟨f, hf.mem⟩, f, hf⟩
  have hD2 : Fintype.card ι' ≤ D.card * (c + 1) := by
    rw [← Finset.card_univ, hD, mul_comm]
    refine Finset.card_le_mul_card_image _ _ fun a ha => ?_
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 ha
    exact (hmul y₀).trans (Nat.le_succ c)
  have h2 : ((∑ y, m y : ℕ) : ℝ) ≤
      ((D.card * (c + 1) : ℕ) : ℝ) * (C' * Q ^ ((e * C.N * (C.N - 1) / 2 : ℝ))) := by
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun y _ => hm y) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hC' (Real.rpow_pos_of_pos hQ _)).le
    exact_mod_cast hD2
  have h1 : Q ^ (C.N ^ 2 * (e - 2)) ≤ ((C₀ + 1 : ℕ) : ℝ) * ((∑ y, m y : ℕ) : ℝ) :=
    hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ C₀) (Nat.cast_nonneg _))
  have key := ArtinGaloisProofs.B3low.count_real Q hQ C.N e he2 (C₀ + 1) C' hC' (D.card * (c + 1)) (∑ y, m y) h1 h2
  rw [hT e, hTw.rank, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast Nat.succ_pos c)]
  refine key.trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD1) (Nat.cast_nonneg _)

end ArtinAllFieldsProofs.EligibleFormCount.Count
