import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.AnticoncentrationTransfer
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

theorem a4_mono {B : Base} (W : TowerWithFamilies B) (A : ℕ) (C₁ C' C : ℝ) (h : W.A4 ⟨A, C₁, C'⟩) (hC : C' ≤ C) :
    W.A4 ⟨A, C₁, C⟩ := by
  have hcond : ∀ π, 1 ≤ B.cond π := fun π => (h.rank π).2
  refine ⟨h.rank, h.star, ?_, h.b41, h.hol, h.summ, h.eq, ?_, h.b43, ?_, h.zero_repulsion, h.pairing_lower_bound, ?_⟩
  · obtain ⟨K, hK⟩ := h.count
    refine ⟨K, fun Q hQ => ⟨(hK Q hQ).1, ?_⟩⟩
    have h1 := (hK 1 le_rfl).2
    rw [Real.one_rpow, mul_one] at h1
    have hK0 : 0 ≤ K := le_trans (Nat.cast_nonneg _) h1
    exact (hK Q hQ).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hC) hK0)
  · intro ε hε
    obtain ⟨K, hK⟩ := h.b42 ε hε
    refine ⟨K, fun π π' hπ hπ' z hz => ?_⟩
    have hb : 1 ≤ B.cond π * B.cond π' * (1 + ‖z‖) := by
      have := hcond π; have := hcond π'
      have : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have h1 := hK π π' hπ hπ' z hz
    have hK0 : 0 ≤ K := by
      by_contra hneg
      replace hneg := lt_of_not_ge hneg
      have : K * (B.cond π * B.cond π' * (1 + ‖z‖)) ^ (C' * max (-z.re) 0 + ε) < 0 :=
        mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by linarith) _)
      linarith [norm_nonneg (W.DD π π' z)]
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb ?_) hK0)
    have : 0 ≤ max (-z.re) 0 := le_max_right _ _
    show C' * max (-z.re) 0 + ε ≤ C * max (-z.re) 0 + ε
    nlinarith
  · obtain ⟨b, r, G, K, hr, hb, h0, h1, hG, hGb, hz⟩ := h.maj
    refine ⟨b, r, G, K, hr.trans hC, hb, h0, h1, hG, fun z hz' => ?_, hz⟩
    have hK0 : 0 ≤ K := by
      have hϑ : (0 : ℝ) ≤ (⟨A, C₁, C'⟩ : Consts).ϑ := by unfold Consts.ϑ; positivity
      have e := hGb 0 (by rw [Complex.zero_re]; linarith)
      simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at e
      exact le_trans (norm_nonneg _) e
    exact (hGb z hz').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) hC) hK0)
  · obtain ⟨K, hK0, hK⟩ := h.brumleyBound₂
    refine ⟨K, hK0, fun π π' hπ hπ' t => le_trans ?_ (hK π π' hπ hπ' t)⟩
    have hb : 1 ≤ B.cond π * B.cond π' * (1 + |t|) := by
      have := hcond π; have := hcond π'
      have : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) hK0.le


theorem T1_true {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (i : Fam Tw) : (2 : ℝ) ≤ Tw.T i.1 := by
  obtain ⟨t, ht, -⟩ := i.2.2
  obtain ⟨f, hm⟩ := ht
  obtain ⟨w₀, hw₀⟩ := Tw.ne
  have h2 : 2 ≤ i.1 := (hm.2.2.2.1 w₀ hw₀).1
  calc (2 : ℝ) ≤ 2 ^ i.1 := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ i.1 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ Tw.T i.1 := T_ge Tw i.1

set_option maxHeartbeats 800000 in
theorem axT : ArtinGaloisProofs.TraceWeightEstimate.AxT := by
  intro hM hPl hA3 hA4 k _ _ hS T hb
  obtain ⟨A₀', hA4'⟩ := hA4 k k k k hS T hb
  refine ⟨max (max A₀' T.d) 1, fun A hA => ?_⟩
  obtain ⟨C', hC'1, hA4''⟩ := hA4' A (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hA)
  refine ⟨C', fun C₁ C hC₁ hCm => ?_⟩
  obtain ⟨N₀, hA3'⟩ := hA3 k k k k hS T ⟨A, C₁, C⟩
  refine ⟨N₀, fun Tw n gc D hN hN₀ hgc hA5 => ?_⟩
  obtain ⟨hprob, hinv, hsup, hl31, hl32⟩ := hA3' Tw n gc D hb hN hN₀
  have hdA : T.d ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hA
  have h1A : 1 ≤ A := le_trans (le_max_right _ _) hA
  refine ⟨hPl k, ⟨h1A, hC₁, le_trans hC'1 hCm, ?_⟩, fun i => T1_true Tw i, ⟨hprob, hinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsup, hl31, hl32⟩,
    a4_mono _ A C₁ C' C (hA4'' C₁ Tw n gc D) hCm, hA5, ?_, ?_⟩
  · show T.d ≤ 2 * A + 1
    omega
  · intro i
    show IsProbabilityMeasure (Measure.dirac ())
    infer_instance
  · intro i l l' _
    exact le_rfl
  · intro i; exact trivial
  · intro i l l' _ _ b _ b' _; exact trivial
  · intro i l b _; exact trivial
  · intro i l b _
    refine ⟨measurable_from_top, ‖b ()‖, fun o => le_of_eq (by rfl)⟩
  · refine ⟨1, fun i l hl => ⟨?_, ?_⟩⟩
    · show Module.Finite ℂ (⊤ : Submodule ℂ (Unit → ℂ))
      infer_instance
    · show ((Module.finrank ℂ (⊤ : Submodule ℂ (Unit → ℂ)) : ℕ) : ℝ) ≤ (1 : ℕ) * (1 + Real.log l) ^ (1 : ℕ)
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
      have := Real.log_nonneg hl
      push_cast
      linarith
  · exact ArtinGalois.PW.g1trueF_holds hM k k k k hS T Tw n gc D hb hN hgc
  · intro i
    refine ⟨fun o o' => Subsingleton.elim (α := Unit) o o', fun π s m o => ?_⟩
    show (if (m : ℕ) = 1 then (1 : ℂ) else 0) = if m = 1 then 1 else 0
    simp [PNat.coe_eq_one_iff]

end ArtinGaloisProofs.TraceWeightEstimate
