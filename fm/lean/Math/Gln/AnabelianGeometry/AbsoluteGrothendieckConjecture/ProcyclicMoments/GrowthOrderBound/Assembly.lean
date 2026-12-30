import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem real_level_inequality_div_sub_one {L S T X h' e : ℝ} (he : 3 ≤ e) (_hX : 0 ≤ X) (_hh : 0 ≤ h') (_hT : 0 ≤ T)
    (h1 : L ≤ S) (h2 : L ≤ X) (h3 : (e - 1) * T / 2 - h' ≤ S) :
    L - S + T ≤ 2 * (X + h') / (e - 1) := by
  have he1 : 0 < e - 1 := by linarith
  rw [le_div_iff₀ he1]
  by_cases hc : T * (e - 1) ≤ 2 * (X + h')
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) he1.le]
  · push Not at hc
    have hb : L - S + T ≤ X + h' - (e - 3) * T / 2 := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e - 3) (by linarith : (0 : ℝ) ≤ T * (e - 1) - 2 * (X + h')),
      mul_le_mul_of_nonneg_right hb he1.le]

theorem o_level (h1 : TensorMassWeightBound p) (h1b : TensorMassCellBound p) (h2 : CoeffModCyclotomicShiftBound p) (h3 : ClassesModPInDualBasis p) (h4 : WeightLowerBound₂ p)
    {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (hFT : FT p μ 1) (e : ℕ) (he : 3 ≤ e) (Q : ℝ)
    (hQ : 1 ≤ Q) (hcell : ∀ a f, IsInd p f (cell p e a) → ‖μ f‖ ≤ Q) (a : Lat p ι)
    (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : IsInd p f (cell p 1 a)) :
    ‖μ f‖ ≤ (p : ℝ) ^ (2 * (Real.logb p Q + Fintype.card ι / ((p : ℝ) - 1)) / ((e : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow p e
  have he1 : 1 ≤ e := by omega
  have he2 : 2 ≤ e := by omega
  have hB0 : 0 ≤ (p : ℝ) ^ (2 * (Real.logb p Q + Fintype.card ι / ((p : ℝ) - 1)) / ((e : ℝ) - 1)) :=
    (Real.rpow_pos_of_pos hp0 _).le
  have hbet : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f' : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f' x = tens p (levelBinomialFunction p e) K x :=
    tens_real p (levelBinomialFunction p e) (del p e) (fun i j => ((j.choose i : ℕ) : ℂ_[p])) (p ^ e) (p ^ e)
      (fun i _ x => (binomial_basis_holds p).1 e i x) (fun K hK => del_real p e K hK)
  have descentField2 : ∀ K : ι → ℕ, (∀ l, K l < p ^ e) →
      ∃ f' : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f' x = tens p (gam p e ζ) K x :=
    tens_real p (gam p e ζ) (levelBinomialFunction p e) (DualBasisMatrix p e ζ) (p ^ e) (p ^ e)
      (fun j hj x => gam_eq p e ζ j hj x) hbet
  have hO1 := h1 ι μ e ζ he1 hζ hFT
  have hO1b := h1b ι μ e ζ Q he1 hζ (by linarith) hcell
  have hSB : TensorWeightedMassBound p μ (gam p e ζ) (fun k => P p (wk p e k - 2 * k / (p : ℝ) ^ e)) (p ^ e)
      ((p : ℝ) ^ (2 * (Real.logb p Q + Fintype.card ι / ((p : ℝ) - 1)) / ((e : ℝ) - 1))) := by
    intro K hK g hg
    have g1 := hO1 K hK g hg
    have g2 := hO1b K hK g hg
    beta_reduce at g1 g2 ⊢
    rw [Finset.prod_const_one, mul_one] at g2
    rw [P_sum] at g1 ⊢
    have eS : ∑ l, (wk p e (K l) - 2 * (K l : ℝ) / (p : ℝ) ^ e) =
        ∑ l, wk p e (K l) - 2 * (∑ l, (K l : ℝ)) / (p : ℝ) ^ e := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [eS]
    have hS : ((e : ℝ) - 1) * (2 * (∑ l, (K l : ℝ)) / (p : ℝ) ^ e) / 2 -
        Fintype.card ι / ((p : ℝ) - 1) ≤ ∑ l, wk p e (K l) := by
      have hterm : ∀ l ∈ (Finset.univ : Finset ι), ((e : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e -
          1 / ((p : ℝ) - 1) ≤ wk p e (K l) := by
        intro l _
        have h4l := h4 e (K l) he1 (hK l)
        have hpp : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e :=
          div_nonneg (mul_nonneg (div_nonneg hp0.le (by linarith)) (Nat.cast_nonneg _))
            (pow_nonneg hp0.le _)
        have hsplit : ((e : ℝ) - 1 + p / ((p : ℝ) - 1)) * (K l : ℝ) / (p : ℝ) ^ e =
            ((e : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e + (p : ℝ) / ((p : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e := by
          ring
        linarith
      calc ((e : ℝ) - 1) * (2 * (∑ l, (K l : ℝ)) / (p : ℝ) ^ e) / 2 - Fintype.card ι / ((p : ℝ) - 1)
          = ∑ l, (((e : ℝ) - 1) * (K l : ℝ) / (p : ℝ) ^ e - 1 / ((p : ℝ) - 1)) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ ∑ l, wk p e (K l) := Finset.sum_le_sum hterm
    rcases (norm_nonneg (μ g)).lt_or_eq with hN | hN
    swap
    · rw [← hN, zero_mul]; exact hB0
    have hNL : ‖μ g‖ = (p : ℝ) ^ (Real.logb p ‖μ g‖) := (Real.rpow_logb hp0 hp1.ne' hN).symm
    have i1 : Real.logb p ‖μ g‖ ≤ ∑ l, wk p e (K l) := by
      rw [hNL, P, ← Real.rpow_add hp0] at g1
      have g1' : (p : ℝ) ^ (Real.logb p ‖μ g‖ + -∑ l, wk p e (K l)) ≤ (p : ℝ) ^ (0 : ℝ) := by
        rwa [Real.rpow_zero]
      rw [Real.rpow_le_rpow_left_iff hp1] at g1'
      linarith
    have i2 : Real.logb p ‖μ g‖ ≤ Real.logb p Q := Real.logb_le_logb_of_le hp1 hN g2
    have hX : 0 ≤ Real.logb p Q := Real.logb_nonneg hp1 hQ
    have hT : 0 ≤ 2 * (∑ l, (K l : ℝ)) / (p : ℝ) ^ e :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun l _ => Nat.cast_nonneg _))
        (pow_nonneg hp0.le _)
    have hh : 0 ≤ (Fintype.card ι : ℝ) / ((p : ℝ) - 1) :=
      div_nonneg (Nat.cast_nonneg _) (by linarith)
    have key := real_level_inequality_div_sub_one (show (3 : ℝ) ≤ e by exact_mod_cast he) hX hh hT i1 i2 hS
    rw [hNL, P, ← Real.rpow_add hp0]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hA : ∀ b < p ^ 1, ∀ k < p ^ e, ‖LevelOneClassCoeff p ζ k b‖ * 1 ≤ P p (wk p e k - 2 * k / (p : ℝ) ^ e) := by
    intro b _ k hk
    rw [mul_one, LevelOneClassCoeff]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (P_pos p _).le fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_int_le_one p _)).trans
      (h2 e ζ he2 hζ k i hk)
  have hdel := tensorPower_changeOfBasis_bound p ι μ (del p 1) (gam p e ζ) (fun b k => LevelOneClassCoeff p ζ k b) (fun _ => 1)
    (fun k => P p (wk p e k - 2 * k / (p : ℝ) ^ e)) (p ^ 1) (p ^ e) _
    (fun b _ x => h3 e ζ he1 hζ b x) hA (fun _ => (P_pos p _).le) descentField2 (fun _ => zero_le_one) hB0 hSB
  have hKl : ∀ l, (fun l => ap p 1 (a l)) l < p ^ 1 := fun l => ap_lt p 1 (a l)
  have := hdel (fun l => ap p 1 (a l)) hKl f (fun x => by
    rw [tens_del]
    by_cases hx : x ∈ cell p 1 a
    · rw [(hf x).1 hx, if_pos ((mem_cell_iff p 1 a x).1 hx)]
    · rw [(hf x).2 hx, if_neg (fun h => hx ((mem_cell_iff p 1 a x).2 h))])
  rwa [Finset.prod_const_one, mul_one] at this

theorem o_of_cuts (h1 : TensorMassWeightBound p) (h1b : TensorMassCellBound p) (h2 : CoeffModCyclotomicShiftBound p) (h3 : ClassesModPInDualBasis p) (h4 : WeightLowerBound₂ p) :
    AbsoluteGrothendieck.ScaledProcyclicMoments.OrderOneCellMassBound p := by
  intro ι _ μ j hFT hgr a f hf
  obtain ⟨C, n₁, hC⟩ := hgr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hh'0 : 0 ≤ (Fintype.card ι : ℝ) / ((p : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hc0 : 0 ≤ Real.logb p (max C 1) := Real.logb_nonneg hp1 hC1
  have key : ∀ e : ℕ, n₁ ≤ e → 3 ≤ e → Real.logb p ‖μ f‖ ≤ 0 ∨ Real.logb p ‖μ f‖ ≤
      2 * ((j : ℝ) * e + (Real.logb p (max C 1) + Fintype.card ι / ((p : ℝ) - 1))) / ((e : ℝ) - 1) := by
    intro e hen he3
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (j * e) := one_le_pow₀ hp1.le
    have hQ : (1 : ℝ) ≤ max C 1 * (p : ℝ) ^ (j * e) := one_le_mul_of_one_le_of_one_le hC1 hpow
    have hcell : ∀ a g, IsInd p g (cell p e a) → ‖μ g‖ ≤ max C 1 * (p : ℝ) ^ (j * e) := fun a g hg =>
      (hC e hen a g hg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h5 := o_level p h1 h1b h2 h3 h4 μ hFT e he3 _ hQ hcell a f hf
    have hlog : Real.logb p (max C 1 * (p : ℝ) ^ (j * e)) = Real.logb p (max C 1) + (j : ℝ) * e := by
      rw [Real.logb_mul (by linarith) (by positivity), Real.logb_pow, Real.logb_self_eq_one hp1]
      push_cast; ring
    rw [hlog] at h5
    rcases (norm_nonneg (μ f)).lt_or_eq with hN | hN
    · right
      have := Real.logb_le_logb_of_le hp1 hN h5
      rw [Real.logb_rpow hp0 hp1.ne'] at this
      calc Real.logb p ‖μ f‖ ≤ _ := this
        _ = _ := by ring
    · left; rw [← hN, Real.logb_zero]
  rw [← Real.rpow_natCast]
  by_contra hlt
  push Not at hlt
  have hN : 0 < ‖μ f‖ := lt_trans (Real.rpow_pos_of_pos hp0 _) hlt
  have hδ : 0 < Real.logb p ‖μ f‖ - ((2 * j : ℕ) : ℝ) := by
    have := Real.logb_lt_logb hp1 (Real.rpow_pos_of_pos hp0 _) hlt
    rw [Real.logb_rpow hp0 hp1.ne'] at this
    linarith
  set δ := Real.logb p ‖μ f‖ - ((2 * j : ℕ) : ℝ) with hδdef
  set c₀ := Real.logb p (max C 1) + Fintype.card ι / ((p : ℝ) - 1) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; linarith
  obtain ⟨e, he⟩ := exists_nat_gt (max (n₁ : ℝ) 3 + 2 * ((j : ℝ) + c₀) / δ + 1)
  have hm1 : (n₁ : ℝ) ≤ max (n₁ : ℝ) 3 := le_max_left _ _
  have hm2 : (3 : ℝ) ≤ max (n₁ : ℝ) 3 := le_max_right _ _
  have hfrac : 0 ≤ 2 * ((j : ℝ) + c₀) / δ := div_nonneg (by positivity) hδ.le
  have hen : n₁ ≤ e := by exact_mod_cast (show (n₁ : ℝ) ≤ e by linarith)
  have he3 : 3 ≤ e := by exact_mod_cast (show (3 : ℝ) ≤ e by linarith)
  have hepos : (0 : ℝ) < (e : ℝ) - 1 := by linarith
  have hlt2 : 2 * ((j : ℝ) + c₀) < δ * ((e : ℝ) - 1) := by
    have : 2 * ((j : ℝ) + c₀) / δ < (e : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ hδ] at this
    linarith
  have hsplit : 2 * ((j : ℝ) * e + c₀) / ((e : ℝ) - 1) = 2 * j + 2 * ((j : ℝ) + c₀) / ((e : ℝ) - 1) := by
    field_simp; ring
  have hsmall : 2 * ((j : ℝ) + c₀) / ((e : ℝ) - 1) < δ := by
    rw [div_lt_iff₀ hepos]; linarith
  have h2j : (((2 * j : ℕ)) : ℝ) = 2 * j := by push_cast; ring
  rcases key e hen he3 with hk | hk
  · have : (0 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [hsplit] at hk
    linarith

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
