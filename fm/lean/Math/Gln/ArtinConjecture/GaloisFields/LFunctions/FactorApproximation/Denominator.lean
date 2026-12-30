import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.MollifierDefect
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorApproximation.InverseApproximation
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGalois.MeanValueTheory
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.DenominatorFactorBound
set_option maxHeartbeats 800000

theorem denominatorApproximation_holds : DenominatorFactorReduction := by
  intro hT h61 h62 hn63 c
  obtain ⟨⟨hmono, hmexp, -⟩, -, -, -, hsymm, -, -⟩ := hT
  obtain ⟨C1, h61⟩ := h61 c
  obtain ⟨eA, h62⟩ := h62 c
  obtain ⟨C2, eB, hn63⟩ := hn63 c
  refine ⟨max C2 0, max (max eA eB) 0, fun e₁ he₁ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₁
  obtain ⟨⟨heA, heB⟩, he0⟩ := he₁
  obtain ⟨N1, hn63⟩ := hn63 e₁ heB
  refine ⟨max N1 ⌈2 * e₁ + 4⌉₊, fun B W hN hx nB ε hε => ?_⟩
  have hN1 : N1 ≤ W.N := le_trans (le_max_left _ _) hN
  have hN2 : 2 * e₁ + 4 ≤ (W.N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  set ε' : ℝ := ε / 16 with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨⟨Kr, Tr, hKr, hrho⟩, hls⟩ := h61 B W hx
  obtain ⟨K1, T1, hK1, hls⟩ := hls ε' hε0
  obtain ⟨K2, T2, hK2, hnum⟩ := hn63 B W hN1 hx nB ε' hε0
  obtain ⟨K3, T3, hK3, hlong⟩ := h62 e₁ heA B W hx ε' hε0
  set Q : ℝ := Real.exp (6 * e₁ + 12) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by linarith)
  set δ : ℝ := ε' / (16 * Q ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨T4, hb43⟩ := hx.a4.b43 c.C₁ δ hδ0
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  set K := max 1 (max K1 (max K2 K3)) with hK
  have hKa : 1 ≤ K := le_max_left _ _
  have hKb : K1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKc : K2 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hKd : K3 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨32 * K ^ 6, max (max Tr (max T1 (max T2 T3))) (max T4 (max (Real.exp 2) (Real.exp (1 / c.ϑ)))),
    by positivity, fun i hTi M hM α hα h h₁ hh ξ hξ => ?_⟩
  simp only [max_le_iff] at hTi
  obtain ⟨⟨hTr, hT1, hT2, hT3⟩, hT4, hT2e, hTϑ⟩ := hTi
  have hParameterPos : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos _) hT2e
  have hL2 : 2 ≤ W.𝓛 i := (Real.le_log_iff_exp_le hParameterPos).2 hT2e
  have hL1 : 1 ≤ W.𝓛 i := by linarith
  have hLϑ : 1 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hParameterPos).2 hTϑ
  have hι : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hιϑ : W.ι i ≤ c.ϑ := by
    unfold TowerWithFamilies.ι
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hϑ).1 hLϑ
    linarith
  have hTexp : ∀ x : ℝ, W.T i ^ x = Real.exp (W.𝓛 i * x) := fun x => Real.rpow_def_of_pos hParameterPos x
  have hTge : 1 ≤ W.T i := le_trans (Real.one_le_exp (by norm_num)) hT2e
  set t := W.T i ^ ε' with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hTge hε0.le
  set U := K * t with hU
  have hU1 : 1 ≤ U := by nlinarith
  have hUt : t ≤ U := by nlinarith
  set Y := W.T i ^ e₁ with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hTge he0
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => ((hmono B.toPlaces hx.pl).1 p).2.2.2
  have hdat : ∀ π, W.Pool c i π → ∀ x : ℝ, W.ι i ≤ x →
      Summable (fun p => ‖sh (W.dat π) x p‖ ^ 2) ∧ nsq (sh (W.dat π) x) ≤ δ * W.𝓛 i := by
    intro π hπ x hxι
    refine ⟨hx.a4.summ π hπ.1 x (lt_of_lt_of_le hι hxι), ((hb43 (W.T i) hT4 x (le_trans ?_ hxι)).2 π hπ.1 hπ.2)⟩
    rw [TowerWithFamilies.ι, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hh1 : h₁ = kindPointMembers ∨ h₁ = hmL := by rcases hh with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e]
  have hh0 : IsHalf h := by rcases hh with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [IsHalf, e]
  have hα0 : 0 ≤ α.re := by rcases hα with e | ⟨e, -⟩ <;> [simp [e]; linarith]
  set a := sh (hv W (h ξ)) α with ha
  have hinv : ∀ ξ₁, OnC W c i M ξ₁ → ‖(ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α)⁻¹‖ ≤ U := by
    intro ξ₁ hξ₁
    rcases hα with rfl | ⟨hα3, -⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hKb (by positivity))
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (((hls i hT1 M hM ξ hξ).2 ξ₁ hξ₁).2.2)
      · rw [DH_hmL_mems_comm hsymm hx hL1 hιϑ hξ hξ₁]
        exact (((hls i hT1 M hM ξ₁ hξ₁).2 ξ hξ).2.2)
    · obtain ⟨l2, hm⟩ := mems_length_le_two_and_re_bounds_of_onC hx hL1 hξ
      obtain ⟨l2', hm'⟩ := hmL_length_and_re_bounds hx hL1 hξ
      obtain ⟨k2, km⟩ := mems_length_le_two_and_re_bounds_of_onC hx hL1 hξ₁
      obtain ⟨k2', km'⟩ := hmL_length_and_re_bounds hx hL1 hξ₁
      have hsum : (h ξ).length ≤ 2 ∧ (h₁ ξ₁).length ≤ 2 ∧ ∀ x ∈ h ξ, ∀ y ∈ h₁ ξ₁,
          W.Pool c i x.1 ∧ W.Pool c i y.1 ∧ -W.ι i ≤ x.2.re + y.2.re := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨l2, k2', fun x hx' y hy => ⟨(hm x hx').1, (km' y hy).1, by linarith [(hm x hx').2.1, (km' y hy).2.1]⟩⟩
        · exact ⟨l2', k2, fun x hx' y hy => ⟨(hm' x hx').1, (km y hy).1, by linarith [(hm' x hx').2.1, (km y hy).2.1]⟩⟩
      refine le_trans (norm_inv_DH_le_pow_four (W := W) _ _ hsum.1 hsum.2.1 α (Real.exp (δ * W.𝓛 i)) (Real.one_le_exp (by positivity)) ?_)
        (le_trans ?_ hUt)
      · intro x hx' y hy
        obtain ⟨px, py, hre⟩ := hsum.2.2 x hx' y hy
        have hz : 2 * W.ι i ≤ (α + x.2 + y.2).re := by simp only [Complex.add_re]; linarith
        exact norm_inv_DL_le hmono hx _ _ px.1 (pool_star hx py).1 _ (by linarith) _
          (hdat _ px _ (by linarith)).2 (hdat _ (pool_star hx py) _ (by linarith)).2
      · rw [← Real.exp_nat_mul, ht, hTexp]
        refine Real.exp_le_exp.2 ?_
        have : δ * 4 ≤ ε' := by
          rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hQ1) hε0.le]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ W.𝓛 i)]
  obtain ⟨hcuts, hmin⟩ := hnum i hT2 M hM α hα h h₁ hh0 hh1 ξ hξ
  have hKt : K2 * t ≤ U := mul_le_mul_of_nonneg_right hKc (by positivity)
  have hpt : ∀ ξ₁, OnC W c i M ξ₁ →
      ‖denReg a (hv W (h₁ ξ₁)) Y‖ ≤ 3 * U ^ 3 ∧
      ‖(ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α)⁻¹ - denReg a (hv W (h₁ ξ₁)) Y‖ ≤ 16 * U ^ 5 *
        (‖1 - lengthTruncatedExponential (-pw a (hv W (h₁ ξ₁))) Y * lengthTruncatedExponential (pw a (hv W (h₁ ξ₁))) Y‖ ^ 2 +
          min 1 ‖ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α - numReg a (hv W (h₁ ξ₁)) Y‖) := fun ξ₁ hξ₁ =>
    point _ _ _ U hU1 ((hcuts ξ₁ hξ₁).2.trans hKt) ((hcuts ξ₁ hξ₁).1.trans hKt) (hinv ξ₁ hξ₁)
  have hfinal : 32 * U ^ 6 * t ≤ 32 * K ^ 6 * W.T i ^ ε := by
    have : t ^ 7 ≤ W.T i ^ ε := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hParameterPos.le]
      exact Real.rpow_le_rpow_of_exponent_le hTge (by rw [hε']; push_cast; linarith)
    calc 32 * U ^ 6 * t = 32 * K ^ 6 * t ^ 7 := by rw [hU]; ring
      _ ≤ _ := by gcongr
  have hsmall : 3 * U ^ 3 ≤ 32 * U ^ 6 * t := by
    have : U ^ 3 ≤ U ^ 6 := pow_le_pow_right₀ hU1 (by norm_num)
    have : U ^ 6 ≤ U ^ 6 * t := le_mul_of_one_le_right (by positivity) ht1
    have : 0 ≤ U ^ 6 := by positivity
    linarith
  refine ⟨fun ξ₁ hξ₁ => ⟨(hinv ξ₁ hξ₁).trans (le_trans ?_ hfinal), ((hpt ξ₁ hξ₁).1.trans hsmall).trans hfinal⟩, ?_⟩
  · have : U ≤ U ^ 3 := le_self_pow₀ hU1 (by norm_num)
    linarith
  obtain ⟨g, hgl, hgs, hge⟩ := exists_mollifier_defect_series hmono hmexp hx.pl a hY1
  have hJetsAtNodeToIntervalValues : A6.Long W c i e₁ g := by
    intro μ hμ
    refine ⟨(hgl μ hμ).1, (hgl μ hμ).2.trans ?_⟩
    have h4 : (9 : ℝ) ≤ W.T i ^ (4 : ℝ) := by
      have := hx.T1 i
      calc (9 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) this (by norm_num)
    calc 9 * Y ^ 2 ≤ W.T i ^ (4 : ℝ) * W.T i ^ (e₁ * 2) := by
          rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hParameterPos.le]
          push_cast
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ W.T i ^ (W.N : ℝ) := by
          rw [← Real.rpow_add hParameterPos]
          exact Real.rpow_le_rpow_of_exponent_le hTge (by linarith)
      _ = W.X i := Real.rpow_natCast _ _
      _ ≤ W.X i ^ c.A := le_self_pow₀ (one_le_pow₀ hTge) (by have := hx.A1.1; omega)
  have hgsq : gsq g ≤ t := by
    refine hgs.trans ?_
    rw [ht, hTexp]
    refine Real.exp_le_exp.2 ?_
    have hlist : (h ξ).length ≤ 2 ∧ ∀ x ∈ h ξ, W.Pool c i x.1 ∧ -(2 * W.ι i) ≤ x.2.re := by
      rcases hh with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · obtain ⟨l, m⟩ := mems_length_le_two_and_re_bounds_of_onC hx hL1 hξ
        exact ⟨l, fun x hx' => ⟨(m x hx').1, by linarith [(m x hx').2.1]⟩⟩
      · obtain ⟨l, m⟩ := hmL_length_and_re_bounds hx hL1 hξ
        exact ⟨l, fun x hx' => ⟨(m x hx').1, (m x hx').2.1⟩⟩
    have hb : (9 * Y ^ 2) ^ (3 * W.ι i) ≤ Q := by
      rw [Real.rpow_def_of_pos (by positivity), hQ]
      refine Real.exp_le_exp.2 ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hY, Real.log_rpow hParameterPos]
      have e : W.ι i * Real.log (W.T i) = 1 := by
        rw [TowerWithFamilies.ι]; exact one_div_mul_cancel (show W.𝓛 i ≠ 0 by linarith)
      have l9 : Real.log 9 ≤ 8 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num); linarith
      have ι2 : W.ι i ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL2
      have l0 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
      have := mul_le_mul l9 ι2 hι.le (by norm_num)
      push_cast
      linear_combination 3 * this + 6 * e₁ * e
    refine le_trans (mul_le_mul_of_nonneg_left (sum_norm_sq_shift_hv_le (W := W) (i := i) hn (h ξ) α (δ * W.𝓛 i) (3 * W.ι i)
      (9 * Y ^ 2) (by positivity) _ (fun p hp => by rw [Set.Finite.mem_toFinset] at hp; exact hp) hlist.1
      (fun x hx' => by linarith [(hlist.2 x hx').2]) (fun x hx' => hdat _ (hlist.2 x hx').1 _ le_rfl)
      (by positivity)) (by norm_num)) ?_
    calc 4 * (4 * ((9 * Y ^ 2) ^ (3 * W.ι i)) ^ 2 * (δ * W.𝓛 i)) ≤ 4 * (4 * Q ^ 2 * (δ * W.𝓛 i)) := by gcongr
      _ = W.𝓛 i * ε' := by rw [hδ]; field_simp; ring
  have hev := hlong i hT3 M hM g hJetsAtNodeToIntervalValues 1 (Or.inl rfl) h₁ hh1
  simp only [one_smul] at hev
  refine (im_le M _ (fun ξ₁ => ‖A6.ev g (hv W (h₁ ξ₁))‖ ^ 2)
    (fun ξ₁ => min 1 ‖ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α - numReg a (hv W (h₁ ξ₁)) Y‖) (16 * U ^ 5) (by positivity)
    (fun κ hκ => ?_) (fun _ => by positivity) (fun _ => by positivity) (fun κ => ev_meas hn M g κ h₁ hh1)
    (fun ξ₁ hξ₁ => ?_)).trans ?_
  · have := (hrho i hTr M hM).1 κ hκ
    have := Real.rpow_pos_of_pos hParameterPos (-C1)
    nlinarith
  · rw [hge]; exact (hpt ξ₁ hξ₁).2
  refine (mul_le_mul_right (add_le_add hev hmin) _).trans ?_
  have hgs0 : 0 ≤ gsq g := Finset.sum_nonneg fun _ _ => by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set P := (1 + ‖α‖) ^ max C2 0 with hP
  have h1α : (1 : ℝ) ≤ 1 + ‖α‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hP1 : 1 ≤ P := Real.one_le_rpow h1α (le_max_right _ _)
  have hP2 : (1 + ‖α‖) ^ C2 ≤ P := Real.rpow_le_rpow_of_exponent_le h1α (le_max_left _ _)
  have s1 : K3 * t * gsq g ≤ U * t * P :=
    calc K3 * t * gsq g ≤ U * t := mul_le_mul (mul_le_mul_of_nonneg_right hKd (by positivity)) hgsq hgs0 (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP1
  have s2 : K2 * t * (1 + ‖α‖) ^ C2 ≤ U * t * P :=
    mul_le_mul (hKt.trans (le_mul_of_one_le_right (by positivity) ht1)) hP2 (by positivity) (by positivity)
  calc 16 * U ^ 5 * (K3 * t * gsq g + K2 * t * (1 + ‖α‖) ^ C2) ≤ 16 * U ^ 5 * (U * t * P + U * t * P) := by gcongr
    _ = 32 * U ^ 6 * t * P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfinal (by positivity)

end ArtinGalois.MeanValueTheory
