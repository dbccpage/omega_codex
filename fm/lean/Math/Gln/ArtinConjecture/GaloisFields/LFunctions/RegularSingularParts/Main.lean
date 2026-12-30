import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.LFunctions.RegularSingularParts.Symmetry
import Gln.ArtinConjecture.GaloisFields.LFunctions.RegularSingularParts.FourProducts
import Gln.ArtinConjecture.GaloisFields.LFunctions.RegularSingularParts.SourceSplitting
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.RegularSingularParts
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

lemma diff_min {x y : ℂ} {U : ℝ} (hU : 1 ≤ U) (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U) :
    ‖x - y‖ ≤ 2 * U * min 1 ‖x - y‖ := by
  have h := norm_sub_le x y
  rcases le_total 1 ‖x - y‖ with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

lemma norm_prod_four_sub_prod_four_le (x y z w x' y' z' w' : ℂ) {U : ℝ} (hU : 1 ≤ U) (hx : ‖x‖ ≤ U) (hy : ‖y‖ ≤ U) (hz : ‖z‖ ≤ U)
    (hw : ‖w‖ ≤ U) (hx' : ‖x'‖ ≤ U) (hy' : ‖y'‖ ≤ U) (hz' : ‖z'‖ ≤ U) (hw' : ‖w'‖ ≤ U) :
    ‖x * y * z * w‖ ≤ U ^ 4 ∧ ‖x' * y' * z' * w'‖ ≤ U ^ 4 ∧
      ‖x * y * z * w - x' * y' * z' * w'‖ ≤
        2 * U ^ 4 * (min 1 ‖x - x'‖ + min 1 ‖y - y'‖ + ‖z - z'‖ + ‖w - w'‖) := by
  have m : ∀ a b c d : ℂ, ‖a‖ ≤ U → ‖b‖ ≤ U → ‖c‖ ≤ U → ‖a * b * c * d‖ ≤ U ^ 3 * ‖d‖ := fun a b c d ha hb hc => by
    rw [norm_mul, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (by linarith)) hc (norm_nonneg _) (by positivity)
  refine ⟨(m x y z w hx hy hz).trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hw (by positivity)) (by ring)),
    (m x' y' z' w' hx' hy' hz').trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hw' (by positivity)) (by ring)), ?_⟩
  have e : x * y * z * w - x' * y' * z' * w' =
      y * z * w * (x - x') + x' * z * w * (y - y') + x' * y' * w * (z - z') + x' * y' * z' * (w - w') := by ring
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl)).trans ?_
  have a1 := (m y z w (x - x') hy hz hw).trans (mul_le_mul_of_nonneg_left (diff_min hU hx hx') (by positivity))
  have a2 := (m x' z w (y - y') hx' hz hw).trans (mul_le_mul_of_nonneg_left (diff_min hU hy hy') (by positivity))
  have a3 := m x' y' w (z - z') hx' hy' hw
  have a4 := m x' y' z' (w - w') hx' hy' hz'
  have p : U ^ 3 ≤ 2 * U ^ 4 := by
    have : U ^ 3 ≤ U ^ 4 := pow_le_pow_right₀ hU (by norm_num)
    have : 0 ≤ U ^ 4 := by positivity
    linarith
  have b3 := a3.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  have b4 := a4.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _))
  linarith

end ArtinGaloisProofs.RegularSingularParts

namespace ArtinGalois.MeanValueTheory
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGaloisProofs.RegularSingularParts
set_option maxHeartbeats 800000

theorem factorApproximationReduction_holds : ArtinGalois.MeanValueTheory.FactorApproximationReduction := by
  intro hT h61 hn63 hd63 hs63 c
  obtain ⟨⟨hmono, hmexp, -, htriv, -, -, -⟩, -, -, -, hsymm, he61, -⟩ := hT
  obtain ⟨Ca, h61⟩ := h61 c
  obtain ⟨Cn, en, hn63⟩ := hn63 c
  obtain ⟨Cd, ed, hd63⟩ := hd63 c
  obtain ⟨Cs, es, hs63⟩ := hs63 c
  refine ⟨max (max Cn Cd) 40, max (max en ed) (max es 0), fun e₁ he₁ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at he₁
  obtain ⟨⟨hen, hed⟩, hes, he0⟩ := he₁
  obtain ⟨Nn, hn63⟩ := hn63 e₁ hen
  obtain ⟨Nd, hd63⟩ := hd63 e₁ hed
  obtain ⟨Ns, hs63⟩ := hs63 e₁ hes
  refine ⟨max Nn (max Nd Ns), fun B W hN hx nB => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNn, hNd, hNs⟩ := hN
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => ((hmono B.toPlaces hx.pl).1 p).2.2.2
  have hb : ∀ p : B.P, nm (bar p) = nm p := fun p => ((hmono B.toPlaces hx.pl).1 p).2.1
  have hn0 : ∀ p : B.P, nm p ≠ 0 := fun p => by have := hn p; omega
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hnϑ : ∀ p : B.P, (nm p : ℝ) ^ (-c.ϑ) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_trans (by norm_num) (hn p)) (by linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨Ka, hKa⟩ := (he61 B c W hx nB).1
    obtain ⟨Kb, hKb, -⟩ := hx.a4.b41
    set D0 := max Kb 1 with hD0
    set A0 := max Ka 0 with hA0
    have hD1 : 1 ≤ D0 := le_max_right _ _
    have hA1 : 0 ≤ A0 := le_max_right _ _
    obtain ⟨Kc, hKc1, hKc⟩ := sum_norm_mono_div_fact_le_pow_five hmono htriv hx.pl (4 * D0 ^ 2 + 2 * A0 * D0)
    refine ⟨9 * Kc ^ 8, 0, by positivity, fun i _ α ξ hα hξ => ?_⟩
    have hT2 := hx.T1 i
    set Y := W.T i ^ e₁ with hY
    have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) he0
    set Q := Kc * Y ^ 5 with hQ
    have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hKc1 (one_le_pow₀ hY1)
    have hfin : 9 * Q ^ 8 ≤ 9 * Kc ^ 8 * Y ^ max (max Cn Cd) 40 := by
      have : Y ^ (40 : ℕ) ≤ Y ^ max (max Cn Cd) 40 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by push_cast; exact le_max_right _ _)
      rw [hQ, mul_pow, ← pow_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hhv : ∀ η, Bdd W c i η → ∀ h, IsHalf h → ∀ p, ‖hv W (h η) p‖ ≤ 2 * D0 * (nm p : ℝ) := by
      intro η hη h hh p
      have hlen : (h η).length ≤ 2 := by
        obtain ⟨κ, s⟩ := η
        rcases κ with π | ⟨π, π', z⟩ <;> rcases hh with rfl | rfl <;> simp [hmL, kindPointMembers]
      refine (norm_listDatum_le_length_mul W hn (D := D0) (h η) (fun e he => ?_) p).trans ?_
      · have hdat : ∀ π, B.rank π ≤ c.R → ∀ q, ‖W.dat π q‖ ≤ D0 := fun π hπ q => by
          unfold TowerWithFamilies.dat Places.off
          split_ifs
          · simp; linarith
          · refine (hKb π hπ q).trans ?_
            exact (mul_le_mul_of_nonneg_right (le_max_left Kb 1) (by positivity)).trans
              (mul_le_of_le_one_right (by linarith) (hnϑ q))
        rcases hh with rfl | rfl
        · exact ⟨(hη e he).2, hdat _ (hη e he).1.1⟩
        · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
          exact ⟨by simpa using (hη e' he').2, hdat _ (by rw [(hx.a4.star e'.1).2.1]; exact (hη e' he').1.1)⟩
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
    have hcut : ∀ l : B.P → ℂ, (∀ p, ‖l p‖ ≤ (4 * D0 ^ 2 + 2 * A0 * D0) * (nm p : ℝ) ^ (3 : ℝ)) →
        ‖lengthTruncatedExponential l Y‖ ≤ Q ∧ ‖lengthTruncatedExponential (-l) Y‖ ≤ Q := fun l hl =>
      ⟨norm_cutExp_le_of_sum_le hmono hx.pl l hY1 fun S hS => hKc l Y S hY1 hl hS,
        norm_cutExp_le_of_sum_le hmono hx.pl (-l) hY1 fun S hS => hKc (-l) Y S hY1 (fun p => by simpa using hl p) hS⟩
    have hα1 : -1 ≤ α.re := (abs_le.1 hα).1
    refine ⟨fun ξ₁ hξ₁ => ?_, fun a ha => ?_⟩
    · have key : ∀ h h₁, IsHalf h → IsHalf h₁ →
          ‖numReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) Y‖ ≤ Q ∧
          ‖denReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) Y‖ ≤ 3 * Q ^ 3 := by
        intro h h₁ hh hh₁
        obtain ⟨c1, c2⟩ := hcut _ fun p => (norm_pointwise_shift_le_rpow_three hn hb _ _ α hα1 (hhv ξ hξ h hh) (hhv ξ₁ hξ₁ h₁ hh₁) p).trans
          (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        exact ⟨c1, norm_denReg_le _ _ hQ1 c2 c1⟩
      refine le_trans ?_ hfin
      unfold regularPairFactor
      rw [norm_mul, norm_mul, norm_mul, show 9 * Q ^ 8 = Q * Q * (3 * Q ^ 3) * (3 * Q ^ 3) by ring]
      gcongr
      · exact (key hmL hmL (Or.inr rfl) (Or.inr rfl)).1
      · exact (key kindPointMembers kindPointMembers (Or.inl rfl) (Or.inl rfl)).1
      · exact (key kindPointMembers hmL (Or.inl rfl) (Or.inr rfl)).2
      · exact (key hmL kindPointMembers (Or.inr rfl) (Or.inl rfl)).2
    · let E : ArtinGaloisProofs.SourceFactorBound.Env B := ⟨hmono, hx.pl, Y, hY1⟩
      have hout : ∀ p, p ∉ E.P → a p = 0 := fun p hp => ha.2 p (lt_of_not_ge fun hle => hp (E.mem_iff_norm_le_cutoff.2 hle))
      have hab : ∀ p, ‖a p‖ ≤ A0 * (nm p : ℝ) := fun p => by
        refine (hKa i a ha.1 p).trans ((mul_le_mul_of_nonneg_right (le_max_left Ka 0) (by positivity)).trans ?_)
        exact mul_le_mul_of_nonneg_left ((hnϑ p).trans (by exact_mod_cast le_trans (by norm_num) (hn p))) hA1
      have key : ∀ h, IsHalf h → ∀ s : ℂ, ‖s‖ = 1 → ‖sReg (s • pw (sh a α) (hv W (h ξ))) Y‖ ≤ 2 * Q ^ 3 := by
        intro h hh s hs
        refine norm_sReg_le_two_mul_cube E (fun p hp => by simp [pw, sh, hout p hp]) hQ1 fun S hS => ?_
        refine hKc _ Y S hY1 (fun p => ?_) fun μ hμ => (hS μ hμ).trans (by linarith)
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, hs, one_mul]
        exact (norm_pointwise_shift_le_rpow_three hn hb _ _ α hα1 hab (hhv ξ hξ h hh) p).trans
          (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
      rw [srcReg_eq, norm_mul]
      refine (mul_le_mul (key hmL (Or.inr rfl) 1 norm_one) (key kindPointMembers (Or.inl rfl) (-1) (by simp)) (norm_nonneg _)
        (by positivity)).trans (le_trans ?_ hfin)
      have : Q ^ 6 ≤ Q ^ 8 := pow_le_pow_right₀ hQ1 (by norm_num)
      nlinarith
  intro ε hε
  set ε' : ℝ := ε / 6 with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨⟨Kr, Tr, hKr, hrho⟩, hls⟩ := h61 B W hx
  obtain ⟨K1, T1, hK1, hls⟩ := hls ε' hε0
  obtain ⟨K2, T2, hK2, hnum⟩ := hn63 B W hNn hx nB ε' hε0
  obtain ⟨K3, T3, hK3, hden⟩ := hd63 B W hNd hx nB ε' hε0
  obtain ⟨K4, T4, hK4, hsrc⟩ := hs63 B W hNs hx nB ε' hε0
  set δ : ℝ := ε' / 4 with hδ
  obtain ⟨T5, hb43⟩ := hx.a4.b43 c.C₁ δ (by positivity)
  set K := max 1 (max (max K1 K2) (max K3 K4)) with hK
  have hKs : 1 ≤ K ∧ K1 ≤ K ∧ K2 ≤ K ∧ K3 ≤ K ∧ K4 ≤ K :=
    ⟨le_max_left _ _, le_max_of_le_right (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  obtain ⟨hKa, hKb, hKc, hKd, hKe⟩ := hKs
  refine ⟨16 * K ^ 6, max (max Tr (max T1 T2)) (max (max T3 T4) (max T5 (max (Real.exp 2) (Real.exp (8 / c.ϑ))))),
    by positivity, fun i hi M hM α hα => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hTr, hT1, hT2⟩, ⟨hT3, hT4⟩, hT5, hTe, hTϑ⟩ := hi
  have hParameterPos : 0 < W.T i := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL2 : 2 ≤ W.𝓛 i := (Real.le_log_iff_exp_le hParameterPos).2 hTe
  have hLϑ : 8 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le hParameterPos).2 hTϑ
  have hι : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hιϑ : 8 * W.ι i ≤ c.ϑ := by
    unfold TowerWithFamilies.ι
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hϑ).1 hLϑ
    linarith
  have hTge : 1 ≤ W.T i := le_trans (Real.one_le_exp (by norm_num)) hTe
  set t := W.T i ^ ε' with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hTge hε0.le
  set U := K * t with hU
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le hKa ht1
  set Y := W.T i ^ e₁ with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hTge he0
  have mulU : ∀ x, x ≤ K → x * t ≤ U := fun x hx => mul_le_mul_of_nonneg_right hx (by positivity)
  have hfin : 16 * U ^ 6 ≤ 16 * K ^ 6 * W.T i ^ ε := by
    have : t ^ 6 = W.T i ^ ε := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hParameterPos.le]; congr 1; rw [hε']; push_cast; ring
    rw [hU, mul_pow, this]; linarith
  have hU4 : U ^ 4 ≤ 16 * K ^ 6 * W.T i ^ ε := by
    have : U ^ 4 ≤ U ^ 6 := pow_le_pow_right₀ hU1 (by norm_num)
    have : 0 ≤ U ^ 6 := by positivity
    linarith
  have hU2 : U ^ 2 ≤ 16 * K ^ 6 * W.T i ^ ε := (pow_le_pow_right₀ hU1 (by norm_num)).trans hU4
  have hα0 : 0 ≤ α.re := by rcases hα with e | ⟨e, -⟩ <;> [simp [e]; linarith]
  have hr : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hκ => by
    have := (hrho i hTr M hM).1 κ hκ
    have := Real.rpow_pos_of_pos hParameterPos (-Ca)
    by_contra hc
    nlinarith
  have hhalf : ∀ κ, IsAdmissibleKind W c i M κ → ∀ τ, ∀ h, IsHalf h → (h (pt W i M κ τ)).length ≤ 2 ∧
      ∀ a ∈ h (pt W i M κ τ), W.Pool c i a.1 ∧ -(9 / 8 * W.ι i) ≤ a.2.re := by
    intro κ hκ τ h hh
    obtain ⟨hl, hm⟩ := mems_pt_length_and_re_bounds hx hL2 hκ τ
    rcases hh with rfl | rfl
    · exact ⟨hl, fun a ha => ⟨(hm a ha).1, by linarith [(hm a ha).2.1]⟩⟩
    · refine ⟨by simpa [hmL] using hl, fun a ha => ?_⟩
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
      exact ⟨ArtinGaloisProofs.DenominatorFactorBound.pool_star hx (hm b hb').1, by simp; linarith [(hm b hb').2.2]⟩
  have hx10 : ∀ x : ℝ, W.ι i / 8 ≤ x → W.𝓛 i ^ (-10 : ℝ) ≤ x := fun x hxx => by
    refine le_trans (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (-10 : ℝ) ≤ -4)) ?_) hxx
    rw [TowerWithFamilies.ι, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
      div_div, one_div]
    refine inv_anti₀ (by linarith) ?_
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3]
  have hDH : ∀ h, IsHalf h → ∀ ξ ξ₁, OnC W c i M ξ → OnC W c i M ξ₁ → ‖ContinuedListDirichletProduct W (h ξ) (h ξ₁) α‖ ≤ U := by
    intro h hh ξ ξ₁ hξ hξ₁
    rcases hα with rfl | ⟨hα3, -⟩
    · refine le_trans ?_ (mulU K1 hKb)
      rcases hh with rfl | rfl
      · exact ((hls i hT1 M hM ξ hξ).2 ξ₁ hξ₁).2.1
      · exact ((hls i hT1 M hM ξ hξ).2 ξ₁ hξ₁).1
    · obtain ⟨κ, τ, hκ, rfl⟩ := exists_eq_point_of_onContour hξ
      obtain ⟨κ₁, τ₁, hκ₁, rfl⟩ := exists_eq_point_of_onContour hξ₁
      obtain ⟨l1, m1⟩ := hhalf κ hκ τ h hh
      obtain ⟨l2, m2⟩ := hhalf κ₁ hκ₁ τ₁ h hh
      set b := Real.exp (δ * W.𝓛 i) with hbd
      have hb1 : 1 ≤ b := Real.one_le_exp (by positivity)
      have hfac : ∀ x ∈ h (pt W i M κ τ), ∀ y ∈ h (pt W i M κ₁ τ₁),
          ‖W.DL x.1 (B.star y.1) (α + x.2 + y.2)‖ ≤ b := by
        intro x hx' y hy
        obtain ⟨px, hre⟩ := m1 x hx'
        obtain ⟨py, hre'⟩ := m2 y hy
        have py' := ArtinGaloisProofs.DenominatorFactorBound.pool_star hx py
        have hz : 3 / 4 * W.ι i ≤ (α + x.2 + y.2).re := by simp only [Complex.add_re]; linarith
        exact norm_DL_le_exp hmono hx _ _ px.1 py'.1 _ (by linarith) _
          ((hb43 (W.T i) hT5 _ (hx10 _ (by linarith))).2 _ px.1 px.2)
          ((hb43 (W.T i) hT5 _ (hx10 _ (by linarith))).2 _ py'.1 py'.2)
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hKa)
      refine (prod_le _ (one_le_pow₀ hb1) _ l1 fun x hx' => prod_le _ hb1 _ l2 fun y hy => hfac x hx' y hy).trans ?_
      rw [← pow_mul, hbd, ← Real.exp_nat_mul, ht, Real.rpow_def_of_pos hParameterPos]
      refine le_of_eq (congrArg _ ?_)
      rw [hδ]; push_cast; unfold TowerWithFamilies.𝓛; ring
  have hnum' := hnum i hT2 M hM α hα
  have hden' := hden i hT3 M hM α hα
  have hpt : ∀ ξ, OnC W c i M ξ → ∀ ξ₁, OnC W c i M ξ₁ →
      ‖pfG W α ξ ξ₁‖ ≤ U ^ 4 ∧ ‖regularPairFactor W Y α ξ ξ₁‖ ≤ U ^ 4 ∧ ‖pfG W α ξ ξ₁ - regularPairFactor W Y α ξ ξ₁‖ ≤
        2 * U ^ 4 * (min 1 ‖ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) α - numReg (sh (hv W (hmL ξ)) α) (hv W (hmL ξ₁)) Y‖ +
          min 1 ‖ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) α - numReg (sh (hv W (kindPointMembers ξ)) α) (hv W (kindPointMembers ξ₁)) Y‖ +
          ‖(ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) α)⁻¹ - denReg (sh (hv W (kindPointMembers ξ)) α) (hv W (hmL ξ₁)) Y‖ +
          ‖(ContinuedListDirichletProduct W (hmL ξ) (kindPointMembers ξ₁) α)⁻¹ - denReg (sh (hv W (hmL ξ)) α) (hv W (kindPointMembers ξ₁)) Y‖) := by
    intro ξ hξ ξ₁ hξ₁
    rw [generalPairFactor_eq_four_products hsymm hx hL2 (by linarith) hξ hξ₁ hα0]
    exact norm_prod_four_sub_prod_four_le _ _ _ _ _ _ _ _ hU1 (hDH hmL (Or.inr rfl) ξ ξ₁ hξ hξ₁) (hDH kindPointMembers (Or.inl rfl) ξ ξ₁ hξ hξ₁)
      (((hden' kindPointMembers hmL (Or.inl ⟨rfl, rfl⟩) ξ hξ).1 ξ₁ hξ₁).1.trans (mulU K3 hKd))
      (((hden' hmL kindPointMembers (Or.inr ⟨rfl, rfl⟩) ξ hξ).1 ξ₁ hξ₁).1.trans (mulU K3 hKd))
      (((hnum' hmL hmL (Or.inr rfl) (Or.inr rfl) ξ hξ).1 ξ₁ hξ₁).1.trans (mulU K2 hKc))
      (((hnum' kindPointMembers kindPointMembers (Or.inl rfl) (Or.inl rfl) ξ hξ).1 ξ₁ hξ₁).1.trans (mulU K2 hKc))
      (((hden' kindPointMembers hmL (Or.inl ⟨rfl, rfl⟩) ξ hξ).1 ξ₁ hξ₁).2.trans (mulU K3 hKd))
      (((hden' hmL kindPointMembers (Or.inr ⟨rfl, rfl⟩) ξ hξ).1 ξ₁ hξ₁).2.trans (mulU K3 hKd))
  set P := (1 + ‖α‖) ^ max (max Cn Cd) 40 with hP
  have h1α : (1 : ℝ) ≤ 1 + ‖α‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hP1 : 1 ≤ P := Real.one_le_rpow h1α (le_trans (by norm_num) (le_max_right _ _))
  have hPn : (1 + ‖α‖) ^ Cn ≤ P := Real.rpow_le_rpow_of_exponent_le h1α (le_max_of_le_left (le_max_left _ _))
  have hPd : (1 + ‖α‖) ^ Cd ≤ P := Real.rpow_le_rpow_of_exponent_le h1α (le_max_of_le_left (le_max_right _ _))
  have hfirst : ∀ ξ, OnC W c i M ξ → A6.im W c i M (fun ξ₁ => ‖pfG W α ξ ξ₁ - regularPairFactor W Y α ξ ξ₁‖) ≤
      ENNReal.ofReal (16 * K ^ 6 * W.T i ^ ε * P) := by
    intro ξ hξ
    obtain ⟨κ₀, τ₀, hκ₀, rfl⟩ := exists_eq_point_of_onContour hξ
    have hmeas : ∀ h h₁, IsHalf h → IsHalf h₁ → ∀ κ, IsAdmissibleKind W c i M κ →
        Measurable fun τ => ContinuedListDirichletProduct W (h (pt W i M κ₀ τ₀)) (h₁ (pt W i M κ τ)) α := by
      intro h h₁ hh hh₁ κ hκ
      refine measurable_listPairProduct hx M κ hh₁ _ α fun a ha b hb => ?_
      obtain ⟨pa, la⟩ := (hhalf κ₀ hκ₀ τ₀ h hh).2 a ha
      obtain ⟨pb, lb⟩ := (hhalf κ hκ 0 h₁ hh₁).2 b hb
      exact ⟨pa.1, pb.1, by simp only [Complex.add_re]; linarith⟩
    have hcont : ∀ (a : B.P → ℂ) h₁, IsHalf h₁ → ∀ κ,
        Continuous (fun τ => lengthTruncatedExponential (pw a (hv W (h₁ (pt W i M κ τ)))) Y) ∧
        Continuous (fun τ => lengthTruncatedExponential (-pw a (hv W (h₁ (pt W i M κ τ)))) Y) := fun a h₁ hh₁ κ =>
      ⟨continuous_cutExp_real hmono hx.pl (by linarith) _ fun p => continuous_pointwise_halfDatum hn0 a M κ hh₁ p,
        continuous_cutExp_real hmono hx.pl (by linarith) _ fun p => (continuous_pointwise_halfDatum hn0 a M κ hh₁ p).neg⟩
    refine (im_four M _ _ _ _ _ (2 * U ^ 4) (by positivity) hr (fun _ => by positivity) (fun _ => by positivity)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun κ hκ => ?_) (fun κ hκ => ?_) (fun κ hκ => ?_)
      (fun ξ₁ hξ₁ => (hpt _ hξ ξ₁ hξ₁).2.2)).trans ?_
    · exact measurable_const.min ((hmeas hmL hmL (Or.inr rfl) (Or.inr rfl) κ hκ).sub
        (hcont _ hmL (Or.inr rfl) κ).1.measurable).norm
    · exact measurable_const.min ((hmeas kindPointMembers kindPointMembers (Or.inl rfl) (Or.inl rfl) κ hκ).sub
        (hcont _ kindPointMembers (Or.inl rfl) κ).1.measurable).norm
    · have hc := hcont (sh (hv W (kindPointMembers (pt W i M κ₀ τ₀))) α) hmL (Or.inr rfl) κ
      exact ((hmeas kindPointMembers hmL (Or.inl rfl) (Or.inr rfl) κ hκ).inv.sub
        (hc.2.mul (continuous_const.sub (hc.2.mul hc.1))).measurable).norm
    have bn : K2 * t * (1 + ‖α‖) ^ Cn ≤ U * P :=
      mul_le_mul (mulU K2 hKc) hPn (by positivity) (by positivity)
    have bd : K3 * t * (1 + ‖α‖) ^ Cd ≤ U * P :=
      mul_le_mul (mulU K3 hKd) hPd (by positivity) (by positivity)
    refine (mul_le_mul_right (add_le_add (add_le_add (add_le_add
      ((hnum' hmL hmL (Or.inr rfl) (Or.inr rfl) _ hξ).2.trans (ENNReal.ofReal_le_ofReal bn))
      ((hnum' kindPointMembers kindPointMembers (Or.inl rfl) (Or.inl rfl) _ hξ).2.trans (ENNReal.ofReal_le_ofReal bn)))
      ((hden' kindPointMembers hmL (Or.inl ⟨rfl, rfl⟩) _ hξ).2.trans (ENNReal.ofReal_le_ofReal bd)))
      ((hden' hmL kindPointMembers (Or.inr ⟨rfl, rfl⟩) _ hξ).2.trans (ENNReal.ofReal_le_ofReal bd))) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : U ^ 5 ≤ U ^ 6 := pow_le_pow_right₀ hU1 (by norm_num)
    calc 2 * U ^ 4 * (U * P + U * P + U * P + U * P) = 8 * U ^ 5 * P := by ring
      _ ≤ 16 * U ^ 6 * P := by gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin (by positivity)
  refine ⟨fun ξ hξ => ⟨fun ξ₁ hξ₁ => ⟨(hpt ξ hξ ξ₁ hξ₁).1.trans hU4, (hpt ξ hξ ξ₁ hξ₁).2.1.trans hU4⟩,
    hfirst ξ hξ, ?_⟩, fun a ha => ?_⟩
  · rw [im_congr' M _ (fun ξ₁ => ‖pfG W α ξ ξ₁ - regularPairFactor W Y α ξ ξ₁‖) fun ξ₁ hξ₁ => by
      rw [generalPairFactor_comm_of_onContour hsymm hx hL2 (by linarith) hξ hξ₁ hα0, regularPairFactor_swap W hmono hx.pl]]
    exact hfirst ξ hξ
  let E : ArtinGaloisProofs.SourceFactorBound.Env B := ⟨hmono, hx.pl, Y, hY1⟩
  have hout : ∀ p, p ∉ E.P → a p = 0 := fun p hp => ha.2 p (lt_of_not_ge fun hle => hp (E.mem_iff_norm_le_cutoff.2 hle))
  have hs' := hsrc i hT4 M hM α hα
  obtain ⟨hp1, him1⟩ := hs' hmL (Or.inr rfl) 1 (Or.inl rfl) a ha
  obtain ⟨hp2, him2⟩ := hs' kindPointMembers (Or.inl rfl) (-1) (Or.inr rfl) a ha
  have hK4t := mulU K4 hKe
  refine ⟨fun ξ hξ => ⟨?_, ?_⟩, ?_⟩
  · rw [src_eq E a α hout, norm_mul]
    refine le_trans ?_ hU2
    rw [pow_two]
    exact mul_le_mul ((hp1 ξ hξ).1.trans hK4t) ((hp2 ξ hξ).1.trans hK4t) (norm_nonneg _) (by positivity)
  · rw [srcReg_eq, norm_mul]
    refine le_trans ?_ hU2
    rw [pow_two]
    exact mul_le_mul ((hp1 ξ hξ).2.trans hK4t) ((hp2 ξ hξ).2.trans hK4t) (norm_nonneg _) (by positivity)
  · refine (ArtinGaloisProofs.DenominatorFactorBound.im_le M _
      (fun ξ => ‖D ((1 : ℂ) • sh a α) (hv W (hmL ξ)) - sReg ((1 : ℂ) • pw (sh a α) (hv W (hmL ξ))) Y‖)
      (fun ξ => ‖D ((-1 : ℂ) • sh a α) (hv W (kindPointMembers ξ)) - sReg ((-1 : ℂ) • pw (sh a α) (hv W (kindPointMembers ξ))) Y‖)
      U (by positivity) hr (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun κ => ?_) (fun ξ hξ => ?_)).trans ?_
    · have c1 : Continuous fun τ => ∑ p ∈ E.P, ((1 : ℂ) • sh a α) p * hv W (hmL (pt W i M κ τ)) (bar p) :=
        continuous_finsetSum _ fun p _ => continuous_pointwise_halfDatum hn0 _ M κ (Or.inr rfl) p
      have e : ∀ τ, D ((1 : ℂ) • sh a α) (hv W (hmL (pt W i M κ τ))) =
          exp (∑ p ∈ E.P, ((1 : ℂ) • sh a α) p * hv W (hmL (pt W i M κ τ)) (bar p)) := fun τ => by
        rw [D, pr, tsum_eq_sum fun p hp => by simp [sh, hout p hp]]
      simp only [e]
      refine ((Complex.continuous_exp.comp c1).sub (cont_sReg E _ (fun τ p hp => by simp [pw, sh, hout p hp])
        fun p => ?_)).norm.measurable
      exact continuous_const.mul (continuous_pointwise_halfDatum hn0 _ M κ (Or.inr rfl) p)
    · rw [src_eq E a α hout, srcReg_eq]
      obtain ⟨b1, b1'⟩ := hp1 ξ hξ
      obtain ⟨b2, b2'⟩ := hp2 ξ hξ
      generalize D ((1 : ℂ) • sh a α) (hv W (hmL ξ)) = x at *
      generalize D ((-1 : ℂ) • sh a α) (hv W (kindPointMembers ξ)) = y at *
      generalize sReg ((1 : ℂ) • pw (sh a α) (hv W (hmL ξ))) Y = x' at *
      generalize sReg ((-1 : ℂ) • pw (sh a α) (hv W (kindPointMembers ξ))) Y = y' at *
      rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by ring, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (b2.trans hK4t) (norm_nonneg _)
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (b1'.trans hK4t) (norm_nonneg _)
    refine (mul_le_mul_right (add_le_add (him1.trans (ENNReal.ofReal_le_ofReal hK4t))
      (him2.trans (ENNReal.ofReal_le_ofReal hK4t))) _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc U * (U + U) = 2 * U ^ 2 := by ring
      _ ≤ 16 * U ^ 6 := by
          have : U ^ 2 ≤ U ^ 6 := pow_le_pow_right₀ hU1 (by norm_num)
          have : 0 ≤ U ^ 6 := by positivity
          linarith
      _ ≤ _ := hfin.trans (le_mul_of_one_le_right (by positivity) hP1)

end ArtinGalois.MeanValueTheory
