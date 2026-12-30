import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.DegreeBounds

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
namespace UniformDegreeBounds
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} (L : Place v) {n m : ℕ}

def mass (w : GLv v n → ℂ) (σ : ℝ) : ℝ := ‖zeta L.μ L.ϖ n (Datum.left ⟨w, star w, fun r => if ‖r‖ ≤ 1 then 1 else 0⟩ le_rfl) σ‖
theorem size_eq (w : GLv v n → ℂ) : size L w = mass L w 1 := (form_self w).2

theorem mass_le (hn : 0 < n) (e : Level v) : ∃ S : Finset (GLv v n), ∀ σ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ A : Space L n, A.Regular → ∀ w ∈ A.W, IsCongruenceRightInvariant v e.1 w →
    mass L w σ ≤ C * (∑ g ∈ S, ‖w g‖) ^ 2 := by
  have T := test_ball (v := v) (m := n) one_pos
  obtain ⟨C, ν, ν', h0, H⟩ := shells L le_rfl hn e.2.1 T.1 T.2
  set S := (Finset.Icc (-(C : ℤ)) C).biUnion fun k => (ν k).support.image Prod.fst ∪ (ν k).support.image Prod.snd
  set M := ∑ k ∈ Finset.Icc (-(C : ℤ)) C, ∑ g ∈ (ν k).support, ‖ν k g‖
  refine ⟨S, fun σ hσ => ?_⟩
  have x1 : ‖qs v σ‖ < 1 := by rw [Equation.norm_residueCardCpow]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_q (by simpa)
  have x0 := pow_pos (sub_pos.2 x1) (n * n)
  refine ⟨(2 ^ (n * n) * M * ∑ k ∈ Finset.Icc (-(C : ℤ)) C, ‖qs v σ ^ k‖) / (1 - ‖qs v σ‖) ^ (n * n), by positivity, fun A ⟨β, c, a, h⟩ w hw he => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, β = l := ⟨_, β.coe_toList.symm⟩
  have H := H w (star w) (Space.left hw) he (hasLevel_star he)
  have hd := Space.mk_mem hw hw T.1 T.2
  have D := degrees h hd (C := C) fun k hk => by simp only [H k, h0 k hk, Finsupp.sum_zero_index, and_self]
  have b := norm_mulEul (D := C) (M := M * (∑ g ∈ S, ‖w g‖) ^ 2) h.2.1.norm_le fun k hk => (congrArg norm (H k).1).trans_le <| by
    by_cases h1 : k < -C
    · rw [(h0 k h1).1, Finsupp.sum_zero_index, norm_zero]; positivity
    have hk := Finset.mem_Icc.2 ⟨not_lt.1 h1, hk⟩
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun _ _ => by positivity) hk) (by positivity)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [norm_mul, norm_mul, Pi.star_apply, norm_star, sq]
    gcongr <;> refine Finset.single_le_sum (f := fun g => ‖w g‖) (fun _ _ => norm_nonneg _) (Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_union.2 ?_⟩)
    exacts [.inl (Finset.mem_image_of_mem _ hg), .inr (Finset.mem_image_of_mem _ hg)]
  rw [div_mul_eq_mul_div, le_div_iff₀' x0]
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (sub_pos.2 x1).le (by simp) h.2.1.1).trans (Zeta.le_norm_eul h.2.1.norm_le x1.le)) (norm_nonneg _)).trans ?_
  rw [← norm_mul, sum_eq (Space.converges_left le_rfl hd).2 (T := Finset.Icc (-(C : ℤ)) C) (fun k hk => (D k fun h => hk (Finset.Icc_subset_Icc_right (by omega) h)).1) hσ,
    mul_right_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, mul_assoc (2 ^ _)]
  exact mul_le_mul_of_nonneg_right ((b k (Finset.mem_Icc.1 hk).2).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h.2.1.1) (by positivity))) (norm_nonneg _)

theorem value_le (hn : 0 < n) (e : Level v) : ∃ C > (0 : ℝ), ∀ (A : Space L n), ∀ w ∈ A.W, IsCongruenceRightInvariant v e.1 w → ∀ σ > (0 : ℝ), ∀ l, ∀ κ ∈ KO v n,
    ‖w (diagPow L.ϖ l * κ)‖ ^ 2 ≤ C * q v ^ (σ * (n + 1) * ∑ i, |(l i : ℝ)| - twoRhoPairing l) * mass L w σ := by
  have T := test_ball (v := v) (m := n) one_pos
  have q0 : 0 < q v := one_pos.trans one_lt_q
  obtain ⟨t, t0, _, H⟩ := left_level L le_rfl hn e.2.1 T.1 T.2
  obtain ⟨r, r0, hr⟩ := Zeta.value_le_cell L n t0
  refine ⟨r⁻¹, inv_pos.2 r0, fun A w hw he σ hσ l κ hκ => ?_⟩
  have H := (H w _ (Space.left hw) he (hasLevel_star he)).1
  have c := (Space.converges_left le_rfl (Space.mk_mem hw hw T.1 T.2)).2
  rw [left_ball] at H c
  have h1 := hr _ (fun g => by positivity) H (fun i => ∑ j, |l j| + l i) κ hκ
  have h2 := (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg q0.le _)).trans (Zeta.term_le (fun g => by positivity) c hσ _)
  rw [ite_eq_left (norm_lastRow_diagPow_mul_le_one (shift_nonneg l) hκ), diagPow_shift, mul_assoc (blockScalarDiagonal _ _), Space.norm_centre hw, ← left_ball,
    show twoRhoPairing (fun i => ∑ j, |l j| + l i) = twoRhoPairing l from (Cell.twoRho_add₄ (fun _ => ∑ j, |l j|) l).trans (by rw [Zeta.twoRho_const_eq_zero, zero_add])] at h2
  rw [mul_assoc, le_inv_mul_iff₀ r0, ← neg_sub, Real.rpow_neg q0.le, le_inv_mul_iff₀ (Real.rpow_pos_of_pos q0 _)]
  refine le_trans ?_ h2
  rw [mul_right_comm r, mul_assoc (r * _), mul_comm, ← Real.rpow_intCast, ← Real.rpow_add q0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_lt_q.le ?_) (by positivity)
  have : ∑ i, (l i : ℝ) ≤ ∑ i, |(l i : ℝ)| := Finset.sum_le_sum fun i _ => le_abs_self _
  simp [Finset.sum_add_distrib]
  nlinarith

end UniformDegreeBounds
open UniformDegreeBounds

theorem s_uniform {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_uniform L := by
  refine ⟨fun n m le e Φ => ?_, fun n e => ?_, fun n e g => ?_⟩
  · by_cases T : 0 < m ∧ IsLocallyConstant Φ ∧ HasCompactSupport Φ; swap
    · exact ⟨0, fun A B β w a F h d hd hΦ => (T ⟨B.pos, hΦ ▸ hd.2.2⟩).elim⟩
    obtain ⟨C, ν, ν', h0, H⟩ := shells L le T.1 e.2.1 T.2.1 T.2.2
    refine ⟨C, fun A B β w a F h d hd hΦ h1 h2 hF => ?_⟩
    subst hΦ
    obtain ⟨l, rfl⟩ : ∃ l : List ℂ, β = l := ⟨_, β.coe_toList.symm⟩
    have D := degrees h hd (C := C) fun k hk => by simpa only [h0 k hk, Finsupp.sum_zero_index] using H _ _ (Space.left hd.1) h1 h2 k
    rw [(s_laurent K v).same 0 _ hF.1 _ (sum_mem (t := Finset.Icc (-(C : ℤ)) (C - a)) fun k _ => FactorsLeaf.zp (mulEul l (Zeta.coeff L n (d.left le)) k) k) fun s hs => by
      rw [hF.2.2 s hs, sum_eq hF.2.1 (fun k hk => (D k hk).1) hs, Finset.sum_apply]]
    exact sum_mem fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_Icc.1 hk, rfl⟩)
  · by_cases hn : 0 < n; swap
    · exact ⟨∅, fun _ _ => ⟨0, fun A => (hn A.pos).elim⟩⟩
    obtain ⟨S, H⟩ := mass_le L hn e
    obtain ⟨C, C0, hC⟩ := value_le L hn e
    refine ⟨S, fun σ hσ => ?_⟩
    have σ0 : 0 < 2 * σ / (n + 1) := by positivity
    have q0 : 0 < q v := one_pos.trans one_lt_q
    obtain ⟨C₁, c₁, H₁⟩ := H 1 one_pos
    obtain ⟨C₂, c₂, H₂⟩ := H _ σ0
    refine ⟨max (C₁ * S.card) √(C * C₂), fun A hA w hw he => ⟨?_, fun l κ hκ => ?_⟩⟩
    · rw [size_eq]
      refine (H₁ A hA w hw he).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq c₁
    · rw [mul_assoc]
      refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      refine ((hC A w hw he _ σ0 l κ hκ).trans (mul_le_mul_of_nonneg_left (H₂ A hA w hw he) (by positivity))).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (q v ^ _), ← Real.rpow_mul q0.le, mul_mul_mul_comm]
      congr 3; push_cast; field_simp
  · by_cases hn : 0 < n; swap
    · exact ⟨0, fun A => (hn A.pos).elim⟩
    obtain ⟨C, -, hC⟩ := value_le L hn e
    obtain ⟨l, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := iwasawa L g
    exact ⟨_, fun A w hw he => by rw [norm_uni (Space.left hw) hu, size_eq]; exact hC A w hw he 1 one_pos l κ hκ⟩

end GeneralLinearForms.LocalBijection
