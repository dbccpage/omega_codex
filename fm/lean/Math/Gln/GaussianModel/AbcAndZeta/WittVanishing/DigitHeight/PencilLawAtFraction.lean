import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DivisorPairing
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.LargeDenominatorHeight

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter FastGrowingBounds
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

open DigitHeight

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ : ℝ≥0}

section Far

variable {K Q a m : ℕ} {t : 𝓞 F}

variable (t Q a m) in
def farTerms (w : A) (p : Option (Fin (K + 1)) → A) : ℝ :=
  (A.divisorPairing (a * Q ^ m : ℕ)).pair w ((m : ℝ≥0)⁻¹ • p none) -
    ∑ v, (A.divisorPairing a).pair (p v) ((m : ℝ≥0)⁻¹ • p none) +
    ∑ v : Fin (K + 1), (A.divisorPairing (t + (v + 1 : ℕ) * Q)).pair w (p v) - Real.log Q * ‖w‖ ^ 2

variable (far : HasDominantDenominator t Q) (a_pos : 0 < a) (m_pos : 0 < m)
include far a_pos m_pos

theorem mem_limitHeightBounds_farMarkedPoint
    (apart : ∀ v : Fin (K + 1), IsCoprime (a : 𝓞 F) (t + (v + 1 : ℕ) * Q))
    {p : Option (Fin (K + 1)) → A} {R : _ → ℝ≥0} {c : _ → ℝ}
    (hp : ∀ v, IsBoundedDefinableLimit (R v) (c v) (p v)) :
    letI w := harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ p ((t : F) / Q : F)
    (w, ∑ v, c v + (farTerms Q a m t w p + 72 * (∑ v, (R v : ℝ)) ^ 2 * (K + 1) ^ 2)) ∈
      limitHeightBounds A := by
  refine ⟨_, isBoundedDefinableLimit_harderNarasimhanFibre (s := (t : F) / Q)
    (map_farMarkedPoint _ · |>.symm)
    far.notMem_range_farMarkedPoint far.isCoprime (mod_cast far.pos.ne') rfl hp
    fun D model point ranges => ?_⟩
  set w := harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ p ((t : F) / Q : F)
  let y (k) := (D k).harderNarasimhanAt ((t : F) / Q : F)
  let z (k) := (D k).weightedFlag
  let ω (k) := (m : ℝ≥0)⁻¹ • z k none
  have fibres : Represents (fun k => (dyadicScale k)⁻¹ • y k) w := model.represents_harderNarasimhanAt _
  have weights (v) : Represents (fun k => (dyadicScale k)⁻¹ • z k v) (p v) := model.represents v
  have ray : Represents (fun k => (dyadicScale k)⁻¹ • ω k) ((m : ℝ≥0)⁻¹ • p none) := by
    simpa only [ω, smul_comm (m : ℝ≥0)⁻¹] using (weights none).smul (m : ℝ≥0)⁻¹
  let b (u k p q) := (A.pairing u).pair p q / dyadicScale k ^ 2
  have pairing (u) {p q : ℕ → A.M.Filtration} {ξ ζ}
      (hp : Represents (fun k => (dyadicScale k)⁻¹ • p k) ξ)
      (hq : Represents (fun k => (dyadicScale k)⁻¹ • q k) ζ) :
      Tendsto (fun k => b u k (p k) (q k)) (hyperfilter ℕ) (𝓝 ((A.divisorPairing u).pair ξ ζ)) := by
    simpa [BusemannPairing.smul_left, NeZero.ne, inv_mul_eq_div, div_div, ← sq] using!
      tendsto_divisorPairing u hp hq
  let g (k) := b (a * Q ^ m : ℕ) k (y k) (ω k) - ∑ v, b a k (z k v) (ω k) +
    ∑ v : Fin (K + 1), b (t + (v + 1 : ℕ) * Q) k (y k) (z k v) - Real.log Q *
      ‖(dyadicScale k)⁻¹ • y k‖ ^ 2
  have limit : Tendsto g (hyperfilter ℕ) (𝓝 (farTerms Q a m t w p)) :=
    (((pairing _ fibres ray).sub (tendsto_finsetSum _ fun v _ => pairing _ (weights v) ray)).add
      (tendsto_finsetSum _ fun _ _ => pairing _ fibres (weights _))).sub
        ((fibres.tendsto_norm.pow 2).const_mul _)
  let error (k) := g k + 72 * ((D k).totalJumpBound / dyadicScale k) ^ 2 * (K + 1) ^ 2
  have error_limit : Tendsto error (hyperfilter ℕ)
      (𝓝 (farTerms Q a m t w p + 72 * (∑ v, (R v : ℝ)) ^ 2 * (K + 1) ^ 2)) :=
    limit.add (((ranges.pow 2).const_mul _).mul_const _)
  refine ⟨error, error_limit, fun k => ?_⟩
  calc A.height (y k)
    _ ≤ ∑ v, (A.height (z k v) - (A.pairing a).pair (z k v) (ω k)) +
          ((A.pairing (a * Q ^ m : ℕ)).pair (y k) (ω k) +
            ∑ v : Fin (K + 1), (A.pairing (t + (v + 1 : ℕ) * Q)).pair (y k) (z k v)) +
          72 * (D k).totalJumpBound ^ 2 * (K + 1) ^ 2 - Real.log Q * ‖y k‖ ^ 2 :=
        le_sub_iff_add_le.2 <|
          A.height_harderNarasimhanAt_le far (point k) a_pos.ne' m_pos.ne' apart
    _ = ∑ v, A.height (z k v) + error k * dyadicScale k ^ 2 := by
        simp only [error, g, b, ← sum_div, EuclideanCone.norm_smul, NNReal.coe_inv, sum_sub_distrib]
        field [NeZero.ne]

theorem farTerms_sub_le {p p' : Option (Fin (K + 1)) → A} {w w' : A} {R : ℝ≥0}
    (p_le : ∀ v, ‖p v‖ ≤ R) (p'_le : ∀ v, ‖p' v‖ ≤ R) (w_le : ‖w‖ ≤ (K + 2) * R)
    (near : dist w' w ≤ ∑ v, dist (p' v) (p v)) :
    farTerms Q a m t w' p' - farTerms Q a m t w p ≤
      8 * (Real.log a + Real.log Q + (K + 1)) * ((K + 2) * R) * ∑ v, dist (p' v) (p v) := by
  set D := ∑ v, dist (p' v) (p v)
  set l := Real.log a + Real.log Q + (K + 1)
  set r : ℝ := (K + 2) * R
  let ω := (m : ℝ≥0)⁻¹ • p none
  let ω' := (m : ℝ≥0)⁻¹ • p' none
  have R_le : R ≤ r := le_mul_of_one_le_left R.2 (by linarith [K.cast_nonneg (α := ℝ)])
  have le_D (v) : dist (p' v) (p v) ≤ D :=
    single_le_sum (f := fun v => dist (p' v) (p v)) (fun _ _ => dist_nonneg) (mem_univ v)
  have logs_le : Real.log a + Real.log Q ≤ l := le_add_of_nonneg_right (by positivity)
  have weight_le : Real.log a + m * Real.log Q ≤ m * l := by
    grw [← logs_le, mul_add, ← le_mul_of_one_le_left (by positivity) (mod_cast m_pos)]
  have ray {u : 𝓞 F} (le : meanLogAbs (u : F) ≤ m * l) (y' y : A) :=
    calc |(A.divisorPairing u).pair y' ω' - (A.divisorPairing u).pair y ω|
      _ ≤ m * l * ‖ω'‖ * dist y' y + ‖y‖ * (m * l * dist ω' ω) := by
          grw [BusemannPairing.abs_pair_sub_le, le] <;> exact norm_nonneg _
      _ = l * ‖p' none‖ * dist y' y + ‖y‖ * (l * dist (p' none) (p none)) := by
          simp only [ω, ω', EuclideanCone.norm_smul, dist_smul_smul]
          push_cast
          field
      _ ≤ l * R * dist y' y + ‖y‖ * (l * D) := by
          grw [p'_le, le_D]
          exact norm_nonneg _
  have infty := calc (A.divisorPairing (a * Q ^ m : ℕ)).pair w' ω' -
        (A.divisorPairing (a * Q ^ m : ℕ)).pair w ω
    _ ≤ l * R * dist w' w + ‖w‖ * (l * D) := by
        have weight : meanLogAbs (((a * Q ^ m : ℕ) : 𝓞 F) : F) = Real.log a + m * Real.log Q := by
          simp [meanLogAbs_mul, meanLogAbs_pow, meanLogAbs_natCast, a_pos.ne', far.pos.ne']
        exact le_of_abs_le (ray (weight.trans_le weight_le) w' w)
    _ ≤ l * r * D + r * (l * D) := by grw [R_le, near, w_le]
  have data := calc ∑ v, (A.divisorPairing a).pair (p v) ω -
        ∑ v, (A.divisorPairing a).pair (p' v) ω'
    _ ≤ ∑ v, (l * R * dist (p' v) (p v) + ‖p v‖ * (l * D)) := by
        have weight : meanLogAbs ((a : 𝓞 F) : F) ≤ m * l := by
          simpa [meanLogAbs_natCast] using (le_add_of_nonneg_right (by positivity)).trans weight_le
        rw [← sum_sub_distrib]
        exact sum_le_sum fun v _ => (abs_sub_le_iff.1 (ray weight (p' v) (p v))).2
    _ ≤ ∑ v, (l * r * dist (p' v) (p v) + R * (l * D)) := by
        gcongr with v
        exact p_le v
    _ = l * r * D + r * (l * D) := by
        simp [-Fintype.sum_option, sum_add_distrib, ← mul_sum, r, D]
        ring
  let P (v : Fin (K + 1)) := A.divisorPairing (t + (v + 1 : ℕ) * Q)
  have weight (v : Fin (K + 1)) := calc meanLogAbs ((t + (v + 1 : ℕ) * Q : 𝓞 F) : F)
    _ ≤ Real.log Q + (K + 1) := by
        simpa [add_comm] using le_of_abs_le (far.abs_meanLogAbs_evalLocalParameter_sub_le (some v))
    _ ≤ l := by linarith [Real.log_natCast_nonneg a]
  have finite := calc ∑ v, (P v).pair w' (p' v) - ∑ v, (P v).pair w (p v)
    _ ≤ ∑ v : Fin (K + 1), (l * ‖p' v‖ * dist w' w + ‖w‖ * (l * dist (p' v) (p v))) := by
        rw [← sum_sub_distrib]
        refine sum_le_sum fun v _ => le_of_abs_le ?_
        grw [BusemannPairing.abs_pair_sub_le, weight] <;> exact norm_nonneg _
    _ ≤ ∑ v : Fin (K + 1), (l * R * D + r * (l * dist (p' v) (p v))) := by grw [p'_le, near, w_le]
    _ ≤ ∑ v, (l * R * D + r * (l * dist (p' v) (p v))) := by
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_left (by positivity)
    _ = l * r * D + r * (l * D) := by
        simp [-Fintype.sum_option, sum_add_distrib, ← mul_sum, r, D]
        ring
  have long := calc Real.log Q * (‖w‖ ^ 2 - ‖w'‖ ^ 2)
    _ ≤ Real.log Q * (2 * ‖w‖ * D) := by
        have le : ‖w‖ ≤ D + ‖w'‖ := (dist_triangle_left _ _ w').trans (add_le_add_left near _)
        gcongr
        nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - ‖w'‖)]
    _ ≤ l * (2 * r * D) := by grw [w_le, ← logs_le, ← Real.log_natCast_nonneg a, zero_add]
  unfold farTerms
  linear_combination infty + data + finite + long

end Far

theorem lipschitzHeight_farMarkedPoint_le {K Q a m : ℕ} {t : 𝓞 F} (far : HasDominantDenominator t Q)
    (a_pos : 0 < a) (apart : ∀ v : Fin (K + 1), IsCoprime (a : 𝓞 F) (t + (v + 1 : ℕ) * Q))
    (m_pos : 0 < m) (ω : A) (z : Fin (K + 1) → A) {R G : ℝ≥0} :
    letI p (v : Option _) := v.elim ((m : ℝ≥0) • ω) z
    letI w := harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ p ((t : F) / Q : F)
    (∀ v, ‖p v‖ ≤ R) → 8 * (Real.log a + Real.log Q + (K + 1)) * ((K + 2) * R) ≤ G →
    lipschitzHeight Λ 0 w ≤ ∑ v, lipschitzHeight (Λ + G) 0 (p v) +
      (Λ + G) * ∑ v, dist (p v) ((p v).truncate R) +
      ((A.divisorPairing (a * Q ^ m : ℕ)).pair w ω - ∑ v, (A.divisorPairing a).pair (p v) ω +
        ∑ v : Fin (K + 1), (A.divisorPairing (t + (v + 1 : ℕ) * Q)).pair w (z v) -
        Real.log Q * ‖w‖ ^ 2 + 72 * ((K + 2) * R) ^ 2 * (K + 1) ^ 2) := by
  set p := fun v : Option _ => v.elim ((m : ℝ≥0) • ω) z
  set w := harderNarasimhanFibre _ p _
  intro p_le le
  have total : ∑ _ : Option (Fin (K + 1)), (R : ℝ) = (K + 2) * R := by
    simp [add_assoc, one_add_one_eq_two]
  have w_le : ‖w‖ ≤ (K + 2) * R := by
    grw [show ‖w‖ ≤ _ from LimitBundleFiltration.norm_fibre_le ..,
      norm_harderNarasimhanFiltration₂_le, p_le, total]
  refine le_of_forall_pos_le_add fun δ δ_pos => ?_
  obtain ⟨ε, ε_pos, small⟩ := exists_pos_mul_lt δ_pos (Fintype.card (Option (Fin (K + 1))))
  choose p' c word witness using fun v =>
    exists_isBoundedDefinableLimit (Λ := Λ + G) (x := p v) (lt_add_of_pos_right _ ε_pos) R
  let w' := harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ p' ((t : F) / Q : F)
  let D := ∑ v, dist (p' v) (p v)
  have near : dist w' w ≤ D := dist_harderNarasimhanFibre_le ..
  have law : lipschitzHeight Λ 0 w ≤
      ∑ v, c v + (farTerms Q a m t w' p' + 72 * ((K + 2) * R) ^ 2 * (K + 1) ^ 2) + Λ * D := by
    grw [lipschitzHeight_le
      (mem_limitHeightBounds_farMarkedPoint far a_pos m_pos apart word), total,
      ← near, Pi.zero_apply, sub_zero]
  have back : farTerms Q a m t w' p' - farTerms Q a m t w p ≤ G * D := by
    grw [farTerms_sub_le far a_pos m_pos p_le (word · |>.norm_le) w_le near, le]
  have paid : ∑ v, c v + (Λ + G) * D ≤ ∑ v, lipschitzHeight (Λ + G) 0 (p v) +
      Fintype.card (Option (Fin (K + 1))) * ε + (Λ + G) * ∑ v, dist (p v) ((p v).truncate R) := by
    simpa only [D, sum_add_distrib, mul_sum, sum_const, card_univ, nsmul_eq_mul, NNReal.coe_add]
      using sum_le_sum fun v (_ : v ∈ univ) => witness v
  rw [farTerms.eq_1 _ _ _ _ w,
    show _ • p none = ω from inv_smul_smul₀ (mod_cast m_pos.ne') _] at back
  simp only [show ∀ v, p (some v) = z v from fun _ => rfl] at back
  linear_combination law + back + paid + small

theorem divisorPairing_mul {a b : ℕ} (coprime : IsCoprime (a : 𝓞 F) b) (ha : a ≠ 0) (hb : b ≠ 0)
    (y x : A) : (A.divisorPairing (a * b : ℕ)).pair y x =
      (A.divisorPairing a).pair y x + (A.divisorPairing b).pair y x := by
  have disjoint := coprime.disjoint_primeSupport
  have order (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
      𝔭.nnord (a * b : ℕ) = 𝔭.nnord a + 𝔭.nnord b := by
    rw [Nat.cast_mul, 𝔭.nnord_mul (by simp [ha, hb])]
  have primes : primeSupport ((a * b : ℕ) : 𝓞 F) = disjUnion _ _ disjoint := by
    ext 𝔭
    simp only [mem_disjUnion, mem_primeSupport_iff_nnord, order, ne_eq, add_eq_zero, not_and_or]
  have pair_eq (u) : (A.divisorPairing u).pair y x = ∑ 𝔭 ∈ primeSupport u,
    𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair y (𝔭.nnord u • x) := rfl
  rw [pair_eq, pair_eq, pair_eq, primes, sum_disjUnion]
  refine congrArg₂ _ (sum_congr rfl fun 𝔭 mem => ?_) (sum_congr rfl fun 𝔭 mem => ?_)
  · rw [order, nnord_eq_zero (disjoint_left.1 disjoint mem), add_zero]
  · rw [order, nnord_eq_zero (disjoint_right.1 disjoint mem), zero_add]

end FiltrationCone
