import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedSupports

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Localised
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {L : Place v} {c e : (kv v)ˣ} {χ ω' : (kv v)ˣ →* ℂ}
  {H : GLv v (n + 1) → ℂ} {H' : GLv v (m + 1) → ℂ} {le : m + 1 ≤ n + 1} {ξ ξ' p : GLv v (n + 1)} {h₀ : GLv v (m + 1)}

theorem det_uni {u : GLv v n} (hu : Uni u) : GeneralLinearGroup.det u = 1 := Units.ext (uni_det hu)
theorem left_twist {ψ} {W : GLv v n → ℂ} (h : Left ψ W) : Left ψ (twist χ W) := fun u g hu => by
  rw [twist, twist, h _ _ hu, map_mul, det_uni hu, one_mul, mul_assoc]
theorem pair_type (F : Frame le ξ ξ' p h₀) (ho : ξ ∈ KO v (n + 1)) (hd : L.Deep χ c e) (hH : IsHowe (L.ψ.mulShift c) e H) (hH' : IsHowe (L.ψ.mulShift (-c)) e H')
    (g h) {k} (hk : k ∈ PrincipalCongruenceSubgroup₉ v (m + 1) e.val) : H (g * up le (h * k) * ξ) * twist χ H' (h * k) =
      L.ψ (c * if m + 1 = n + 1 then (lastRow₄ k - lastRow₄ 1) ⬝ᵥ (fun i => h₀.val i 0) else 0) * (H (g * up le h * ξ) * twist χ H' h) := by
  rw [map_mul, ← mul_assoc, howe_conj hH ho (Kl_up le hk), F.type, twist, twist, hH'.right _ _ hk, map_mul, map_mul, deep_det hd hk]
  generalize (if m + 1 = n + 1 then (lastRow₄ k - lastRow₄ 1) ⬝ᵥ (fun i => h₀.val i 0) else 0) = z
  have : L.ψ (c * z) = L.ψ (c * (sup 0 k - (k.val - 1).trace + z)) * L.ψ (-c * sup 0 k) * L.ψ (c * (k.val - 1).trace) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
  rw [this, AddChar.mulShift_apply, AddChar.mulShift_apply]; ring
theorem value (F : Frame le ξ ξ' p h₀) {ψ} (hH' : IsHowe ψ e H') (hc : Central ω' H') (h1 : H' 1 = 1) : twist χ H' h₀⁻¹ = (ω' (-1) * χ (-1) ^ (m + 1)) ^ n := by
  have hz : (blockScalarDiagonal (m + 1) ((-1) ^ n) : GLv v (m + 1)).val = (-1) ^ n := by
    rw [scalarUnit_eq_diagonal_const]; show diagonal _ = _
    rcases neg_one_pow_eq_or ℤ n with h | h <;> rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow, ← diagonal_neg]
  have hp : (h₀ * blockScalarDiagonal (m + 1) ((-1) ^ n)).val = (1 - shift (kv v) (m + 1)) ^ (n + 1) := by
    rw [Units.val_mul, hz, F.val, ← neg_sub 1, neg_pow (1 - _)]
    rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow, h.add_one.neg_one_pow]
  have hd : GeneralLinearGroup.det (h₀ * blockScalarDiagonal (m + 1) ((-1) ^ n)) = 1 := Units.ext (by
    show (h₀ * blockScalarDiagonal (m + 1) ((-1) ^ n)).val.det = 1
    rw [hp, det_pow, det_of_lowerTriangular _ fun i j hij => ?_]
    · simp [shift]
    · have : i.val < j.val := hij
      rw [Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), shift, of_apply, if_neg (by omega), sub_self])
  have hd' : GeneralLinearGroup.det h₀⁻¹ = ((-1) ^ n) ^ (m + 1) := by
    rw [map_mul] at hd
    rw [map_inv, inv_eq_of_mul_eq_one_right hd, scalarUnit_eq_diagonal_const]
    exact Units.ext (by show (diagonal _).det = _; simp)
  rw [twist, ← hH'.poly _ _ ((1 - Polynomial.X) ^ (n + 1)) (by simp [Polynomial.coeff_zero_eq_eval_zero]) (hp.trans (by simp)), inv_mul_cancel_left, ← mul_one (blockScalarDiagonal _ _), hc, h1, hd']
  simp only [map_pow]; ring
theorem sharp_flip (F : Frame le ξ ξ' p h₀) {ψ} (hH : IsHowe ψ e H) (g : GLv v (n + 1)) :
    sharp (m + 1) (fun g => H (g * ξ)) g = H (flip (g * up le (weylUnit _ (m + 1).zero_le * transposeInverse₃ h₀⁻¹)⁻¹) * ξ') := by
  rw [sharp_eq le, ← hH.poly _ p ((1 + Polynomial.X) ^ (m + 1)) (by simp [Polynomial.coeff_zero_eq_eval_zero]) (F.poly.trans (by simp)), ← F.eq]
  congr 1
  simp only [flip, transposeInv_mul, transposeInv_blockEmbedding, transposeInv_inv, transposeInv_transposeInv₃, transposeInv_weylUnit, mul_assoc, weyl_cancel]
  rw [← mul_assoc (weylUnit _ le) (up le _), weylUnit_up]
  simp only [map_mul, map_inv]; group
theorem sharp_up (W : GLv v (n + 1) → ℂ) (h : GLv v (m + 1)) : sharp (m + 1) W (up le h) =
    W (weylUnit _ (n + 1).zero_le * up le (weylUnit _ (m + 1).zero_le) * weylUnit _ le * up le (weylUnit _ (m + 1).zero_le * transposeInverse₃ h)) := by
  rw [sharp_eq le, transposeInv_blockEmbedding, mul_assoc _ (weylUnit _ le), weylUnit_up, mul_assoc, mul_assoc, ← mul_assoc (up le _), ← map_mul, weyl_cancel]
theorem lastRow_weylUnit_mul_transposeInv (h₀ : GLv v (m + 1)) : lastRow₄ (weylUnit _ (m + 1).zero_le * transposeInverse₃ h₀⁻¹) = fun i => h₀.val i 0 := by
  ext i
  rw [lastRow_succ, Units.val_mul, weylUnit_val, weyl_mul (m + 1).zero_le, show turn (m + 1).zero_le (Fin.last m) = 0 from Fin.ext (by simp [turn_val])]; rfl
theorem row_integral (F : Frame le ξ ξ' p h₀) (ho : ξ ∈ KO v (n + 1)) (ho' : ξ' ∈ KO v (n + 1)) (ho₀ : h₀ ∈ KO v (m + 1)) (hM : L.Mirabolic) (hs : L.Scale c e)
    (hH : IsHowe (L.ψ.mulShift c) e H) (h1 : H 1 = 1) (lt : m + 1 < n + 1) (h : GLv v (m + 1)) :
    rowIntegral L.μ (sharp (m + 1) fun g => H (g * ξ)) h = ((√‖c.val‖ : ℂ) ^ ((m + 1) * (n - m - 1)))⁻¹ * sharp (m + 1) (fun g => H (g * ξ)) (up le h) := by
  have hoo : weylUnit _ (m + 1).zero_le * transposeInverse₃ h₀⁻¹ ∈ KO v (m + 1) := mul_mem (weylUnit_mem_KO _) (transposeInv_mem_KO (inv_mem ho₀))
  have : ∀ x, sharp (m + 1) (fun g => H (g * ξ)) (up le h * rows le x) = {x | ‖x‖ ≤ ‖e.val‖}.indicator (fun _ => sharp (m + 1) (fun g => H (g * ξ)) (up le h)) x := fun x => by
    by_cases hx : ‖x‖ ≤ ‖e.val‖
    · have := howe_conj hH ho (Kl_weyl le (rows_Kl le hs.1 hx)) (weylUnit _ (n + 1).zero_le * transposeInverse₃ (up le h) * weylUnit _ le)
      rw [F.far _ (rows_far le x), AddChar.map_zero_eq_one, one_mul] at this
      rw [Set.indicator_of_mem (by exact hx), sharp_eq le, sharp_eq le, ← this]
      simp only [transposeInv_mul, mul_assoc, weyl_cancel]
    · rw [Set.indicator_of_notMem (by exact hx)]
      by_contra h0
      rw [sharp_flip F hH, mul_assoc (up le h), rows_up, ← mul_assoc, ← map_mul] at h0
      exact hx (rows_le hoo (norm_nonneg _) (support_block hM hs hH h1 lt (support_flip hM hs hH ho' F.uni' (by rw [lastRow_up_mul_rows lt]; simp) h0)).2)
  rw [rowIntegral_eq _ le]
  simp only [this]
  rw [integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet, volume_ball, hs.vol, real_smul]
  push_cast
  rw [inv_pow, mul_comm (m + 1)]
theorem hat_eq (hs : L.Scale c e) (b a y : Fin m → kv v) : hat L.μ L.ψ (L.ψ (c * (b ⬝ᵥ a)) • ballTruncatedRowCharacter L.ψ e b (-(c.val • a))) (c.val • y) =
    if ‖y - a‖ ≤ ‖e.val‖ then ((√‖c.val‖ : ℂ) ^ m)⁻¹ * L.ψ (c * (y ⬝ᵥ b)) else 0 := by
  have h1 : L.ψ (c * (b ⬝ᵥ a)) * L.ψ (b ⬝ᵥ -(c.val • a)) = 1 := by
    rw [← AddChar.map_add_eq_mul]; simp
  have h2 : ‖(L.δ / e).val‖ = ‖c.val‖ * ‖e.val‖ := by
    rw [Units.val_div_eq_div_val, norm_div, ← hs.2, div_eq_iff (norm_ne_zero_iff.2 e.ne_zero)]; ring
  rw [hat_smul, Pi.smul_apply, fourier_wave₂, hs.vol, ballTruncatedRowCharacter, neg_neg, ← smul_sub, norm_smul, h2, smul_dotProduct]
  simp only [mul_le_mul_iff_right₀ (norm_pos_iff.2 c.ne_zero), smul_eq_mul]
  split_ifs
  · push_cast; rw [inv_pow]; linear_combination (((√‖c.val‖ : ℝ) : ℂ) ^ m)⁻¹ * L.ψ (c * (y ⬝ᵥ b)) * h1
  · simp

end Localised
open Localised

theorem s_localised (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h3 : St_mirabolic K) (h4 : St_matrices) : St_localised K := by
  intro v L n m le c e χ ω' H H' m0 hd hH hH' hc h1 h1'
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hM := h3 v L
  have hs := hd.1
  obtain ⟨ξ, ξ', h₀, p, F, ho, ho', ho₀⟩ : ∃ ξ ξ' h₀ p, Frame le ξ ξ' p h₀ ∧ ξ ∈ KO v (n + 1) ∧ ξ' ∈ KO v (n + 1) ∧ h₀ ∈ KO v (m + 1) := by
    obtain ⟨_, _, _, _, F⟩ := exists_frame h4 (kv v) le
    exact ⟨_, _, _, _, F, map_intCast_mem_integralGL _, map_intCast_mem_integralGL _, map_intCast_mem_integralGL _⟩
  have hoo : weylUnit _ (m + 1).zero_le * transposeInverse₃ h₀⁻¹ ∈ KO v (m + 1) := mul_mem (weylUnit_mem_KO _) (transposeInv_mem_KO (inv_mem ho₀))
  have T := fun g h k => pair_type F ho hd hH hH' g h (k := k)
  have S := sharp_flip F hH
  have hsum := F.sum
  have ha := lastRow_weylUnit_mul_transposeInv h₀
  set a : Fin (m + 1) → kv v := fun i => h₀.val i 0
  set o := weylUnit _ (m + 1).zero_le * transposeInverse₃ h₀⁻¹ with eo
  have near : ∀ y, ‖y - a‖ ≤ ‖e.val‖ → ‖y ᵥ* o⁻¹.val - lastRow₄ 1‖ ≤ ‖e.val‖ := fun y hy => by
    have := vecMul_le (inv_mem hoo) (norm_nonneg _) hy
    rwa [sub_vecMul, ← ha, ← lastRow_mul₂, mul_inv_cancel] at this
  have far : ¬‖(0 : Fin (m + 1) → kv v) - lastRow₄ 1‖ ≤ ‖e.val‖ := fun h => by
    rw [zero_sub, norm_neg] at h
    exact (hs.1.trans_le one_le_norm_lastRow_one).not_ge h
  have cancel : ∀ x, L.ψ.mulShift c x * L.ψ.mulShift (-c) x = 1 := fun x => by
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul]; simp
  have lU : Left (L.ψ.mulShift c) fun g => H (g * ξ) := fun u g hu => by simp only [mul_assoc, hH.left _ _ hu]
  have lU' := left_twist (χ := χ) hH'.left
  have val : ∀ u, Uni u → H u = L.ψ (c * sup 0 u) := fun u hu => by rw [← mul_one u, hH.left _ _ hu, h1, mul_one, mul_one, AddChar.mulShift_apply]
  obtain ⟨t1, t2⟩ := isLocallyConstant_hasCompactSupport_wave L e (lastRow₄ 1) (-(c.val • a))
  refine ⟨ξ, L.ψ (c * (lastRow₄ 1 ⬝ᵥ a)) • ballTruncatedRowCharacter L.ψ e (lastRow₄ 1) (-(c.val • a)), o, hoo, L.ψ (c * sup 0 ξ), char_ne _ _, t1.comp (_ * ·), t2.smul_left (f := fun _ => _), ⟨?_, ?_⟩, ?_, fun h => ?_⟩
  · simp only [Pi.smul_apply, ballTruncatedRowCharacter, far, ite_false, smul_zero]
  · show hat _ _ _ _ = 0
    rw [← smul_zero c.val, hat_eq hs, if_neg fun h => far (by simpa using near _ h)]
  · ext h
    simp only [Datum.left, Pi.smul_apply, smul_eq_mul]
    by_cases hh : h ∈ coset e 1
    · rw [Set.indicator_of_mem hh]
      obtain ⟨u, hu, k, hk, rfl⟩ := hh
      have := T 1 1 k hk
      simp only [one_mul, map_one, twist, h1', mul_one] at this
      rw [mul_one, map_mul, mul_assoc _ _ ξ, hH.left _ _ (uni_up le hu).1, lU' _ _ hu, (uni_up le hu).2, mul_mul_mul_comm, cancel, one_mul, lastRow_unipotent_mul₄ hu, twist, this, val _ F.uni,
        ballTruncatedRowCharacter, if_pos (norm_lastRow_sub_le_of_mem_Kl hk)]
      split_ifs
      · simp only [← AddChar.map_add_eq_mul, Pi.one_apply, mul_one]
        congr 1; simp; ring
      · simp
    · rw [Set.indicator_of_notMem hh, mul_zero]
      by_contra h0
      have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
      rcases le.eq_or_lt with eq | lt
      · obtain rfl : m = n := by omega
        have h3 := right_ne_zero_of_mul h0
        rw [if_pos rfl, ballTruncatedRowCharacter] at h3
        rw [up_self] at h2
        exact hh (support hM hs hH ho F.uni (by_contra fun h' => h3 (by rw [if_neg h', mul_zero])) h2)
      · rw [← mul_one (up le h), ← rows_zero le] at h2
        exact hh (support_block hM hs hH h1 lt (support hM hs hH ho F.uni (by rw [lastRow_up_mul_rows lt]; simp) h2)).1
  · have key : sharp (m + 1) (fun g => H (g * ξ)) (up le h) * sharp (m + 1) (twist χ H') h *
        (if m + 1 = n + 1 then (if ‖lastRow₄ h - a‖ ≤ ‖e.val‖ then L.ψ (c * (lastRow₄ h ⬝ᵥ lastRow₄ 1)) else 0) else 1) =
        L.ψ (c * sup 0 ξ) * (ω' (-1) * χ (-1) ^ (m + 1)) ^ n * L.ψ ((n + 1 : ℕ) * (m + 1 : ℕ) * c.val) * (coset e o).indicator 1 h := by
      by_cases hh : h ∈ coset e o
      · rw [Set.indicator_of_mem hh]
        obtain ⟨u, hu, k, hk, rfl⟩ := hh
        have hk' : transposeInverse₃ k⁻¹ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) e.val := transposeInv_mem_congruenceSubgroup ((congr v _ _).inv_mem hk)
        have := T (weylUnit _ (n + 1).zero_le * up le (weylUnit _ (m + 1).zero_le) * weylUnit _ le) (weylUnit _ (m + 1).zero_le * transposeInverse₃ (o * k)) _ hk'
        rw [show weylUnit _ (m + 1).zero_le * transposeInverse₃ (o * k) * transposeInverse₃ k⁻¹ = h₀⁻¹ by
          rw [mul_assoc, ← transposeInv_mul, mul_inv_cancel_right, eo, transposeInv_mul, transposeInv_weylUnit, weyl_cancel, transposeInv_transposeInv₃], value F hH' hc h1',
          ← hH.poly _ p ((1 + Polynomial.X) ^ (m + 1)) (by simp [Polynomial.coeff_zero_eq_eval_zero]) (F.poly.trans (by simp)), mul_assoc _ _ ξ, F.eq, val _ F.uni'] at this
        have hr : ‖lastRow₄ (o * k) - a‖ ≤ ‖e.val‖ := by
          have := vecMul_le hoo (norm_nonneg _) (norm_lastRow_sub_le_of_mem_Kl (Kl_conj hoo hk))
          rwa [sub_vecMul, ← lastRow_mul₂, ← lastRow_mul₂, one_mul, inv_mul_cancel_right, ha] at this
        have hdot : lastRow₄ (o * k) ⬝ᵥ lastRow₄ 1 = lastRow₄ (transposeInverse₃ k⁻¹) ⬝ᵥ a := by
          rw [lastRow_mul₂, ha, ← one_mul (transposeInverse₃ _), lastRow_mul₂, show (transposeInverse₃ k⁻¹).val = k.valᵀ from rfl, vecMul_transpose, dotProduct_comm _ a, dotProduct_mulVec]
        rw [mul_assoc u, map_mul, lU.sharp le _ _ (uni_up le hu).1, lU'.sharp le_rfl _ _ hu, (uni_up le hu).2, mul_mul_mul_comm, AddChar.inv_apply, AddChar.inv_apply, cancel, one_mul,
          lastRow_unipotent_mul₄ hu, if_pos hr, sharp_up, sharp_eq le_rfl, weylUnit_self, mul_one, hdot, Pi.one_apply, mul_one, mul_right_comm (L.ψ _), ← AddChar.map_add_eq_mul,
          show c.val * sup 0 ξ + (n + 1 : ℕ) * (m + 1 : ℕ) * c.val = c * sup 0 ξ' + c * if m + 1 = n + 1 then lastRow₄ 1 ⬝ᵥ a else 0 by rw [← mul_add, hsum]; push_cast; ring,
          AddChar.map_add_eq_mul, mul_right_comm (L.ψ _), this, mul_right_comm (L.ψ _), ← AddChar.map_add_eq_mul, mul_comm]
        congr 1
        split_ifs
        · congr 1; rw [sub_dotProduct]; ring
        · simp
      · rw [Set.indicator_of_notMem hh, mul_zero]
        by_contra h0
        have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
        rw [S, ← map_mul] at h2
        refine hh (coset_inv hoo ?_)
        rcases le.eq_or_lt with eq | lt
        · obtain rfl : m = n := by omega
          have h3 := right_ne_zero_of_mul h0
          rw [if_pos rfl] at h3
          rw [up_self] at h2
          exact support_flip hM hs hH ho' F.uni' (by rw [lastRow_mul₂]; exact near _ (by_contra fun h' => h3 (if_neg h'))) h2
        · rw [← mul_one (up le _), ← rows_zero le] at h2
          exact (support_block hM hs hH h1 lt (support_flip hM hs hH ho' F.uni' (by rw [lastRow_up_mul_rows lt]; simp) h2)).1
    simp only [Nat.add_sub_cancel]
    rw [div_mul_eq_mul_div, ← key, hat_eq hs]
    rcases le.eq_or_lt with eq | lt
    · rw [rowIntegral_of_le _ le (by omega), if_pos eq, if_pos eq, show (((n + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - 1).natAbs = 1 by omega]
      split_ifs <;> ring
    · rw [row_integral F ho ho' ho₀ hM hs hH h1 lt, if_neg lt.ne, if_neg lt.ne, show (((n + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - 1).natAbs = n - m - 1 by omega]
      ring

end GeneralLinearForms.Pairs
