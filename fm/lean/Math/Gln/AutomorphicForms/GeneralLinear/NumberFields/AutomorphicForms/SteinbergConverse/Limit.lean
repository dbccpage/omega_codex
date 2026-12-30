import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LimitLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Cusps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (wl)
open GeneralLinearForms.Steinberg.Cusp

namespace Limit
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v w : Pl k} {S : Finset (Pl k)} {a : Sys k} {V : G k (n + 1) → ℂ}

theorem twist {Φ : G k n → ℂ} {b : Multiset ℂ} (hb : b.card = n) (hK : ∀ κ ∈ KO w n, ∀ g, Φ (g * finitePlaceEmbedding w κ) = Φ g)
    (h : ∀ ϖ, Unif w ϖ → ∀ j ≤ n, ∀ g, hecke w (blockScalarDiagonal j ϖ) Φ g = √(q w) ^ (j * (n + 1 - j)) * b.esymm j * Φ g) :
    Sat w (fun g => Real.exp (lnd g / 2) * Φ g) b := by
  refine ⟨hb, fun κ hκ g => by simp only [hK κ hκ, logNormDet_mul_maximalCompact _ hκ], fun ϖ hϖ j hj g => ?_⟩
  have := h ϖ hϖ j hj g
  have hf := GeneralLinearForms.Proofs₂.AsaiPeriod.orbit_finite symmetric_functions_aux_one hj hϖ
  have s0 : ((√(q w) : ℝ) : ℂ) ^ j ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (two_pos.trans_le (q2 w))).ne')
  rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this ⊢
  rw [show n + 1 - j = n - j + 1 by omega, mul_add_one, pow_add] at this
  refine mul_left_cancel₀ s0 ?_
  rw [Finset.mul_sum, Finset.sum_congr rfl (g := fun x => Real.exp (lnd g / 2) * Φ (g * finitePlaceEmbedding w x.out)), ← Finset.mul_sum, this]
  · ring
  · intro x hx
    obtain ⟨κ, hκ, κ', hκ', e⟩ := out_orb (hf.mem_toFinset.1 hx)
    rw [← mul_assoc, ← ofReal_pow, ← ofReal_mul, sq_pow, ← Real.exp_add, logDet_mul_jFin, e, Units.val_mul, Units.val_mul, det_mul, det_mul, norm_mul, norm_mul,
      norm_det_of_mem_maximalCompact₇ hκ, norm_det_of_mem_maximalCompact₇ hκ', det_partialScalar₂ hj, ← Units.val_pow_eq_pow_val, nrm_pow hϖ, one_mul, mul_one, Real.log_exp]
    congr 3; ring

theorem core (H : St_ht k) (R : St_ready k) (hV : Series S a V) {ϖ} (hϖ : Unif v ϖ) {c : ℂ} {x C : ℝ} (hc : 1 ≤ ‖c‖) (Cp : 0 < C)
    (h3 : ∀ g, lnd g ≤ x → Ready v g → ‖V (g * finitePlaceEmbedding v (D n ϖ)) - c * V g‖ ≤ Real.exp (lnd g))
    (hR : ∀ (w : Pl k) x (g : G k (n + 1)), Good C x g → ‖lastRow₄ (gv w g)‖ ≤ 1 → FirstColumnOnLastAxis (gv w g) → Ready w g)
    {g0 : G k (n + 1)} (hA : FirstColumnOnLastAxis (gv v g0)) (hr : ‖lastRow₄ (gv v g0)‖ ≤ 1) (hG : ∀ i : ℕ, Good C x (g0 * finitePlaceEmbedding v (D n (ϖ ^ i))))
    (hne : 2 * Real.exp (lnd g0) < ‖V g0‖) : HasEigenfunction k n a := by
  have hn := hV.unit.1
  obtain ⟨F, hF⟩ : ∃ F : ℕ → G k n → ℂ, ∀ i g, F i g = c⁻¹ ^ i * V (up n.le_succ g * g0 * finitePlaceEmbedding v (D n (ϖ ^ i))) := ⟨_, fun _ _ => rfl⟩
  have c0 : c ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hc)
  have ci (i : ℕ) (z : ℂ) : ‖c⁻¹ ^ i * z‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc))
  have ax (g : G k n) : FirstColumnOnLastAxis (gv v (up n.le_succ g * g0)) := by rw [map_mul, localComponent_blockEmbedding_succ]; exact hA.up _
  have step (g : G k n) (i : ℕ) (h : Good C x (up n.le_succ g * g0 * finitePlaceEmbedding v (D n (ϖ ^ i)))) :
      ‖F (i + 1) g - F i g‖ ≤ Real.exp (lnd (up n.le_succ g * g0)) * (1 / 2) ^ i := by
    have := h3 _ h.2.1 (hR v x _ h (by rw [localComponent_mul_localEmbedding]; exact (bd_D hϖ i).1.norm_lastRow_mul_le_one (by rwa [map_mul, localComponent_blockEmbedding_succ, lastRow_blockEmbedding_mul])) (by rw [localComponent_mul_localEmbedding]; exact (ax g).D _))
    refine le_trans (le_of_eq ?_) (((ci (i + 1) _).trans this).trans (decay hn hϖ _ i))
    rw [hF, hF, pow_succ ϖ, D_mul, map_mul (finitePlaceEmbedding v), ← mul_assoc, mul_sub, pow_succ _ i, mul_assoc _ c⁻¹ (c * _), inv_mul_cancel_left₀ c0]
  have fr (x) : ∃ N ≥ (0 : ℝ), ∀ (g : G k n) (i : ℕ), N * (1 + Real.log (hh (up n.le_succ g * g0))) ≤ i →
      Good C x (up n.le_succ g * g0 * finitePlaceEmbedding v (D n (ϖ ^ i))) := by
    obtain ⟨N, N0, h⟩ := far H hn hϖ C x (ht (lastColumn g0))
    exact ⟨N, N0, fun g i => h _ i (ax g) (by rw [lastColumn_up])⟩
  obtain ⟨N, N0, hN⟩ := fr x
  have cu : Continuous fun g : G k n => up n.le_succ g * g0 := (GeneralLinearForms.Proofs₂.LastRowFamilies.cont_up _).mul continuous_const
  have hΦ := cont_lim F _ _ (fun i => by
      rw [funext (hF i)]; exact continuous_const.mul (hV.v1.1.comp (cu.mul continuous_const)))
    (continuous_const.mul (continuous_const.add (((s_GodementJacquet_St_ht k _).cont.comp cu).log fun g => (one_pos.trans_le (lg _).1).ne')))
    (((reduction_theory_aux_two k _).lnd.1.comp cu).rexp) fun g i h => step g i (hN g i h)
  have ge (g) := geo (F · g) _ ⌈N * (1 + Real.log (hh (up n.le_succ g * g0)))⌉₊ fun i hi => step g i (hN g i (Nat.ceil_le.1 hi))
  have g1 := (geo (F · 1) _ 0 fun i _ => step 1 i (by rw [map_one, one_mul]; exact hG i)).2
  obtain ⟨Φ, eΦ⟩ : ∃ Φ : G k n → ℂ, ∀ g, limUnder atTop (F · g) = Φ g := ⟨_, fun _ => rfl⟩
  have inv (g g') (h : ∀ i, F i g = F i g') : Φ g = Φ g' := by rw [← eΦ, ← eΦ, funext h]
  simp only [eΦ] at hΦ ge g1
  have hS : ∀ᶠ w in cofinite, Sat w (fun g => Real.exp (lnd g / 2) * Φ g) (a w) := by
    filter_upwards [(adelicAnalysis_aux_three_holds k _).ae g0, S.eventually_cofinite_notMem, eventually_cofinite_ne v] with w h0 hw hv
    have sh (i : ℕ) := shift (w := w) (P := g0 * finitePlaceEmbedding v (D n (ϖ ^ i))) (by rwa [gv_mul_jFin_of_ne hv])
    choose κ hκ sh using sh
    simp only [← mul_assoc] at sh
    have fx := hV.v1.2.2.1 w hw
    have e1 (i g t) : F i (g * finitePlaceEmbedding w t) = c⁻¹ ^ i * V (up n.le_succ g * g0 * finitePlaceEmbedding v (D n (ϖ ^ i)) * finitePlaceEmbedding w (κ i) * finitePlaceEmbedding w (low w t)) := by
      rw [hF, ← (sh i g).2.2, fx _ (hκ i)]
    refine twist (hV.unit.2 w hw).1 (fun t ht g => inv _ _ fun i => by rw [e1, fx _ (lowerBlock_mem_maximalCompact ht), fx _ (hκ i), hF]) fun ϖ' hϖ' j hj g => ?_
    obtain ⟨x', hx'⟩ := R n S a V hV w hw ϖ' hϖ'
    obtain ⟨N', -, hN'⟩ := fr x'
    have hf := GeneralLinearForms.Proofs₂.AsaiPeriod.orbit_finite symmetric_functions_aux_one hj hϖ'
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf, ← sub_eq_zero]
    refine tendsto_nhds_unique ((tendsto_finsetSum _ fun x _ => (ge (g * finitePlaceEmbedding w x.out)).1).sub ((ge g).1.const_mul _))
      (squeeze_zero_norm' ?_ (half (Real.exp (lnd (up n.le_succ g * g0)))))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (N' * (1 + Real.log (hh (up n.le_succ g * g0))))] with i hi
    have G := (hN' g i hi).good_mul_integral H hn Cp (hκ i)
    have := hx' _ G.2.1 (hR w _ _ G (sh i g).1 (sh i g).2.1) j hj
    rw [logNormDet_mul_maximalCompact _ (hκ i), fx _ (hκ i), hk, finsum_mem_eq_finite_toFinset_sum _ hf] at this
    refine le_trans (le_of_eq ?_) (((ci i _).trans this).trans (decay hn hϖ _ i))
    simp only [e1, MonoidHom.comp_apply]
    rw [hF, mul_sub, Finset.mul_sum, mul_left_comm]
  obtain ⟨C1, B, hB⟩ := hV.v1.2.2.2
  obtain ⟨c1, hc1, -⟩ := s_GodementJacquet_St_ht2 k (n + 1)
  have L := lq0 v
  obtain ⟨r, mg⟩ := growth g0 (Φ := fun g => Real.exp (lnd g / 2) * Φ g) (C := Real.exp (-lnd g0 / 2) * (|C1| + 2))
    (K := c1 / 2 + (c1 + |B| * (c1 + n * ((N + 1) * Real.log (q v)))))
    ((continuous_ofReal.comp ((reduction_theory_aux_two k _).lnd.1.div_const 2).rexp).mul hΦ) (by positivity) fun g => by
      have t1 := (norm_sub_norm_le _ _).trans (ge g).2
      have t2 := (Nat.ceil_lt_add_one (mul_nonneg N0 (add_nonneg zero_le_one (lg (up n.le_succ g * g0)).2))).le
      generalize ⌈N * (1 + Real.log (hh (up n.le_succ g * g0)))⌉₊ = i at t1 t2
      have t3 := (ci i _).trans (hB (up n.le_succ g * g0 * finitePlaceEmbedding v (D n (ϖ ^ i))))
      rw [← hF, logNormDet_mul_diagonal hϖ] at t3
      have t4 := hc1 (up n.le_succ g * g0)
      have t5 : lnd g = -lnd g0 + lnd (up n.le_succ g * g0) := by rw [logNormDet_mul_eq_add, logNormDet_blockEmbedding_succ]; ring
      have t6 : 1 ≤ 1 + Real.log (hh (up n.le_succ g * g0)) := le_add_of_nonneg_right (lg _).2
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, t5]
      generalize 1 + Real.log (hh (up n.le_succ g * g0)) = l at *
      generalize lnd (up n.le_succ g * g0) = y at *
      have u0 : (i : ℝ) ≤ (N + 1) * l := by linarith
      have u1 : |y - n * (i * Real.log (q v))| ≤ (c1 + n * ((N + 1) * Real.log (q v))) * l := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (a := _ * _) (by positivity), add_mul, mul_assoc, mul_right_comm]
        gcongr
      have u2 : -B * (y - n * (i * Real.log (q v))) ≤ |B| * (c1 + n * ((N + 1) * Real.log (q v))) * l := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, mul_assoc]
        gcongr
      have u3 : 0 ≤ |B| * (c1 + n * ((N + 1) * Real.log (q v))) * l := by positivity
      have u4 := (abs_le.1 t4).2
      have u5 : 0 ≤ c1 * l := by positivity
      rw [add_mul, add_mul, Real.exp_add (c1 / 2 * l), mul_mul_mul_comm, ← Real.exp_add]
      generalize |B| * (c1 + n * ((N + 1) * Real.log (q v))) * l = T at *
      refine mul_le_mul (Real.exp_le_exp.2 (by linarith)) ?_ (norm_nonneg _) (Real.exp_pos _).le
      have v1 : ‖F i g‖ ≤ |C1| * Real.exp (c1 * l + T) :=
        t3.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (abs_nonneg _))
      have v2 : Real.exp y ≤ Real.exp (c1 * l + T) := Real.exp_le_exp.2 (by linarith)
      have v3 : 2 * Real.exp y * (1 / 2) ^ i ≤ 2 * Real.exp y := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      linarith
  refine ⟨_, r, (eventually_cofinite.1 hS).toFinset, fun h => ?_, mg, fun γ g _ => ?_, fun w hw => by simpa using hw⟩
  · have : Φ 1 = 0 := by simpa using congrFun h 1
    rw [this, hF, map_one, one_mul, pow_zero, pow_zero, pow_zero, D_one, map_one, mul_one, mul_one, one_mul, zero_sub, norm_neg] at g1
    exact hne.not_ge g1
  · have M := reductionTheory_matrix_holds k (n + 1)
    have e : up n.le_succ (rat γ : G k n) = rat (up n.le_succ γ) := ((M.map _ (algebraMap k (Ad k))).2.1 n _ γ).symm
    have : Φ (rat γ * g) = Φ g := inv _ _ fun i => by
      rw [hF, hF, map_mul, e, mul_assoc (rat _), mul_assoc (rat _),
        hV.v1.2.1 _ _ (((M.up n _ γ).2.1 n le_rfl).2 ((reductionTheory_matrix_holds k n).z0 γ).2.2.2.2.1)]
    simp only [this, logNormDet_mul_eq_add, (reduction_theory_aux_two k _).lnd.2.2, zero_add]
end Limit
open Limit

theorem s_limit (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] (H : St_ht k) (R : St_ready k) : St_limit k := by
  intro n S a V hV
  have hn := hV.unit.1
  have : Infinite (Pl k) := (numberFieldPlaces_residueCard_holds k).2.1
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset S
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k n v).1
  obtain ⟨c, x, hc, h3⟩ := three R hV hv hϖ
  obtain ⟨C, Cp, hR⟩ := rdy H hn
  obtain ⟨C1, h1⟩ := s_cusp k H R n S a V hV v hv ϖ hϖ
  obtain ⟨r, ⟨y, hy, b1, b2⟩, r1, r2, r3⟩ := (h1.and ((big v (-x)).and ((big' v (C * C1)).and (big' v (2 * C1))))).exists
  obtain ⟨g, e⟩ : ∃ g, g = y * finitePlaceEmbedding v (blockScalarDiagonal n (ϖ ^ r)) := ⟨_, rfl⟩
  obtain ⟨hl, hT, hr, -⟩ := gr H hn hϖ r hy e
  rw [← e] at b1 b2
  rw [Real.rpow_def_of_pos (two_pos.trans_le (q2 v)), show Real.log (q v) * (r / 4 : ℝ) = r * Real.log (q v) / 4 by ring] at b2
  rw [sq_pow, Nat.cast_mul, mul_assoc (n : ℝ)] at b1
  have L := lq0 v
  have ρ0 : 0 ≤ r * Real.log (q v) := by positivity
  generalize r * Real.log (q v) = ρ at *
  have N1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨d0, -, d1, -⟩ := delta_pos_and_le_one_div_eight hn
  obtain ⟨κ, hκ, hA⟩ := ex_ax (gv v g)
  rw [← localComponent_mul_localEmbedding] at hA
  refine core H R hV hϖ hc Cp h3 hR hA (by rw [localComponent_mul_localEmbedding]; exact (Bd.bounded_entries_of_mem_integral hκ).norm_lastRow_mul_le_one hr) (fun i => ?_) ?_
  · have t0 : 0 ≤ i * Real.log (q v) := by positivity
    have b := (bd_D (n := n) hϖ i).2
    rw [Good, logNormDet_mul_diagonal hϖ, lastColumn_D hA, logNormDet_mul_maximalCompact _ hκ, hl]
    generalize i * Real.log (q v) = t at *
    refine ⟨thick_j H hn b (thick_j (c := 0) (b := -ρ) H hn (Real.exp_zero ▸ Bd.bounded_entries_of_mem_integral (inv_mem hκ)) hT (by simp)) ?_, by nlinarith, ?_⟩
    · rw [show (1 + dl n / 4) * (-(n * ρ) - n * t) / n = -(ρ + t) - dl n * (ρ + t) / 4 by field_simp; ring]
      nlinarith
    · rw [show (1 / n - dl n) * (-(n * ρ) - n * t) = -(ρ + t) + n * dl n * (ρ + t) by field_simp; ring]
      refine (mul_le_mul_of_nonneg_left ((ht_lastColumn_mul_jFin_le H hn g hκ).trans b2) (by positivity)).trans_lt ?_
      rw [mul_mul_mul_comm, ← Real.exp_add]
      refine (mul_lt_mul_of_pos_right r2 (Real.exp_pos _)).trans_le ?_
      rw [← Real.exp_add, Real.exp_le_one_iff]
      nlinarith
  · rw [logNormDet_mul_maximalCompact _ hκ, hV.v1.2.2.1 v hv _ hκ, hl]
    by_contra h
    have C0 : 0 ≤ C1 * Real.exp (n * ρ / 2) := by
      by_contra h'
      nlinarith [norm_nonneg (V g)]
    have t := b1.trans (mul_le_mul_of_nonneg_left (not_lt.1 h) C0)
    rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm C1] at t
    have t' := t.trans_lt (mul_lt_mul_of_pos_right r3 (Real.exp_pos _))
    rw [← Real.exp_add, Real.one_lt_exp_iff] at t'
    nlinarith

end GeneralLinearForms.Steinberg
