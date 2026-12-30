import Gln.AutomorphicForms.GeneralLinear.UniformDecay.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.SiegelSetDecay

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.SiegelSetDecayProof

theorem deU : St_bas → St_box → St_cmp → St_sa → AllIdeleLogNormProperties → St_avg → St_mat → ReductionTheoryDef3 → SiegelSetReduction →
    ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) M (N : ℕ), ∃ (P : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ w : AdelicBoundedContinuous k (m + 2), IsCuspidalFunction₂ w → IsSmoothVector₃ w →
      Lev Set.univ M w → ∀ g : G k (m + 2), (∃ ξ : NonzeroVector k (m + 2), ∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) →
        ‖w g‖ ≤ pN P w * D * Real.exp (N * lnd g) := by
  intro hb hx hc hs hl ha hm ho hsie k _ _ _ m M N
  have A := hb k
  have L := hl k
  have O := (ho k (m + 2)).lnd
  have Cm := hc k (m + 2)
  obtain ⟨K, c, cK, hK⟩ := hsie k (m + 2)
  obtain ⟨-, mD, ⟨R, s2⟩, -⟩ := hs k
  obtain ⟨b, hb1⟩ := low A L hx cK
  obtain ⟨B, hB⟩ := cK.exists_bound_of_continuousOn O.1.continuousOn
  obtain ⟨E, E0, hE⟩ := bE Cm cK
  obtain ⟨N₀, N0, hN⟩ := fix A Cm cK M
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  generalize hP : N * ((m + 2) * (m + 1)) * Module.finrank ℚ k = P
  refine ⟨P, (E * (m + 2 : ℕ) * N₀ * |R| * Real.exp (2 * c / Module.finrank ℚ k)) ^ P *
    Real.exp (N * (B - (m + 2 : ℕ) * (b - 2 * c))), by positivity, fun w cu sm lev g ⟨ξ, hξ⟩ => ?_⟩
  suffices h : ‖w g‖ ≤ pN P w * (E * (m + 2 : ℕ) * N₀ * |R| * Real.exp (2 * c / Module.finrank ℚ k)) ^ P *
    Real.exp (N * (B - (m + 2 : ℕ) * (b - 2 * c))) * Real.exp (N * lnd g) from h.trans_eq (by ring)
  obtain ⟨γ, x, x1, κ1⟩ := hK g
  obtain ⟨j, x2⟩ := hb1 g γ x ξ κ1 hξ
  generalize hκ : (dg fun i => zr k (x i))⁻¹ * (rat γ * g) = κ at κ1
  have eq := inv_mul_eq_iff_eq_mul.1 hκ
  have x3 : lnd g = ∑ i, x i + lnd κ := by
    rw [← zero_add (lnd g), ← O.2.2 γ, ← O.2.1, eq, O.2.1, lnd, (hm _ _).dg.2.1, logNorm_prod_eq_sum₂ L]
  obtain ⟨i, hi⟩ := gap x x1 j
  have V := ha k (Blk (m + 2) (i + 1))
  have iv := fun γ g => cu.1 γ g ((hm k _).z0 γ).2.2.2.2.1
  have key := congrArg norm (dif V iv (cu.2 (i + 1) i.val.succ_pos (by omega) (rat γ * g)) N0 P 0).2
  rw [if_pos rfl, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, iv] at key
  have := V.prob
  have p0 := pN_nonneg₂ P w
  refine key.ge.trans ((norm_integral_le_of_norm_le_const (C := pN P w * (E * (m + 2 : ℕ) * N₀ * |R| *
    Real.exp (2 * c / Module.finrank ℚ k) * Real.exp (-(x i.castSucc - x i.succ) / Module.finrank ℚ k)) ^ P)
    ((ae_restrict_mem (.univ_pi fun _ => mD)).mono fun y hy => ?_)).trans ?_)
  · have zz : ∀ s r, (zr k (x s))⁻¹ * zr k (x r) = zr k (x r - x s) := fun s r =>
      inv_mul_eq_of_eq_mul (by rw [← L.zr'.2, add_sub_cancel])
    refine (BoundedContinuousFunction.norm_coe_le_norm _ _).trans ?_
    rw [eq, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (uni _), unipotent_mul_diagonal, mul_assoc, mul_assoc, inv_mul_cancel_left, ← mul_assoc,
      pw Cm (BoundedContinuousFunction.ext fun u => lev _ u (hN κ κ1 _ _ fun v p => by
        rw [zz, map_mul, (L.zr _).2.2, one_mul, Pi.smul_apply, nsmul_eq_mul, map_mul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((hy p trivial).2 v)))]
    refine (norm_difference_pow_le_of_smooth sm P _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ P) p0)
    rw [map_mul, map_mul, map_inv, show glInfiniteComponent (uni _) = _ from uni_map pinf _, (conj_unipotent_val_sub_one_and_inv _ _).1]
    refine norm_mul₃_le.trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul (hE κ κ1) (SmoothVectorGaugeEstimate.nrm_le (C := Real.exp
      ((2 * c + -(x i.castSucc - x i.succ)) / Module.finrank ℚ k) * (N₀ * |R|)) (by positivity) fun s r => ?_) (norm_nonneg _)
      E0).trans_eq (by rw [add_div, Real.exp_add]; ring)
    simp only [blk, Matrix.of_apply]
    split_ifs with h
    · simp only [Function.comp, zz, map_mul, Pi.smul_apply, map_nsmul]
      exact norm_mul_le_of_le (zr_box L (by
        linarith [x1 s i.castSucc (Nat.lt_succ_iff.1 h.1), x1 i.succ r h.2])).1 (norm_nsmul_le.trans
        (mul_le_mul_of_nonneg_left ((s2 (hy _ trivial)).1.trans (le_abs_self R)) N₀.cast_nonneg))
    · rw [norm_zero]; positivity
  rw [probReal_univ, mul_one, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [← hP, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d0.ne', ← mul_add, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ N.cast_nonneg
  nlinarith [(abs_le.1 (hB κ κ1)).1, Nat.cast_nonneg (α := ℝ) (m + 2)]

end GeneralLinearForms.Proofs₂.UniformDecayBound
