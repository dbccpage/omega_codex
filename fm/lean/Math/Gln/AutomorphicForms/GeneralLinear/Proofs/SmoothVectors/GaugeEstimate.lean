import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.TranslateDifferenceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {n : ℕ}
def el {R : Type} [CommRing R] (i : Fin n) (x : R) : GL (Fin n) R := RankinSelbergDefinitions.col (i + 1) (Pi.single (.last _) x)
theorem elementary_val_inv {R : Type} [CommRing R] (i : Fin n) (h : i.val + 1 < n) (x : R) :
    (el i x).val = 1 + single i ⟨i + 1, h⟩ x ∧ (el i x).inv = 1 - single i ⟨i + 1, h⟩ x := by
  have : (blk (i := i + 1) fun p : Blk n (i + 1) => if p.1.2.val = i + 1 then
      (Pi.single (Fin.last i) x : Fin (i + 1) → R) ⟨p.1.1, p.2.1⟩ else 0) = single i ⟨i + 1, h⟩ x := Matrix.ext fun a b => by
    simp only [blk, Matrix.of_apply, single, Pi.single_apply, Fin.ext_iff, Fin.val_last]
    split_ifs <;> first | rfl | omega
  exact ⟨congrArg (1 + ·) this, congrArg (1 - ·) this⟩
theorem nrm_le {E : Type} [NormedRing E] {A : Matrix (Fin n) (Fin n) E} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ a b, ‖A a b‖ ≤ C) : ‖A‖ ≤ n * C := by
  lift C to NNReal using C0
  rw [linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun a _ => (Finset.sum_le_card_nsmul _ _ C fun b _ => h a b).trans_eq (by simp)
variable {k : Type} [Field k] [NumberField k]
theorem half {c : k} (c0 : c ≠ 0) : ∃ B : ℝ, ∀ b : EE k, b ≠ 0 → ∃ x, ee (mixedEmbedding k c * b * x) = -1 ∧ ‖x‖ * ‖b‖ ≤ B := by
  let e := Module.finBasis ℝ (EE k)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (LinearMap.pi fun j => (Algebra.trace ℝ (EE k)).comp
    (LinearMap.mulLeft ℝ (mixedEmbedding k c * e j))) (LinearMap.ker_eq_bot'.2 fun b h => by
      have : (Algebra.trace ℝ (EE k)).comp (LinearMap.mulLeft ℝ (mixedEmbedding k c * b)) = 0 := e.ext fun j => 
        (congrArg (Algebra.trace ℝ (EE k)) (mul_right_comm _ b (e j))).trans (congrFun h j)
      exact ((IsUnit.mk0 c c0).map _).mul_right_eq_zero.1 (eq_zero_of_trace_mul_eq_zero₄ fun y => DFunLike.congr_fun this y))
  refine ⟨K * ‖(e : _ → EE k)‖, fun b b0 => ?_⟩
  have := ZeroHomClass.bound_of_antilipschitz _ hK b
  have ne := e.index_nonempty
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖Algebra.trace ℝ (EE k) (mixedEmbedding k c * e j * b)‖
  replace this := this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) K.2)
  generalize ht : Algebra.trace ℝ (EE k) (mixedEmbedding k c * e j * b) = t at this
  have t0 : t ≠ 0 := fun h => b0 (by simpa [h] using this)
  refine ⟨(2 * t)⁻¹ • e j, ?_, ?_⟩
  · rw [ee, mul_smul_comm, map_smul, mul_right_comm _ b, ht, ← exp_pi_mul_I, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ t0]
    congr 1; push_cast; ring
  · have := norm_pos_iff.2 t0
    rw [norm_smul, norm_inv, norm_mul, mul_assoc, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul (norm_le_pi_norm e j) ‹‖b‖ ≤ _› (norm_nonneg _) (norm_nonneg _), mul_nonneg (norm_nonneg (e j)) (norm_nonneg b)]
theorem invariant_rightTranslation_sub_one_pow {φ : AdelicBoundedContinuous k n} (h : IsInvariantRationalUnipotentFromRow n φ) (z) (j : ℕ) : IsInvariantRationalUnipotentFromRow n (((RightTranslationOperator₂ z - 1) ^ j) φ) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [pow_succ']; exact fun γ g a => congrArg₂ (· - ·) ((congrArg _ (mul_assoc _ _ _)).trans (ih γ _ a)) (ih γ g a)

theorem main : St_bas → St_cmp → St_psi → St_mat → ReductionTheoryDef3 → St_co1 → St_co2 → AllRightTranslationProperties → SmoothFunctionGaugeEstimates := by
  intro hb hc hp hm ho h1 h2 _ k _ _ _ n c D C N c0 hD
  have M := hm (Ad k) n
  have A := hb k
  obtain ⟨B, hB⟩ := half c0
  refine ⟨N * n, 2 ^ (N * n - 1) * (1 + (n * |C| * (n * |C|) * n * |B|) ^ (N * n)), fun φ iφ p y t o hy hO => ?_⟩
  have key : ∀ (w : AdelicBoundedContinuous k n) (i : Fin n) x, IsInvariantRationalUnipotentFromRow n w → p ≤ i.val → i.val + 1 < n → co c p (RightTranslationOperator₂ (o⁻¹ * el i x * o) w) (y * dg t * o) =
      psi (algebraMap k _ c * ((rt t i).val * x)) * co c p w (y * dg t * o) := fun w i x iw a b => by
    obtain ⟨d1, -, d2⟩ := M.col (i + 1) (Pi.single (.last _) ((rt t i).val * x)) 0
    have y' := (M.qs 0).2.2 y ((M.z0 y).1.1 hy)
    have z := (M.nor 0 _ _ _ (Nat.zero_le _) y' d1).1
    have e : dg t * el i x = el i ((rt t i).val * x) * dg t := Units.ext (by
      rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, (elementary_val_inv i b _).1]
      rw [mul_add, add_mul, mul_one, one_mul, add_right_inj]
      refine Matrix.ext fun a' b' => ?_
      simp only [dg, diagonal_mul, mul_diagonal, Matrix.single_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e
        simp [rt, b, mul_right_comm _ x]
      · simp)
    have s := M.sup p _ _ z.1 hy
    rw [inv_mul_cancel_right, inv_inv, M.sup p _ _ hy d1.1, d2, if_pos ⟨by omega, b⟩, lst_eq_apply_last₂, Pi.single_eq_same, add_comm,
      add_left_inj] at s
    rw [coefficient_rightTranslate (h1 k n c), s, ← (h2 k n c w iw p).2.1 _ _ ⟨(inv_inv y ▸ z).1,
      fun a b e => (inv_inv y ▸ z).2 a b (by omega)⟩]
    congr 1
    rw [show y * dg t * o * (o⁻¹ * el i x * o) = y * (dg t * el i x) * o by group, e, el]
    group
  have mp := fun (R' : Type) [CommRing R'] (f : Ad k →+* R') (i : Fin n) x =>
    show GeneralLinearGroup.map f (el i x) = el i (f x) from ((M.map R' f).1 _ _).trans (congrArg _ (funext fun j =>
      Pi.apply_single (fun _ => f) (fun _ => map_zero f) _ _ _))
  have e0 : ∀ (R' : Type) [CommRing R'] (i : Fin n), i.val + 1 < n → el i (0 : R') = 1 := fun R' _ i b =>
    Units.ext (by simp [(elementary_val_inv i b _).1])
  refine ⟨fun s => ?_, fun v W iW lev ne i a b => (hD.2.2 v _).1 fun x hx => ?_⟩
  · obtain ⟨T, T1, hT⟩ := (h1 k n c).clm p
    have le : ∀ w : AdelicBoundedContinuous k n, ‖co c p w (y * dg t * o)‖ ≤ ‖w‖ := fun w =>
      hT w ▸ ((T w).norm_coe_le_norm _).trans ((T.le_of_opNorm_le T1 w).trans_eq (one_mul _))
    have p0 := pN_nonneg₂ (N * n) φ
    have one : ∀ i : Fin n, p ≤ i.val → i.val + 1 < n → ‖co c p φ (y * dg t * o)‖ * ‖pinf (rt t i).val‖ ^ (N * n) ≤
        pN (N * n) φ * (n * |C| * (n * |C|) * n * |B|) ^ (N * n) := fun i a b => by
      obtain ⟨x, x1, x2⟩ := hB _ ((rt t i).isUnit.map pinf).ne_zero
      have z : o⁻¹ * el i (infiniteInclusion x) * o = jE ((glInfiniteComponent o)⁻¹ * el i x * glInfiniteComponent o) := (hc k n).ext _ _ (by
        rw [((hc k n).jE _).1, map_mul, map_mul, map_inv, show glInfiniteComponent (el i _) = _ from mp _ pinf i _, (A.infiniteEmbeddingComponents x).1]) fun v => by
        rw [((hc k n).jE _).2, map_mul, map_mul, map_inv, show gv v (el i _) = _ from mp _ (pv v) i _, (A.infiniteEmbeddingComponents x).2, e0 _ i b,
          mul_one, inv_mul_cancel]
      have pw : ∀ j : ℕ, ‖co c p φ (y * dg t * o)‖ ≤ ‖co c p (((RightTranslationOperator₂ (o⁻¹ * el i (infiniteInclusion x) * o) - 1) ^ j) φ) (y * dg t * o)‖ := fun j => by
        induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ← hT (_ - _), map_sub,
            BoundedContinuousFunction.sub_apply, hT, hT, key _ i _ (invariant_rightTranslation_sub_one_pow iφ _ j) a b, A.ext (_ * _)
            (infiniteInclusion (mixedEmbedding k c * pinf (rt t i).val * x)) (by simp [(A.infiniteEmbeddingComponents _).1, (A.alg c).1, mul_assoc])
            fun v => by simp [(A.infiniteEmbeddingComponents _).2], psi_archimedean_inclusion A hp, x1, ContinuousLinearMap.one_apply, ← sub_one_mul, norm_mul]
          exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
      refine (mul_le_mul_of_nonneg_right ((pw _).trans ((le _).trans (z ▸ norm_difference_pow_le_of_smooth s (N * n) _))) (by positivity)).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ _) p0
      rw [show ((glInfiniteComponent o)⁻¹ * el i x * glInfiniteComponent o).val - 1 = (glInfiniteComponent o).inv * single i ⟨i + 1, b⟩ x * (glInfiniteComponent o).val by
        rw [Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, mul_add, add_mul, mul_one, Units.inv_mul, add_sub_cancel_left]; rfl]
      calc _ ≤ n * |C| * (n * ‖x‖) * (n * |C|) * ‖pinf (rt t i).val‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le_of_le (norm_mul_le_of_le (nrm_le (abs_nonneg _) fun a b =>
              (hO a b).2.1.trans (le_abs_self C)) (nrm_le (norm_nonneg _) fun a b => by
              rw [Matrix.single_apply]; split_ifs <;> simp)) (nrm_le (abs_nonneg _) fun a b => (hO a b).1.1.trans (le_abs_self C)))
              (norm_nonneg _)
        _ = n * |C| * (n * |C|) * n * (‖x‖ * ‖pinf (rt t i).val‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (x2.trans (le_abs_self B)) (by positivity)
    generalize hQ : (n * |C| * (n * |C|) * n * |B|) ^ (N * n) = Q at one
    have Q0 : 0 ≤ Q := hQ ▸ by positivity
    have t1 : (1 : ℝ) ≤ 2 ^ (N * n - 1) := one_le_pow₀ one_le_two
    have f0 := norm_nonneg φ
    rcases (Finset.univ.filter fun i : Fin n => p ≤ i.val ∧ i.val + 1 < n).eq_empty_or_nonempty with e | e
    · rw [e, Finset.prod_empty, mul_one]
      exact (le φ).trans ((le_add_of_nonneg_right p0).trans (le_mul_of_one_le_left (by positivity) (by nlinarith)))
    obtain ⟨i, i1, i2⟩ := Finset.exists_max_image _ (fun i => ‖pinf (rt t i).val‖) e
    have := one i (Finset.mem_filter.1 i1).2.1 (Finset.mem_filter.1 i1).2.2
    calc _ ≤ ‖co c p φ (y * dg t * o)‖ * (2 ^ (N * n - 1) * (1 ^ (N * n) + ‖pinf (rt t i).val‖ ^ (N * n))) := by
          gcongr
          refine le_trans ((Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => pow_le_pow_left₀ (by positivity)
            (add_le_add_right (i2 j hj) 1) N).trans ?_) (add_pow_le zero_le_one (norm_nonneg _) _)
          rw [Finset.prod_const, ← pow_mul]
          exact pow_le_pow_right₀ (by simp) (Nat.mul_le_mul_left _ (card_finset_fin_le _))
      _ ≤ _ := by
          rw [mul_left_comm, mul_assoc (2 ^ _), one_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [le φ, mul_nonneg Q0 f0]) (by positivity)
  · have x1 : ∀ w, ‖pv w (W.val * ev v x)‖ ≤ ‖pv w W.val‖ := fun w => by
      rw [map_mul, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      by_cases e : w = v
      · subst e; rwa [(A.ev w x).2.1]
      · simp [(A.ev v x).2.2 w e]
    have g := fun w => show gv w (el i _) = _ from mp _ (pv w) i (W.val * ev v x)
    have k1 := key φ i (W.val * ev v x) iφ a b
    rw [show RightTranslationOperator₂ _ φ = φ from BoundedContinuousFunction.ext fun u => lev _ u ⟨?_, fun w e => ?_, fun w => ⟨?_, fun a' b' => ?_⟩⟩,
      right_eq_mul₀ ne] at k1
    · rw [← k1]
      refine congrArg psi (A.ext _ _ (by simp [(A.ev v _).1]) fun w => ?_)
      by_cases e : w = v
      · subst e
        have : pv w D.val * pv w (D⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
        simp only [map_mul, (A.ev w _).2.1, Units.val_mul]
        linear_combination (pv w (algebraMap k _ c) * pv w W.val * pv w (rt t i).val * x) * this
      · simp [(A.ev v _).2.2 w e]
    · rw [map_mul, map_mul, show glInfiniteComponent (el i _) = _ from mp _ pinf i _]
      simp [(A.ev v _).1, e0 _ i b]
    · rw [map_mul, map_mul, g]
      simp [(A.ev v _).2.2 w e, e0 _ i b]
    · have o1 := (ho k n).ko C o hO w
      rw [map_mul, map_mul, map_inv, g]
      refine mul_mem (mul_mem (inv_mem o1) (((hc k n).ko w _).2 fun a' b' => ?_)) o1
      have := (x1 w).trans (iW w)
      simp only [(elementary_val_inv i b _).1, (elementary_val_inv i b _).2, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.one_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp [-map_mul, this]
    · rw [map_mul, map_mul, map_inv, g, Units.val_mul, Units.val_mul, (elementary_val_inv i b _).1, mul_add, add_mul, mul_one, Units.inv_mul,
        add_sub_cancel_left, show (((gv w o)⁻¹).val * single i (⟨i + 1, b⟩ : Fin n) (pv w (W.val * ev v x)) * (gv w o).val) a' b' = pv w (o.inv a' i) * pv w (W.val * ev v x) *
          pv w (o.val ⟨i + 1, b⟩ b') by simp [Matrix.mul_apply, Matrix.single_apply, ite_and, -map_mul, -coe_units_inv]; rfl, norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (by positivity) ((hO _ _).1.2 w)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) ((hO _ _).2.2 w)).trans (x1 w))

end GeneralLinearForms.Proofs₂.SmoothVectorGaugeEstimate
