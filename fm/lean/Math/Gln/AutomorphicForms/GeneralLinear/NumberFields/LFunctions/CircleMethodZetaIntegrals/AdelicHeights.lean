import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalHeight
import Gln.GaussianModel.AllRanks.CuspForms.CuspHeight

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E]

namespace AdelicMatrixHeights
variable {r : ℕ}

theorem fin_le (x : Idele E) {F G : Place E → ℝ} (hF : ∀ᶠ v in cofinite, F v = 1) (hG : ∀ᶠ v in cofinite, G v = 1) (h0 : ∀ v, 0 ≤ F v)
    (h : ∀ v, F v ≤ ‖ev v x.1‖ * G v) : ∏ᶠ v, F v ≤ (∏ᶠ v, ‖ev v x.1‖) * ∏ᶠ v, G v := by
  have hx : ∀ᶠ v in cofinite, ‖ev v x.1‖ = 1 := eventually_unit x
  rw [← finprod_mul_distrib hx hG]
  exact finprod_le_finprod₀ hF h0 ((hx.and hG).mono fun v h => by simp [h.1, h.2] : ∀ᶠ v in cofinite, ‖ev v x.1‖ * G v = 1) h

theorem inf_le {b : ℝ} {F G : InfinitePlace E → ℝ} (h0 : ∀ w, 0 ≤ F w) (h : ∀ w, F w ≤ b * G w) :
    ∏ w, F w ^ w.mult ≤ b ^ Module.finrank ℚ E * ∏ w, G w ^ w.mult := by
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h0 w) _) fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (h0 w) (h w) _

theorem eventually_one (ξ : Mat r r E) : ∀ᶠ v in cofinite, htAt (ξ.map (ev v)) = 1 :=
  (eventually_all.2 fun i => eventually_all.2 fun j => eventually_norm_le (ξ i j)).mono fun _ h => htAt_eq_one h

def evI (w : InfinitePlace E) : Adele E →+* w.Completion := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)

theorem norm_evalInfinitePlace_le (w : InfinitePlace E) (z : Adele E) : ‖evI w z‖ ≤ ‖arch z‖ := (normAtPlace_arch w z).symm.trans_le (normAtPlace_le w _)

theorem norm_nat (w : InfinitePlace E) (m : ℕ) : ‖(m : w.Completion)‖ = m := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _), map_natCast, Complex.norm_natCast]

theorem round_inf (w : InfinitePlace E) : Round w.Completion := round_two (by simpa using norm_nat w 2)

theorem htInf_eq (ξ : Mat r r E) : htInf ξ = ∏ w : InfinitePlace E, htAt (ξ.map (evI w)) ^ w.mult := rfl

theorem one_le_htInf (ξ : Mat r r E) : 1 ≤ htInf ξ := Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_htAt (round_inf w) _)

theorem le_htInf (ξ : Mat r r E) (w : InfinitePlace E) : htAt (ξ.map (evI w)) ≤ htInf ξ := by
  rw [htInf_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  refine (le_self_pow₀ (one_le_htAt (round_inf w) _) w.mult_ne_zero).trans (le_mul_of_one_le_right (pow_nonneg (htAt_nonneg _) _) ?_)
  exact Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_htAt (round_inf w) _)

theorem finHt_nonneg (ξ : Mat r r E) : 0 ≤ ∏ᶠ v : Place E, htAt (ξ.map (ev v)) := finprod_nonneg fun _ => htAt_nonneg _

theorem ht_nonneg (ξ : Mat r r E) : 0 ≤ ht ξ := mul_nonneg (zero_le_one.trans (one_le_htInf ξ)) (finHt_nonneg ξ)

def principalIdeleInv (a : E) (h : a ≠ 0) : Idele E := diag (Units.mk0 a h)⁻¹

theorem ev_principalIdeleInv (v : Place E) (a : E) (h : a ≠ 0) : ev v (principalIdeleInv a h).1 = (ev v (algebraMap E _ a))⁻¹ := by
  rw [← fin_eq_ev, principalIdeleInv, fin_diag, ev_algebraMap]; simp

theorem inf_principalIdeleInv (w : InfinitePlace E) (a : E) (h : a ≠ 0) : (inf w (principalIdeleInv a h)).1 = (evI w (algebraMap E _ a))⁻¹ := by
  rw [principalIdeleInv, inf_diag, Units.val_inv_eq_inv_val, map_inv₀]; rfl

theorem nat_pos (v : Place E) {D : ℕ} (h : D ≠ 0) : 0 < ‖(D : Loc v)‖ := by
  rw [norm_pos_iff, ← map_natCast (algebraMap E (Loc v)), map_ne_zero]; exact_mod_cast h

theorem le_of_fits (v : Place E) {D : ℕ} (h : D ≠ 0) {z : Adele E} (hz : D * z ∈ integral E) : ‖ev v z‖ ≤ ‖(D : Loc v)‖⁻¹ := by
  have := hz v
  rwa [map_mul, map_natCast, norm_mul, ← le_inv_mul_iff₀ (nat_pos v h), mul_one] at this

theorem one_le_inv (v : Place E) {D : ℕ} (h : D ≠ 0) : 1 ≤ ‖(D : Loc v)‖⁻¹ :=
  (one_le_inv₀ (nat_pos v h)).2 (IsUltrametricDist.norm_natCast_le_one _ D)

section
variable {K : Type} [NormedField K] {A B : Matrix (Fin r) (Fin r) K} {a b : ℝ}
theorem mul_le (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin r) : ‖(A * B) i j‖ ≤ r * (a * b) := by
  rw [mul_apply]
  simpa using norm_sum_le_of_le Finset.univ (f := fun k => A i k * B k j) (n := fun _ => a * b) fun k _ => norm_mul_le_of_le (hA i k) (hB k j)
theorem mul_le' [IsUltrametricDist K] (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin r) : ‖(A * B) i j‖ ≤ a * b := by
  rw [mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (norm_mul_le_of_le (hA i i) (hB i j)))
    fun k _ => norm_mul_le_of_le (hA i k) (hB k j)

theorem map_move (e : Adele E →+* K) (κ κ' : GA r E) (ξ A : Mat r r E) {b : ℝ}
    (hb : ∀ B : Matrix (Fin r) (Fin r) K, (∀ i j, ‖B i j‖ ≤ 1) → ‖(ξ.map e + (A.map e + κ⁻¹.1.map e * B * κ'⁻¹.1.map e)).det‖ ≤ b) :
    htAt ((κ.1 * (ξ + A) * κ'.1).map e) ≤ ‖(κ.1.map e).det‖ * ‖(κ'.1.map e).det‖ * b := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_add _ (map_add e)]
  refine htAt_move ?_ ?_ _ _ hb <;> rw [← Matrix.map_mul] <;> simp
end

theorem move (r D : ℕ) (Ω : Set (GA r E)) (hD : D ≠ 0) (hΩ : IsCompact Ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ κ ∈ Ω, ∀ κ' ∈ Ω, ∀ ξ A : Mat r r E, Fits D A →
    ht (κ.1 * (ξ + A) * κ'.1) ≤ C * (1 + ‖realMat A‖) ^ (r * Module.finrank ℚ E) * ht ξ := by
  have hc := hΩ.union hΩ.inv
  obtain ⟨N, hN, hN'⟩ := Grand.Cusp.exists_denominator hc
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuousOn (f := fun κ : GA r E => realMat κ.1)
    (Continuous.continuousOn (by
      refine continuous_pi fun p => ?_
      exact continuous_arch.comp (Units.continuous_val.matrix_elem p.1 p.2)))
  have hb' : ∀ w, ∀ κ ∈ Ω ∪ Ω⁻¹, ∀ i j, ‖κ.1.map (evI w) i j‖ ≤ |b| := fun w κ h i j =>
    (norm_evalInfinitePlace_le w _).trans (((norm_le_pi_norm (realMat κ.1) (i, j)).trans (hb κ h)).trans (le_abs_self b))
  have hM : (((D * N ^ 4) ^ r : ℕ) : E) ≠ 0 := by exact_mod_cast pow_ne_zero _ (mul_ne_zero hD (pow_ne_zero _ hN))
  set c : ℝ := r * (r * (|b| * 1) * |b|)
  have c0 : 0 ≤ c := by positivity
  set c' : ℝ := (r.factorial * |b| ^ r) * (r.factorial * |b| ^ r) * (3 * (c + 2)) ^ r
  have p0 : 0 ≤ ∏ᶠ v, ‖ev v (principalIdeleInv _ hM).1‖ := finprod_nonneg fun _ => norm_nonneg _
  refine ⟨c' ^ Module.finrank ℚ E * ∏ᶠ v, ‖ev v (principalIdeleInv _ hM).1‖, by positivity, fun κ h κ' h' ξ A hA => ?_⟩
  have i1 : κ⁻¹ ∈ Ω ∪ Ω⁻¹ := .inr (by simpa using h)
  have i2 : κ'⁻¹ ∈ Ω ∪ Ω⁻¹ := .inr (by simpa using h')
  have k1 := inf_le (b := c' * (1 + ‖realMat A‖) ^ r) (F := fun w => htAt ((κ.1 * (ξ + A) * κ'.1).map (evI w))) (G := fun w => htAt (ξ.map (evI w)))
    (fun w => htAt_nonneg _) fun w => by
      have hd : ∀ κ ∈ Ω, ‖(κ.1.map (evI w)).det‖ ≤ r.factorial * |b| ^ r := fun κ h => by
        simpa using det_le (A := κ.1.map (evI w)) (u := fun _ => |b|) (w := 1) fun i j => by simpa using hb' w κ (.inl h) i j
      have a0 := norm_nonneg (realMat A)
      have h0 := htAt_nonneg (ξ.map (evI w))
      refine (map_move (evI w) κ κ' ξ A (b := (3 * ((c + 2) * (1 + ‖realMat A‖))) ^ r * htAt (ξ.map (evI w))) fun B hB => ?_).trans ?_
      · have t1 := Nat.le_ceil (‖realMat A‖ + c + 1)
        have t2 := Nat.ceil_lt_add_one (show 0 ≤ ‖realMat A‖ + c + 1 by positivity)
        refine (norm_det_add_le_three_mul _ _ (⌈‖realMat A‖ + c + 1⌉₊ : w.Completion) ?_ fun i j => ?_).trans ?_ <;> rw [norm_nat]
        · linarith
        · have := mul_le (mul_le (hb' w _ i1) hB) (hb' w _ i2) i j
          have : ‖A.map (evI w) i j‖ ≤ ‖realMat A‖ := (norm_evalInfinitePlace_le w _).trans (norm_le_pi_norm (realMat A) (i, j))
          refine (norm_add_le _ _).trans ?_
          linarith
        · gcongr
          nlinarith
      · rw [← mul_assoc 3, mul_pow, ← mul_assoc, ← mul_assoc]
        gcongr
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hd κ h) (hd κ' h') (norm_nonneg _) (by positivity)) (by positivity)
  have k2 := fin_le (principalIdeleInv _ hM) (eventually_one (κ.1 * (ξ + A) * κ'.1)) (eventually_one ξ) (fun v => htAt_nonneg _) fun v => by
    have he : ∀ κ ∈ Ω ∪ Ω⁻¹, ∀ i j, ‖κ.1.map (ev v) i j‖ ≤ ‖(N : Loc v)‖⁻¹ := fun κ h i j => le_of_fits v hN (hN' κ h i j)
    have hd : ∀ κ ∈ Ω, ‖(κ.1.map (ev v)).det‖ ≤ ‖(N : Loc v)‖⁻¹ ^ r := fun κ h => by
      simpa using det_le' (A := κ.1.map (ev v)) (u := fun _ => ‖(N : Loc v)‖⁻¹) (w := 1) fun i j => by simpa using he κ (.inl h) i j
    have h0 := htAt_nonneg (ξ.map (ev v))
    have n1 := one_le_inv v hN
    have d1 := one_le_inv v hD
    have n2 : 1 ≤ ‖(N : Loc v)‖⁻¹ ^ 2 := one_le_pow₀ n1
    have e : ‖((D : Loc v) * N ^ 2)⁻¹‖ = ‖(D : Loc v)‖⁻¹ * ‖(N : Loc v)‖⁻¹ ^ 2 := by simp [mul_comm]
    refine (map_move (ev v) κ κ' ξ A fun B hB => norm_det_add_le_of_ultrametric _ _ ((D : Loc v) * N ^ 2)⁻¹ ?_ fun i j => ?_).trans ?_ <;> rw [e]
    · nlinarith
    · have := mul_le' (mul_le' (he _ i1) hB) (he _ i2) i j
      have : ‖A.map (ev v) i j‖ ≤ ‖(D : Loc v)‖⁻¹ := le_of_fits v hD (hA i j)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> nlinarith
    · rw [← mul_assoc, ev_principalIdeleInv, map_natCast, map_natCast]
      refine mul_le_mul_of_nonneg_right ?_ h0
      refine (mul_le_mul_of_nonneg_right (mul_le_mul (hd κ h) (hd κ' h') (norm_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
      rw [← mul_pow, ← mul_pow]
      push_cast
      rw [← inv_pow, norm_pow, norm_inv, norm_mul, norm_pow]
      congr 1
      ring
  refine (mul_le_mul k1 k2 (finHt_nonneg _) ((zero_le_one.trans (one_le_htInf _)).trans k1)).trans_eq ?_
  rw [ht, htInf_eq, mul_pow, pow_mul]
  ring

theorem block0 {r' : ℕ} (ξ : Mat r r E) (ξ' : Mat r' r' E) (A : Mat r r' E) : ht ξ * ht ξ' ≤ ht (blocks ξ A 0 ξ') := by
  have e : ∀ {K : Type} [NormedField K] (e : Adele E →+* K), htAt (ξ.map e) * htAt (ξ'.map e) ≤ htAt ((blocks ξ A 0 ξ').map e) := fun e => by
    refine (htAt_block _ _ (A.map e)).trans_eq ?_
    rw [blocks, blocks, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero e)]
  rw [ht, ht, mul_mul_mul_comm, ← finprod_mul_distrib (eventually_one ξ) (eventually_one ξ')]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => mul_nonneg (htAt_nonneg _) (htAt_nonneg _)) (zero_le_one.trans (one_le_htInf _))
  · rw [htInf_eq, htInf_eq, htInf_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (htAt_nonneg _) _) (pow_nonneg (htAt_nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (htAt_nonneg _) (htAt_nonneg _)) (e _) _
  · exact finprod_le_finprod₀ (((eventually_one ξ).and (eventually_one ξ')).mono fun v h => by simp [h.1, h.2] :
      ∀ᶠ v in cofinite, htAt (ξ.map (ev v)) * htAt (ξ'.map (ev v)) = 1) (fun _ => mul_nonneg (htAt_nonneg _) (htAt_nonneg _)) (eventually_one _) fun v => e _

end AdelicMatrixHeights
open AdelicMatrixHeights

theorem s_ht : St_ht E where
  fin _ ξ v := ⟨one_le_htAt round_ultra _, entry_le_htAt round_ultra (ξ.map (ev v)), fun h => htAt_eq_one h⟩
  inf _ ξ := ⟨one_le_htInf ξ, (pi_norm_le_iff_of_nonneg (zero_le_one.trans (one_le_htInf ξ))).2 fun p => norm_le_iff_normAtPlace.2 fun w =>
    (normAtPlace_arch w _).trans_le ((entry_le_htAt (round_inf w) (ξ.map (evI w)) p.1 p.2).trans (le_htInf ξ w))⟩
  det _ _ _ := norm_det_add_le_three_mul
  move r D Ω hD hΩ := (move r D Ω hD hΩ).imp fun _ h => h.2
  block r r' D hD := by
    obtain ⟨C, C0, hC⟩ := move (E := E) (r + r') D {1} hD isCompact_singleton
    refine ⟨C, fun ξ ξ' A A' hA => (block0 ξ ξ' A).trans ?_⟩
    have := hC 1 rfl 1 rfl (blocks ξ A A' ξ') (blocks 0 0 (-A') 0) fun i j => by
      rw [blocks, submatrix_apply]
      rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp [hA _ _]
    rw [Units.val_one, Matrix.one_mul, Matrix.mul_one, show blocks ξ A A' ξ' + blocks 0 0 (-A') 0 =
      (fromBlocks ξ A A' ξ' + fromBlocks 0 0 (-A') 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm from rfl, fromBlocks_add,
      add_zero, add_zero, add_zero, add_neg_cancel] at this
    refine this.trans ?_
    have := ht_nonneg (blocks ξ A A' ξ')
    gcongr
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
    rw [realMat, blocks, submatrix_apply]
    rcases finSumFinEquiv.symm p.1 with i | i <;> rcases finSumFinEquiv.symm p.2 with j | j <;> simp
    exact norm_le_pi_norm (realMat A') (i, j)
  one r D hD := by
    have hD' : (D : E) ≠ 0 := by exact_mod_cast hD
    refine ⟨((r + 1).factorial : ℝ) ^ Module.finrank ℚ E * ∏ᶠ v, ‖ev v (principalIdeleInv _ hD').1‖, fun c M y b c0 hc h => ?_⟩
    have e : ∀ {K : Type} [NormedField K] (e : Adele E →+* K), (vecMulVec y b).map e = vecMulVec (e ∘ y) (e ∘ b) ∧ 0 < ‖e (algebraMap E _ c)‖ :=
      fun e => ⟨by ext i j; simp [vecMulVec_apply], norm_pos_iff.2 ((map_ne_zero (e.comp (algebraMap E _))).2 c0)⟩
    have k1 := inf_le (b := (r + 1).factorial * (M * (1 + ‖fun i => arch (b i)‖))) (F := fun w => htAt ((vecMulVec y b).map (evI w)))
      (G := fun w => ‖(inf w (principalIdeleInv c c0)).1‖) (fun w => htAt_nonneg _) fun w => by
        obtain ⟨e1, e2⟩ := e (evI w)
        have b0 := norm_nonneg fun i => arch (b i)
        rw [e1, inf_principalIdeleInv, norm_inv]
        refine (htAt_one (s := ‖evI w (algebraMap E _ c)‖⁻¹ * M) (t := 1 + ‖fun i => arch (b i)‖) ?_ (by linarith) (fun i => ?_) fun i => ?_).trans_eq (by ring)
        · rw [le_inv_mul_iff₀ e2, mul_one]; exact (norm_evalInfinitePlace_le w _).trans hc.1
        · rw [le_inv_mul_iff₀ e2, ← norm_mul, Function.comp, ← map_mul]; exact (norm_evalInfinitePlace_le w _).trans (h i).1.1
        · have := (norm_evalInfinitePlace_le w (b i)).trans (norm_le_pi_norm (fun i => arch (b i)) i)
          exact this.trans (by linarith)
    have k2 := fin_le (principalIdeleInv _ hD') (eventually_one (vecMulVec y b)) (eventually_unit (principalIdeleInv c c0)) (fun v => htAt_nonneg _) fun v => by
      obtain ⟨e1, e2⟩ := e (ev v)
      rw [e1, fin_eq_ev, ev_principalIdeleInv, ev_principalIdeleInv, map_natCast, map_natCast, norm_inv, norm_inv, mul_comm]
      refine htAt_one' ((one_le_inv₀ e2).2 (hc.2 v)) (one_le_inv v hD) (fun i => ?_) fun i => le_of_fits v hD (h i).2
      rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ e2, ← norm_mul, Function.comp, ← map_mul]
      exact (h i).1.2 v
    refine (mul_le_mul k1 k2 (finHt_nonneg _) ((zero_le_one.trans (one_le_htInf _)).trans k1)).trans_eq ?_
    rw [mul_mul_mul_comm, ← inorm_apply, show inorm (principalIdeleInv c c0) = 1 from inorm_diag _, mul_pow]
    ring

theorem one_le_ht {r : ℕ} (ξ : Mat r r E) : 1 ≤ ht ξ :=
  one_le_mul_of_one_le_of_one_le (one_le_htInf ξ) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => one_le_htAt round_ultra _)

theorem one_le_heights {r : ℕ} (ξ : ℕ → Mat r r E) (n : ℕ) : 1 ≤ hts ξ n := Finset.one_le_prod₀ fun _ _ => one_le_ht _

end GeneralLinearForms.Arcs
