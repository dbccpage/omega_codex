import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.GaugeEstimate
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.KirillovFiniteCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.SiegelSetDecayProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Proofs₂.RoundPart1

section
variable {R : Type} [CommRing R] {n i : ℕ}
theorem uni_add (x y : Blk n i → R) : (uni (x + y) : GL (Fin n) R) = uni x * uni y := Units.ext (by
  have : blk (x + y) = blk x + blk y := Matrix.ext fun a b => by simp only [blk, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  simp [uni, this, add_mul, mul_add, blk_mul, add_assoc])
theorem uni_map {R' : Type} [CommRing R'] (f : R →+* R') (x : Blk n i → R) :
    GeneralLinearGroup.map f (uni x) = uni (f ∘ x) := Units.ext (Matrix.ext fun a b => by
  simp only [uni, blk, GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]; split_ifs <;> simp)
theorem unipotent_mul_diagonal (t : Fin n → Rˣ) (x : Blk n i → R) :
    uni x * dg t = dg t * uni fun p => (((t p.1.1)⁻¹ * t p.1.2 : Rˣ) : R) * x p := Units.ext (by
  simp only [uni, Units.val_mul, add_mul, mul_add, one_mul, mul_one, add_right_inj]
  refine Matrix.ext fun a b => ?_
  simp only [dg, diagonal_mul, mul_diagonal, blk, Matrix.of_apply]
  split_ifs <;> simp [← mul_assoc, mul_comm (x _)])
theorem conj_unipotent_val_sub_one_and_inv (κ : GL (Fin n) R) (x : Blk n i → R) : (κ⁻¹ * uni x * κ).val - 1 = κ.inv * blk x * κ.val ∧
    (κ⁻¹ * uni x * κ).inv = 1 - κ.inv * blk x * κ.val :=
  ⟨by rw [sub_eq_iff_eq_add', ← κ.inv_val, ← add_mul, ← mul_one_add]; rfl, by
    rw [← κ.inv_val, ← sub_mul, ← mul_one_sub, mul_assoc]; rfl⟩
end

theorem gap {m : ℕ} (x : Fin (m + 2) → ℝ) {c : ℝ} (h : ∀ i j, i ≤ j → x j ≤ x i + c) (j) : ∃ i : Fin (m + 1),
    (m + 2 : ℕ) * (x j - 2 * c) - ∑ i, x i ≤ (m + 2 : ℕ) * ((m + 1 : ℕ) * (x i.castSucc - x i.succ)) := by
  have x4 := Finset.card_nsmul_le_sum Finset.univ x (x (.last _) - c) fun i _ => sub_le_iff_le_add.2 (h i _ i.le_last)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i : Fin (m + 1) => x i.castSucc - x i.succ
  have x5 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hi i
  have x6 := (Fin.sum_univ_succ x).symm.trans (Fin.sum_univ_castSucc x)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib] at x4 x5
  exact ⟨i, by nlinarith [h 0 j j.zero_le, Nat.cast_nonneg (α := ℝ) (m + 2)]⟩
variable {k : Type} [Field k] [NumberField k] {n i : ℕ}
theorem logNorm_prod_eq_sum₂ (L : IdeleLogNormProperties k) (x : Fin n → ℝ) (s : Finset (Fin n)) : ln (∏ i ∈ s, zr k (x i)) = ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => have := L.mul 1 1; simpa using this
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, L.mul, ih, (L.zr _).1]
theorem avg_smul [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (V : AdelicAverageProperties k ι) {F : (ι → Ad k) → ℂ} (c : Continuous F) (p : Per F) {N : ℕ}
    (N0 : N ≠ 0) : avg (fun y => F (N • y)) = avg F := by
  rw [← V.lin _ (GeneralLinearGroup.scalar _ (.mk0 (N : k) (Nat.cast_ne_zero.2 N0))) c p]
  refine congrArg avg (funext fun y => congrArg F (funext fun p => ?_))
  show _ = ((diagonal fun _ => (N : k)).map (algebraMap k (Ad k)) *ᵥ y) p
  rw [diagonal_map (map_zero _), mulVec_diagonal, map_natCast, Pi.smul_apply, nsmul_eq_mul]
theorem dif [AdeleTopologyProperties k] (V : AdelicAverageProperties k (Blk n i)) {w : AdelicBoundedContinuous k n} (iv : ∀ γ g, w (rat γ * g) = w g) {g} (cu : avg (fun y : Blk n i → Ad k =>
    w (uni y * g)) = 0) {N : ℕ} (N0 : N ≠ 0) (P : ℕ) : ∀ j : ℕ, Continuous (fun y : Blk n i → Ad k =>
      ((RightTranslationOperator₂ (g⁻¹ * uni (N • y) * g) - 1) ^ P) w (uni (j • N • y) * g)) ∧ avg (fun y : Blk n i → Ad k =>
      ((RightTranslationOperator₂ (g⁻¹ * uni (N • y) * g) - 1) ^ P) w (uni (j • N • y) * g)) = if j = 0 then (-1) ^ P * w g else 0 := by
  have cf : Continuous fun y : Blk n i → Ad k => w (uni y * g) := w.continuous.comp' (cont_uni.mul_const g)
  induction P with
  | zero =>
    refine fun j => ⟨cf.comp' ((continuous_nsmul j).comp' (continuous_nsmul N)), ?_⟩
    split_ifs with e
    · have := V.prob
      simp [e, show (uni (0 : Blk n i → Ad k) : G k n) = 1 from left_eq_mul.1 (by rw [← uni_add 0, add_zero]), avg]
    · rw [← cu, ← avg_smul V cf (fun ξ y => by
          show w (uni _ * g) = w (uni y * g)
          rw [uni_add, mul_assoc, show uni (ra ξ) = rat (uni ξ) from (uni_map _ _).symm, iv]) (mul_ne_zero e N0)]
      simp only [mul_smul, pow_zero, ContinuousLinearMap.one_apply]
  | succ P ih =>
    intro j
    have : ∀ (F : AdelicBoundedContinuous k n) (y : Blk n i → Ad k), (RightTranslationOperator₂ (g⁻¹ * uni y * g) - 1) F (uni (j • y) * g) =
        F (uni ((j + 1) • y) * g) - F (uni (j • y) * g) := fun F y =>
      congrArg (F · - _) (show uni (j • y) * g * _ = _ by rw [succ_nsmul, uni_add]; group)
    simp only [pow_succ' (RightTranslationOperator₂ _ - 1), ContinuousLinearMap.mul_apply, this]
    refine ⟨(ih _).1.sub (ih _).1, (integral_sub (V.int _ (ih _).1) (V.int _ (ih _).1)).trans
      ((congrArg₂ (· - ·) (ih _).2 (ih _).2).trans ?_)⟩
    by_cases e : j = 0 <;> simp [e, pow_succ]
theorem pw (C : AdelicGLComponentProperties k n) {w : AdelicBoundedContinuous k n} {z : G k n} (fx : RightTranslationOperator₂ ((jE (glInfiniteComponent z))⁻¹ * z) w = w) (Q : ℕ) :
    ((RightTranslationOperator₂ z - 1) ^ Q) w = ((RightTranslationOperator₂ (jE (glInfiniteComponent z)) - 1) ^ Q) w := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    have := sub_one_pow_apply_of_intertwines (L := RightTranslationOperator₂ ((jE (glInfiniteComponent z))⁻¹ * z)) (P := RightTranslationOperator₂ (jE (glInfiniteComponent z))) (Q := RightTranslationOperator₂ (jE (glInfiniteComponent z))) ((RtH.map_mul _ _).symm.trans
      ((congrArg RtH (comm C (by rw [map_mul, map_inv, (C.jE _).1, inv_mul_cancel]) _)).trans (RtH.map_mul _ _))) Q w
    rw [fx] at this
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih]
    generalize ((RightTranslationOperator₂ (jE (glInfiniteComponent z)) - 1) ^ Q) w = F at this
    refine BoundedContinuousFunction.ext fun g => congrArg (· - F g) ?_
    exact (congrArg F (show g * z = g * jE (glInfiniteComponent z) * _ by group)).trans (DFunLike.congr_fun this _).symm
theorem cont3 (z : Ad k) (a b c d) : Continuous fun g : G k n => z * ((g⁻¹).val a b * g.val c d) :=
  continuous_const.fun_mul ((Units.continuous_coe_inv.matrix_elem a b).fun_mul (cont_el c d))
theorem bE (C : AdelicGLComponentProperties k n) {K : Set (G k n)} (cK : IsCompact K) : ∃ E, 0 ≤ E ∧ ∀ κ ∈ K, ‖(glInfiniteComponent κ).inv‖ * ‖(glInfiniteComponent κ).val‖ ≤ E := by
  have : Continuous fun y : (Matrix (Fin n) (Fin n) (EE k))ˣ => ‖(y⁻¹).val‖ * ‖y.val‖ :=
    (continuous_norm.comp' Units.continuous_coe_inv).fun_mul (continuous_norm.comp' Units.continuous_val)
  obtain ⟨E, hE⟩ := (cK.image C.cont.1).exists_bound_of_continuousOn this.continuousOn
  exact ⟨|E|, abs_nonneg E, fun κ h => (le_abs_self _).trans ((hE _ ⟨κ, h, rfl⟩).trans (le_abs_self E))⟩
theorem low (A : AdeleComponentProperties k) (L : IdeleLogNormProperties k) (hx : St_box) {K : Set (G k n)} (cK : IsCompact K) : ∃ β : ℝ, ∀ (g : G k n) γ (x : Fin n → ℝ)
    (ξ : NonzeroVector k n), (dg fun i => zr k (x i))⁻¹ * (rat γ * g) ∈ K → (∀ i, (g.inv *ᵥ ra ξ.1) i ∈ box 1) → ∃ j, β ≤ x j := by
  obtain ⟨b, hb⟩ := bnd A L (isCompact_iUnion fun i => (cK.prod (isCompact_univ_pi fun _ : Fin n => hx k 1)).image (cont_mv i))
  refine ⟨ln b, fun g γ x ξ κ1 hξ => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show γ.val *ᵥ ξ.1 ≠ 0 from fun e =>
    ξ.2 (mulVec_injective_of_isUnit γ.isUnit (e.trans (mulVec_zero _).symm)))
  have := hb _ (Set.mem_iUnion.2 ⟨j, (_, g.inv *ᵥ ra ξ.1), ⟨κ1, fun i _ => hξ i⟩, rfl⟩)
  dsimp only at this
  rw [mulVec_mulVec, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, g.val_inv, mul_one, ← mulVec_mulVec,
    show ((dg fun i => zr k (x i))⁻¹).val = diagonal fun i => ((zr k (x i))⁻¹).val from rfl, mulVec_diagonal,
    show ((rat γ).val *ᵥ ra ξ.1) j = _ from (RingHom.map_mulVec _ _ _ j).symm, ← mul_assoc, ← Units.val_mul] at this
  have := ln_le L hj this
  rw [L.mul, ln_inv L, (L.zr _).1] at this
  exact ⟨j, by linarith⟩
theorem fix (A : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {K : Set (G k n)} (cK : IsCompact K) (M : (Ad k)ˣ) : ∃ N : ℕ, N ≠ 0 ∧ ∀ κ ∈ K, ∀ i,
    ∀ y : Blk n i → Ad k, (∀ v p, ‖pv v (y p)‖ ≤ ‖pv v N‖) → Near Set.univ 0 M ((jE (glInfiniteComponent (κ⁻¹ * uni y * κ)))⁻¹ * (κ⁻¹ * uni y * κ)) := by
  obtain ⟨N, N0, hN⟩ := den A (isCompact_iUnion fun q : Bool × (Fin n × Fin n) × Fin n × Fin n => cK.image
    (cont3 (bif q.1 then M else 1)⁻¹.val q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2))
  refine ⟨N, N0, fun κ κ1 i y hy => ?_⟩
  have sy : ∀ v (e : Bool), mb ((gv v κ).inv * blk (pv v ∘ y) * (gv v κ).val) ‖pv v (bif e then M else 1).val‖ := fun v e a b => by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun r _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun s _ => ?_
    have := hN _ (Set.mem_iUnion.2 ⟨(e, (a, s), r, b), κ, κ1, rfl⟩) v
    dsimp only at this
    rw [mul_left_comm, map_mul, map_units_inv, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2
      ((Units.isUnit _).map _).ne_zero), map_mul, map_mul, norm_mul] at this
    rw [mul_right_comm, mul_comm, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) this
    simp only [blk, Matrix.of_apply]
    split_ifs
    exacts [hy _ _, by simp]
  refine ⟨by rw [map_mul, map_inv, (C.jE _).1, inv_mul_cancel]; simp, fun _ e => (e trivial).elim, fun v => ?_⟩
  have o := (sy v false).mono (show _ ≤ 1 by simp)
  rw [map_mul, map_inv, (C.jE _).2, inv_one, one_mul, map_mul, map_mul, map_inv, show gv v (uni y) = _ from uni_map _ _, C.ko,
    (conj_unipotent_val_sub_one_and_inv _ _).2, sub_eq_iff_eq_add.1 (conj_unipotent_val_sub_one_and_inv (gv v κ) _).1, add_sub_cancel_right, sub_eq_add_neg]
  exact ⟨fun a b => ⟨o.add matrixBound_one_one a b, matrixBound_one_one.add o.neg a b⟩, sy v true⟩

theorem main : St_bas → St_box → St_cmp → St_sa → AllIdeleLogNormProperties → St_avg → St_mat → ReductionTheoryDef3 → AllRightTranslationProperties → SiegelSetReduction → CuspidalFunctionDecay := by
  intro hb hx hc hs hl ha hm ho _ hsie k _ _ _ n w M N n1 cu sm lev
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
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
  refine ⟨pN P w * (E * (m + 2 : ℕ) * N₀ * |R| * Real.exp (2 * c / Module.finrank ℚ k)) ^ P *
    Real.exp (N * (B - (m + 2 : ℕ) * (b - 2 * c))), fun g ⟨ξ, hξ⟩ => ?_⟩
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

end GeneralLinearForms.Proofs₂.SiegelSetDecayProof
