import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.ScaleComparison
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FibreAction

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Set Filter Topology
open scoped ContDiff

variable {n : ℕ} {ι : Type} {r w ε : ι → ℝ} {x : Point n} {W W' : Forms n} {B : FormOperator n}

theorem Bdd.dil {U : ι → Forms n} (u : Bdd (dom n) w fun i => U i) (t) : Bdd (dom n) w fun i => dil t (U i) :=
  ((u.pull isOpen_dom (fun _ _ => ((zoom t).restrictScalars ℝ).contDiff.contDiffAt) fun _ h => h).clm
    ((stretch t).restrictScalars ℝ)).congr fun _ _ _ => dil_apply ..

theorem dil_cancel {t : ℝ} (h : t ≠ 0) (W : Forms n) : dil t⁻¹ (dil t W) = W := by simp [dil_dil, h]

structure Sums (U : ℕ → Forms n) (W : Forms n) : Prop where
  bdd : ∃ c, Summable c ∧ Bdd (dom n) c fun k => U k
  sum : ∀ x ∈ dom n, HasSum (U · x) (W x)

def series (U : ℕ → Forms n) : Forms n := Classical.epsilon (Sums U)

namespace Sums

variable {U V : ℕ → Forms n} (h : Sums U W)
include h

theorem unique (k : Sums U W') : W = W' := Forms.ext fun x hx => (h.sum x hx).unique (k.sum x hx)
theorem series : Sums U (series U) := Classical.epsilon_spec ⟨W, h⟩

theorem add (k : Sums V W') : Sums (fun j => U j + V j) (W + W') := by
  obtain ⟨c, s, b⟩ := h.bdd; obtain ⟨d, t, e⟩ := k.bdd
  refine ⟨⟨_, s.abs.add t.abs, (b.index id 1 fun j => ?_).add (e.index id 1 fun j => ?_)⟩, fun x hx => (h.sum x hx).add (k.sum x hx)⟩ <;>
    simp [abs_of_nonneg (add_nonneg (abs_nonneg (c j)) (abs_nonneg (d j)))]

theorem dil (t) : Sums (fun k => dil t (U k)) (dil t W) :=
  ⟨h.bdd.imp fun _ b => ⟨b.1, b.2.dil t⟩, fun x hx => by simpa only [dil_apply] using (stretch t).hasSum (h.sum (zoom t x) hx)⟩

theorem op (b : B ∈ diffOps n) : Sums (fun k => B (U k)) (B W) := by
  induction b using Algebra.adjoin_induction generalizing U W with
  | mem B m =>
    refine ⟨h.bdd.imp fun _ b => ⟨b.1, b.2.op (Algebra.subset_adjoin m)⟩, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ | ⟨A, rfl⟩ | ⟨e, X, rfl⟩ := m
    · exact (h.sum x hx).const_smul (k x)
    · exact A.hasSum (h.sum x hx)
    obtain ⟨c, s, b⟩ := h.bdd
    replace b := b.index (w' := fun a : Unit × ℕ => (1 : Unit → ℝ) a.1 * c a.2) Prod.snd 1 (by simp)
    have d (v) : HasSum (fun k => fderiv ℝ (U k) x v) (fderiv ℝ W x v) := by
      rw [EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_dom.mem_nhds hx) fun y hy => (h.sum y hy).tsum_eq.symm),
        (b.deriv_tsum s () hx).2]
      exact ((b.der v).summable s () hx).hasSum
    simp only [wd_apply hx]
    exact ((d _).sub ((d _).const_smul _)).const_smul _
  | algebraMap c => exact ⟨h.bdd.imp fun _ b => ⟨b.1, b.2.op (algebraMap_mem _ c)⟩, fun x hx => (h.sum x hx).const_smul c⟩
  | add _ _ _ _ a b => exact (a h).add (b h)
  | mul _ _ _ _ a b => exact a (b h)

theorem eq_zero (z : ∀ k, U k = 0) : W = 0 := Forms.ext fun x hx => (h.sum x hx).unique (by simp [z])

theorem value (hx : x ∈ dom n) : HasSum (fun k => value x (U k)) (value x W) := by
  simp only [value_eq]
  exact (wv (dyCovector false x) ∘ₗ wv (dyCovector true x)).toContinuousLinearMap.hasSum (h.sum x hx)

end Sums

theorem strong_series {U : ι × ℕ → Forms n} {c : ℕ → ℝ} (s : Summable c) (p : ∀ i, r i ≠ 0)
    (h : U ∈ strong n (fun a => r a.1) fun a => w a.1 * c a.2) :
    (∀ i, Sums (fun k => U (i, k)) (series fun k => U (i, k))) ∧ (fun i => series fun k => U (i, k)) ∈ strong n r w := by
  have t := h.1.tsum s
  have m (i) : Smooth fun x => ∑' k, dil (r i) (U (i, k)) x := t.base.smooth i
  have a (i) : Sums (fun k => dil (r i) (U (i, k))) (.of _ (m i)) :=
    ⟨⟨_, s.mul_left (w i), h.1.reindex (i, ·)⟩, fun x hx => by rw [Forms.of_apply hx]; exact (h.1.summable s i hx).hasSum⟩
  have b (i) : Sums (fun k => U (i, k)) (series fun k => U (i, k)) := by
    simpa only [dil_cancel (p i)] using ((a i).dil (r i)⁻¹).series
  have e (i x hx) := (((b i).dil (r i)).sum x hx).tsum_eq.symm
  exact ⟨b, t.congr e, h.2.imp fun C z i x hx l => (e i x hx).trans ((tsum_congr fun k => z (i, k) x hx l).trans tsum_zero)⟩

variable {U : ι → Forms n}

theorem strong_far (h : U ∈ strong n r w) (p : ∀ i, 0 < r i) : ∃ C, ∀ i, ∀ x ∈ dom n, yAt x = 0 → C < (r i)⁻¹ * rho x → U i x = 0 :=
  h.2.imp fun C s i x hx y l => by
    rw [← dil_cancel (p i).ne' (U i), dil_apply, s i (zoom _ x) hx (by simpa [y, rho_zoom (inv_pos.2 (p i)).le]), map_zero]

theorem strong_near (h : U ∈ strong n r w) (p : ∀ i, 0 < r i) (hx : x ∈ dom n) (T) :
    ∃ C ≥ 0, ∀ i, (r i)⁻¹ ≤ T → ‖value x (U i)‖ ≤ C * |w i| := by
  obtain ⟨C, c, l⟩ := h.1.base.le ((zoom · x) '' Icc 0 T) (isCompact_Icc.image (by simp only [zoom_apply]; fun_prop))
    (by rintro _ ⟨t, -, rfl⟩; exact hx)
  obtain ⟨D, d⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (f := fun (t : ℝ) (s : Finset (Idx n)) => (t : ℂ) ^ ∑ a ∈ s, isA a) (by fun_prop)
  let L := (wv (dyCovector false x) ∘ₗ wv (dyCovector true x)).toContinuousLinearMap
  refine ⟨‖L‖ * |D| * C, by positivity, fun i t => ?_⟩
  have m : (r i)⁻¹ ∈ Icc 0 T := ⟨(inv_pos.2 (p i)).le, t⟩
  rw [value_eq, ← dil_cancel (p i).ne' (U i), dil_apply, mul_assoc, mul_assoc]
  exact L.le_opNorm_of_le (norm_mul_le_of_le ((d _ m).trans (le_abs_self D)) (l i _ ⟨_, m, rfl⟩))

theorem strong_value (h : U ∈ strong n r w) (p : ∀ i, 0 < r i) (hx : x ∈ dom n) (y : yAt x = 0) (z : 0 < rho x) :
    ∃ C ≥ 0, ∀ i, ‖value x (U i)‖ ≤ C * |w i| := by
  obtain ⟨T, f⟩ := strong_far h p
  obtain ⟨C, c, l⟩ := strong_near h p hx (T / rho x)
  refine ⟨C, c, fun i => (le_or_gt _ _).elim (l i) fun g => ?_⟩
  rw [value_zero (f i x hx y ((div_lt_iff₀ z).1 g)), norm_zero]; positivity

def flatten : FormOperator n := .of (fun W x => discardDyTerms W (drop x))
  (fun W x hx => ContDiffAt.comp (g := discardDyTerms W) x ((discardDyTerms W).smooth (drop x) hx) (smooth_drop x hx)) (by simp) (by simp)

theorem flatten_apply (W : Forms n) (hx : x ∈ dom n) : flatten W x = discardDyTerms W (drop x) := FormOperator.of_apply hx

theorem discardDyTerms_level : discardDyTerms ∈ level n :=
  homog_mul (l := 0) (homog_mul (l := -1) (homog_mul (l := -2) (iY_mem_homog_neg_one _) (iY_mem_homog_neg_one _)) (dY_mem_homog_one _)) (dY_mem_homog_one _)

theorem iY_mem_ops (e) : iY e ∈ ops n := contractOp_timesG_mem e dualP_mem_invariants

theorem discardDyTerms_diffOps : discardDyTerms ∈ diffOps n := by
  have d (e) : wedgeDy e ∈ diffOps n := by
    unfold wedgeDy wedgeOp; exact sum_mem fun _ _ => mul_mem (mul_mem_diffOps _) (cliff_mem_diffOps _)
  exact mul_mem (mul_mem (ops_le (mul_mem (iY_mem_ops _) (iY_mem_ops _))) (d _)) (d _)

theorem iY_anticomm (e e') (V : Forms n) : iY e (iY e' V) = -iY e' (iY e V) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (ac_contractOp e e' _ _) V)

theorem dil_flatten {t : ℝ} (p : t ≠ 0) (W : Forms n) : dil t (flatten W) = flatten (dil t W) := Forms.ext fun x hx => by
  rw [dil_apply, flatten_apply _ hx, flatten_apply (x := zoom t x) _ hx, ← dil_level discardDyTerms_level p, dil_apply]
  congr 2; ext <;> simp [drop, timesG]; ring

variable [NeZero n]

theorem flatten_sub {b : ℂ} (h : b ≠ 0) (W : Forms n) : W - flatten W ∈ ideal n b 0 := by
  simpa using add_mem (sub_discardDyTerms W) (mem_of_vanishes (W := discardDyTerms W - flatten W) h fun x hx _ y => by simp [flatten_apply _ hx, drop_eq y])

omit [NeZero n] in
theorem discardDyTerms_count {s} (h : discardDyTerms W x s ≠ 0) : ∑ a ∈ s, isA a ≤ 2 * (n - 1) := by
  have a {e} {V : Forms n} (h : iY e V x s ≠ 0) : ∑ k : Fin n, (if idx e (.inr k) ∈ s then 1 else 0) < n := by
    obtain ⟨k, m⟩ : ∃ k, idx e (.inr k) ∉ s := by
      by_contra! m; exact h (by simp [iY, contractOp_apply, ExteriorFockSpace.contract_apply, m])
    exact (Finset.sum_lt_sum (g := fun _ => 1) (fun _ _ => by split_ifs <;> simp) ⟨k, by simp [m]⟩).trans_eq (by simp)
  have b := a (e := true) h
  have c := a (e := false) (V := -iY true (wedgeDy false (wedgeDy true W))) (by
    rwa [map_neg, ← iY_anticomm])
  rw [← Finset.univ_inter s, ← Finset.sum_ite_mem]
  simp only [Fintype.sum_sum_type, isA, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.one_apply, ite_self, Finset.sum_const_zero, idx] at *
  rw [zero_add, zero_add, two_mul]
  exact Nat.add_le_add (Nat.le_sub_one_of_lt c) (Nat.le_sub_one_of_lt b)

variable (h : Bdd (dom n) w fun i => dil (ε i) (U i)) {C : ℝ}
  (s : ∀ i, ∀ x ∈ dom n, yAt x = 0 → C < rho x → value x (dil (ε i) (U i)) = 0)
include h s

omit [NeZero n] in
theorem flatten_strong (p : ∀ i, 0 < ε i) : (fun i => flatten (U i)) ∈ strong n ε w := by
  refine ⟨((h.op discardDyTerms_diffOps).pull isOpen_dom smooth_drop fun _ m => m).congr fun i x hx => ?_, |C| + √n, fun i x hx l => ?_⟩ <;>
    simp only [dil_flatten (p i).ne', flatten_apply _ hx]
  exact iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ (s i (drop x) hx (yAt_drop hx) (by
    nlinarith [rho_le_drop hx, le_abs_self C, abs_nonneg C, norm_nonneg (yAt x), Real.sqrt_nonneg n])))

theorem flatten_weak (m : ∀ i, r i ∈ Ioc 0 1) (p : ∀ i, ε i ∈ Ioc 0 (r i)) (k : ℕ)
    (d : k = 0 ∨ ∀ i x s, discardDyTerms (U i) x s ≠ 0 → s.card + k ≤ 2 * (n - 1)) :
    (fun i => flatten (U i)) ∈ weak n r fun i => (ε i / r i) ^ k * w i := by
  have t (i) : ε i / r i ∈ Ioc 0 1 := ⟨div_pos (p i).1 (m i).1, (div_le_one (m i).1).2 (p i).2⟩
  have e (i) : dil (r i) (flatten (U i)) = dil (ε i / r i)⁻¹ (dil (ε i) (flatten (U i))) := by simp [dil_dil, (p i).1.ne']
  obtain ⟨D, z⟩ := (flatten_strong h s fun i => (p i).1).2
  refine ⟨?_, |D|, fun i => e i ▸ (z i).dil (one_le_inv_iff₀.2 (t i))⟩
  have c : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  have b := ((Bdd.param (r := fun i => ε i / r i) isOpen_dom
    (fun (z : ℝ × Point n) (s : Finset (Idx n)) => (z.1 : ℂ) ^ (2 * (n - 1) - k - ∑ a ∈ s, isA a)) (fun _ _ => by fun_prop)
    fun i => Ioc_subset_Icc_self (t i)).bilin (.mul ℝ _) (h.op discardDyTerms_diffOps)).scale fun i => (ε i / r i) ^ k
  refine (weak_dilate (C := C) b (fun i => Ioc_subset_Icc_self (m i)) t fun i x hx y l => ?_).congr fun i x hx => ?_
  · have : discardDyTerms (dil (ε i) (U i)) x = 0 := iY_eq_zero_of_eq_zero _ (iY_eq_zero_of_eq_zero _ (s i x hx y l))
    simp [this]
  dsimp only
  rw [e, dil_flatten (p i).1.ne', dil_flatten (inv_pos.2 (t i).1).ne', flatten_apply _ hx,
    ← dil_level discardDyTerms_level (inv_pos.2 (t i).1).ne', dil_apply]
  have t0 := Complex.ofReal_ne_zero.2 (t i).1.ne'
  generalize ε i / r i = t at t0
  generalize zoom t⁻¹ (drop x) = y
  ext s
  by_cases z : discardDyTerms (dil (ε i) (U i)) y s = 0
  · simp [stretch_apply, z]
  obtain ⟨j, l⟩ : ∃ j, 2 * (n - 1) = j + ∑ a ∈ s, isA a + k := by
    refine ⟨2 * (n - 1) - k - ∑ a ∈ s, isA a, ?_⟩
    have := discardDyTerms_count z
    rcases d with d | d; · omega
    rw [← dil_level discardDyTerms_level (p i).1.ne', dil_apply, stretch_apply] at z
    have := d i _ s (right_ne_zero_of_mul z)
    have : ∑ a ∈ s, isA a ≤ _ := Finset.sum_le_card_nsmul s isA 1 (by rintro ((a | a) | a | a) _ <;> simp [isA])
    rw [smul_eq_mul] at this; omega
  simp [stretch_apply, l, pow_add]; field_simp

end FormsAsCovers.Infinity.Thom
