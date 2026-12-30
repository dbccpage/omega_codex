import Mathlib
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.LarsenFirstOrderApproach
variable {E : Type} [NormedField E] {c : ℕ → E}
def TendstoFirstOrder (c : ℕ → E) (x : ℕ → E) (a b : E) : Prop := Tendsto (fun n => (x n - a) / c n) atTop (𝓝 b)
def IsNonvanishingNullSequence (c : ℕ → E) : Prop := (∀ n, c n ≠ 0) ∧ Tendsto c atTop (𝓝 0)
theorem TendstoFirstOrder.lim (hc : IsNonvanishingNullSequence c) {x a b} (h : TendstoFirstOrder c x a b) : Tendsto x atTop (𝓝 a) := by
  have := (Tendsto.mul h hc.2).add_const a
  simpa [div_mul_cancel₀ _ (hc.1 _)] using this
theorem TendstoFirstOrder.const (a : E) : TendstoFirstOrder c (fun _ => a) a 0 := by simp [TendstoFirstOrder]
theorem TendstoFirstOrder.add {x a b y a' b'} (h : TendstoFirstOrder c x a b) (h' : TendstoFirstOrder c y a' b') : TendstoFirstOrder c (fun n => x n + y n) (a + a') (b + b') :=
  (Tendsto.add h h').congr fun n => by ring
theorem TendstoFirstOrder.neg {x a b} (h : TendstoFirstOrder c x a b) : TendstoFirstOrder c (fun n => - x n) (-a) (-b) :=
  (Tendsto.neg h).congr fun n => by ring
theorem TendstoFirstOrder.mul (hc : IsNonvanishingNullSequence c) {x a b y a' b'} (h : TendstoFirstOrder c x a b) (h' : TendstoFirstOrder c y a' b') : TendstoFirstOrder c (fun n => x n * y n) (a * a') (a * b' + b * a') :=
  (((h.lim hc).mul h').add (Tendsto.mul_const a' h)).congr fun n => by ring
theorem TendstoFirstOrder.zero {x a b} (h : TendstoFirstOrder c x a b) (hx : ∀ n, x n = a) : b = 0 := by
  simp only [TendstoFirstOrder, hx, sub_self, zero_div] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem poly (hc : IsNonvanishingNullSequence c) {σ : Type} [Fintype σ] (x : ℕ → σ → E) (a Y : σ → E) (h : ∀ v, TendstoFirstOrder c (fun n => x n v) (a v) (Y v))
    (F : MvPolynomial σ E) : TendstoFirstOrder c (fun n => MvPolynomial.eval (x n) F) (MvPolynomial.eval a F) (∑ v, Y v * MvPolynomial.eval a (MvPolynomial.pderiv v F)) := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using TendstoFirstOrder.const r
  | add p q hp hq => simpa [mul_add, Finset.sum_add_distrib] using hp.add hq
  | mul_X p v hp =>
    have := hp.mul hc (h v)
    simp only [map_mul, MvPolynomial.eval_X]
    convert this using 1
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_eq_single v] <;> simp +contextual [Pi.single_apply, mul_comm, eq_comm]
    · exact Finset.sum_congr rfl fun _ _ => by ring

def FirstOrderLimitGraph (hc : IsNonvanishingNullSequence c) : Subring ((ℕ → E) × DualNumber E) where
  carrier := {z | TendstoFirstOrder c z.1 z.2.fst z.2.snd}
  zero_mem' := TendstoFirstOrder.const 0
  one_mem' := TendstoFirstOrder.const 1
  add_mem' := fun h h' => TendstoFirstOrder.add h h'
  neg_mem' := fun h => TendstoFirstOrder.neg h
  mul_mem' := fun {x y} h h' => by
    have := TendstoFirstOrder.mul hc h h'
    show TendstoFirstOrder c (fun n => x.1 n * y.1 n) (x.2 * y.2).fst (x.2 * y.2).snd
    simpa using this

theorem trace_zero (hc : IsNonvanishingNullSequence c) {n : ℕ} (x : ℕ → Matrix (Fin n) (Fin n) E) (Y : Matrix (Fin n) (Fin n) E)
    (h : ∀ a b, TendstoFirstOrder c (fun m => x m a b) ((1 : Matrix (Fin n) (Fin n) E) a b) (Y a b)) (hd : ∀ m, (x m).det = 1) : Y.trace = 0 := by
  let Z : Matrix (Fin n) (Fin n) (DualNumber E) := 1 + (DualNumber.eps : DualNumber E) • Y.map (algebraMap E _)
  let M : Matrix (Fin n) (Fin n) (FirstOrderLimitGraph hc) := Matrix.of fun a b => ⟨(fun m => x m a b, Z a b), by
    show TendstoFirstOrder c _ (Z a b).fst (Z a b).snd
    convert h a b using 1 <;> simp [Z, Matrix.one_apply, TrivSqZeroExt.algebraMap_eq_inl] <;> split_ifs <;> simp⟩
  have h0 : TendstoFirstOrder c M.det.1.1 M.det.1.2.fst M.det.1.2.snd := M.det.2
  have h1 : M.det.1.2 = Z.det := RingHom.map_det ((RingHom.snd _ _).comp (FirstOrderLimitGraph hc).subtype) M
  have h2 : ∀ m, M.det.1.1 m = (x m).det := fun m =>
    RingHom.map_det ((Pi.evalRingHom (fun _ : ℕ => E) m).comp ((RingHom.fst _ _).comp (FirstOrderLimitGraph hc).subtype)) M
  have h3 : Z.det = 1 + algebraMap E _ Y.trace * DualNumber.eps := by
    simp only [Z]
    rw [det_one_add_smul, pow_two, DualNumber.eps_mul_eps]
    simp [trace]
  rw [h1, h3] at h0
  have := h0.zero (fun m => by rw [h2, hd]; simp [TrivSqZeroExt.algebraMap_eq_inl])
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

section
variable [IsUltrametricDist E] {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem nmul (A B : Matrix (Fin n) (Fin n) E) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro a b
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
theorem ultra : IsUltrametricDist (Matrix (Fin n) (Fin n) E) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun A B => ?_
  rw [Matrix.norm_le_iff (by positivity)]
  intro a b
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_entry_le_entrywise_sup_norm A) (norm_entry_le_entrywise_sup_norm B))
theorem norm_one_add_pow_sub_one_sub_smul_le (Y : Matrix (Fin n) (Fin n) E) (h : ‖Y‖ ≤ 1) (k : ℕ) : ‖(1 + Y) ^ k - 1 - k • Y‖ ≤ ‖Y‖ * ‖Y‖ := by
  have := ultra (E := E) (n := n)
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    have e : (1 + Y) ^ (k + 1) - 1 - (k + 1) • Y = ((1 + Y) ^ k - 1 - k • Y) + (((1 + Y) ^ k - 1 - k • Y) * Y + k • (Y * Y)) := by
      rw [pow_succ, succ_nsmul, ← smul_mul_assoc]; noncomm_ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)))
    · exact (nmul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans ih)
    · exact (IsUltrametricDist.norm_nsmul_le _ _).trans (nmul _ _)
theorem pow_eq (g : Matrix (Fin n) (Fin n) E) (r : ℕ) (h : ‖g - 1‖ < ‖(r : E)‖) : ‖g ^ r - 1‖ = ‖(r : E)‖ * ‖g - 1‖ := by
  have := ultra (E := E) (n := n)
  have h1 := norm_one_add_pow_sub_one_sub_smul_le (g - 1) (h.le.trans (IsUltrametricDist.norm_natCast_le_one E r)) r
  rw [add_sub_cancel] at h1
  by_cases h0 : g = 1
  · simp [h0]
  have hp : 0 < ‖g - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have h2 : ‖r • (g - 1)‖ = ‖(r : E)‖ * ‖g - 1‖ := by rw [← norm_smul, Nat.cast_smul_eq_nsmul]
  have h3 : ‖g ^ r - 1 - r • (g - 1)‖ < ‖r • (g - 1)‖ := by rw [h2]; exact h1.trans_lt (mul_lt_mul_of_pos_right h hp)
  rw [← h2, ← sub_add_cancel (g ^ r - 1) (r • (g - 1)), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h3.ne, max_eq_right h3.le]
theorem pow_pow (g : Matrix (Fin n) (Fin n) E) (r : ℕ) (h : ‖g - 1‖ < ‖(r : E)‖) (m : ℕ) : ‖g ^ r ^ m - 1‖ = ‖(r : E)‖ ^ m * ‖g - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_eq, ih]; · ring
    rw [ih]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one E r))).trans_lt h
theorem bound (g : Matrix (Fin n) (Fin n) E) (r : ℕ) (hr : (r : E) ≠ 0) (h : ∀ a b, ‖(g - 1) a b‖ < ‖(r : E)‖) (m : ℕ) (a b) :
    ‖(g ^ r ^ m - 1) a b / (r : E) ^ m‖ ≤ 1 := by
  have hp := norm_pos_iff.2 hr
  have h' : ‖g - 1‖ < ‖(r : E)‖ := (Matrix.norm_lt_iff hp).2 h
  rw [norm_div, norm_pow, div_le_one (by positivity)]
  refine (norm_entry_le_entrywise_sup_norm _).trans ?_
  rw [pow_pow g r h']
  exact mul_le_of_le_one_right (by positivity) (h'.le.trans (IsUltrametricDist.norm_natCast_le_one E r))
theorem eq_one (g : Matrix (Fin n) (Fin n) E) (r : ℕ) (hr : (r : E) ≠ 0) (h : ∀ a b, ‖(g - 1) a b‖ < ‖(r : E)‖) (φ : ℕ → ℕ)
    (hl : ∀ a b, Tendsto (fun m => (g ^ r ^ φ m - 1) a b / (r : E) ^ φ m) atTop (𝓝 0)) : g = 1 := by
  have hp := norm_pos_iff.2 hr
  have h' : ‖g - 1‖ < ‖(r : E)‖ := (Matrix.norm_lt_iff hp).2 h
  by_contra h0
  have hq : 0 < ‖g - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  have : ∀ᶠ m in atTop, ∀ a b, ‖(g ^ r ^ φ m - 1) a b / (r : E) ^ φ m‖ < ‖g - 1‖ :=
    eventually_all.2 fun a => eventually_all.2 fun b => (hl a b).norm.eventually (gt_mem_nhds (by simpa using hq))
  obtain ⟨m, hm⟩ := this.exists
  refine (pow_pow g r h' (φ m)).not_lt ((Matrix.norm_lt_iff (by positivity)).2 fun a b => ?_)
  have := hm a b
  rwa [norm_div, norm_pow, div_lt_iff₀' (by positivity)] at this
end
end PadicSections.G.FunctionFieldLanglands.LarsenFirstOrderApproach
