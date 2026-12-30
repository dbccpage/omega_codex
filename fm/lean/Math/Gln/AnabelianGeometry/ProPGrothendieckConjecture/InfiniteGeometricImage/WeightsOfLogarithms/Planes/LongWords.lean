import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable (K : Type) {A S : Type} [Field K] [Ring A] [Algebra K A] (M : S → A)
def longWordSpan (n : ℕ) : Submodule K A := .span K {a | ∃ w : List S, n ≤ w.length ∧ a = (w.map M).prod}
variable {K M} {n m r : ℕ} {T : A}
theorem t4_w {w : List S} (h : n ≤ w.length) : (w.map M).prod ∈ longWordSpan K M n := Submodule.subset_span ⟨w, h, rfl⟩
theorem t4_w1 (k : S) : M k ∈ longWordSpan K M 1 := by simpa using t4_w (K := K) (M := M) (w := [k]) le_rfl
theorem longWordSpan_antitone (h : n ≤ m) : longWordSpan K M m ≤ longWordSpan K M n := Submodule.span_mono fun _ ⟨w, a, b⟩ => ⟨w, h.trans a, b⟩
theorem t4_mu {a b} (u : a ∈ longWordSpan K M n) (v : b ∈ longWordSpan K M m) : a * b ∈ longWordSpan K M (n + m) := by
  refine (show longWordSpan K M n * longWordSpan K M m ≤ _ from ?_) (Submodule.mul_mem_mul u v)
  rw [longWordSpan, longWordSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, a, rfl⟩, _, ⟨w', b, rfl⟩, rfl⟩
  simpa using t4_w (K := K) (M := M) (w := w ++ w') (n := n + m) (by simp; omega)
theorem t4_bot (h : ∀ w : List S, w.length = r → (w.map M).prod = 0) : longWordSpan K M r = ⊥ := Submodule.span_eq_bot.2 (by
  rintro _ ⟨w, a, rfl⟩
  rw [← w.take_append_drop r, List.map_append, List.prod_append, h _ (by simpa using a), zero_mul])
theorem commutator_sub_nsmul_mem_longWordSpan_succ (h : ∀ k, M k * T - T * M k - M k ∈ longWordSpan K M 2) {X} (x : X ∈ longWordSpan K M n) : X * T - T * X - n • X ∈ longWordSpan K M (n + 1) := by
  have w : ∀ w : List S, (w.map M).prod * T - T * (w.map M).prod - w.length • (w.map M).prod ∈ longWordSpan K M (w.length + 1) := fun w => by
    induction w with
    | nil => simp
    | cons k w i =>
      refine Set.mem_of_eq_of_mem ?_ (add_mem (longWordSpan_antitone (n := w.length + 1 + 1) (by omega) (t4_mu (h k) (t4_w (w := w) le_rfl))) (longWordSpan_antitone (n := w.length + 1 + 1) (by omega) (t4_mu (t4_w1 k) i)))
      rw [List.map_cons, List.prod_cons, List.length_cons, add_smul, one_smul]
      noncomm_ring
  refine (Submodule.span_le (p := (longWordSpan K M (n + 1)).comap (LinearMap.mulRight K T - LinearMap.mulLeft K T - n • LinearMap.id))).2 ?_ x
  rintro _ ⟨v, a, rfl⟩
  obtain rfl | l := a.eq_or_lt
  · exact w v
  have := sub_mem (add_mem (longWordSpan_antitone (by omega) (w v)) (nsmul_mem (t4_w l) v.length)) (nsmul_mem (t4_w l) n)
  rwa [sub_add_cancel] at this
theorem t4_one {F : Type} [Field F] [CharZero F] [Algebra F K] [Algebra F A] [IsScalarTower F K A] (h : ∀ k, M k * T - T * M k - M k ∈ longWordSpan K M 2) (b : longWordSpan K M r = ⊥) {u : Submodule F A} (s : ∀ X ∈ u, X * T - T * X ∈ u) {k} (m : M k ∈ u) :
    ∃ N ∈ u, N * T - T * N = N ∧ N - M k ∈ longWordSpan K M 2 := by
  have (j : ℕ) : ∃ N ∈ u, N * T - T * N - N ∈ longWordSpan K M (j + 2) ∧ N - M k ∈ longWordSpan K M 2 := by
    induction j with
    | zero => exact ⟨_, m, h k, by simp⟩
    | succ j i =>
      obtain ⟨N, a, c, d⟩ := i
      have j0 : (j + 1 : F) ≠ 0 := Nat.cast_add_one_ne_zero j
      refine ⟨N - (j + 1 : F)⁻¹ • (N * T - T * N - N), sub_mem a (u.smul_mem _ (sub_mem (s N a) a)), ?_, by rw [sub_right_comm]; exact sub_mem d (Submodule.smul_of_tower_mem _ _ (longWordSpan_antitone (by omega) c))⟩
      convert Submodule.smul_of_tower_mem _ (-(j + 1 : F)⁻¹) (commutator_sub_nsmul_mem_longWordSpan_succ h c) using 1
      generalize e : N * T - T * N - N = Y
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← Nat.cast_smul_eq_nsmul F, eq_add_of_sub_eq (eq_add_of_sub_eq e)]
      push_cast
      match_scalars <;> field_simp <;> ring
  exact (this r).imp fun N a => ⟨a.1, sub_eq_zero.1 (b.le (longWordSpan_antitone (by omega) a.2.1)), a.2.2⟩
theorem t4_kill (b : longWordSpan K M r = ⊥) (I : Ideal A) (h : ∀ k, ∃ N ∈ I, N - M k ∈ longWordSpan K M 2) (k) : M k ∈ I := by
  have (n : ℕ) (i : longWordSpan K M (n + 2) ≤ I.restrictScalars K) : longWordSpan K M (n + 1) ≤ I.restrictScalars K := Submodule.span_le.2 (by
    rintro _ ⟨w, a, rfl⟩
    obtain ⟨w, k, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left (by rintro rfl; simp at a)
    obtain ⟨N, u, v⟩ := h k
    have := sub_mem (I.mul_mem_left (w.map M).prod u) (show _ ∈ I from i (t4_mu (t4_w (w := w) (by simpa using a)) v))
    rw [mul_sub, sub_sub_cancel] at this
    simpa using this)
  exact Nat.decreasingInduction (motive := fun n _ => longWordSpan K M (n + 1) ≤ I.restrictScalars K) (fun n _ => this n) ((longWordSpan_antitone r.le_succ).trans (b.le.trans bot_le)) r.zero_le (t4_w1 k)
theorem t4_fix {ν : A} (z : ν ^ m = 0) (I : Ideal A) (h : ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : K) • ν ^ (i + 1) ∈ I) : ν ∈ I := by
  have w (n) : ν ^ n ∈ longWordSpan K (fun _ : Unit => ν) n := by simpa using t4_w (K := K) (M := fun _ : Unit => ν) (w := .replicate n ()) (n := n) (by simp)
  refine t4_kill (K := K) (M := fun _ : Unit => ν) (t4_bot (r := m) fun w e => by simp [e, z]) I (fun _ => ⟨_, h, ?_⟩) ()
  cases m with
  | zero => rw [← mul_one ν, ← pow_zero ν, z]; simp
  | succ m => simpa [Finset.sum_range_succ'] using sum_mem fun i _ => Submodule.smul_mem _ _ (longWordSpan_antitone (by omega) (w (i + 1 + 1)))
end
theorem t4_log {K A : Type} [NormedField K] [CharZero K] [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul K A] {p : ℕ} (p0 : p ≠ 0) (p1 : ‖(p : K)‖ < 1) {u : A} {m : ℕ} (z : (u - 1) ^ m = 0) :
    Tendsto (fun n : ℕ => ((p : K) ^ n)⁻¹ • (u ^ p ^ n - 1)) atTop (𝓝 (∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : K) • (u - 1) ^ (i + 1))) := by
  have e (i : ℕ) : (descPochhammer K i).eval (-1) = (-1) ^ i * i.factorial := by
    induction i with
    | zero => simp
    | succ i h => rw [descPochhammer_succ_eval, h, Nat.factorial_succ]; push_cast; ring
  refine (tendsto_finsetSum _ fun i _ => Tendsto.smul_const (f := fun n : ℕ => ((p : K) ^ n)⁻¹ * ((p ^ n).choose (i + 1) : ℕ)) ?_ _).congr fun n => ?_
  · have t := ((((descPochhammer K i).comp (Polynomial.X - 1)).continuous.tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1)).div_const ((i + 1).factorial : K)
    rw [Polynomial.eval_comp, show Polynomial.eval 0 (Polynomial.X - 1) = (-1 : K) by simp, e, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 i.factorial_ne_zero), Nat.cast_succ] at t
    refine t.congr fun k => ?_
    rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_pow, mul_div_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 p0)), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rfl
  generalize p ^ n = N
  simp only [mul_smul, ← Finset.smul_sum]
  congr 1
  conv_rhs => rw [← sub_add_cancel u 1, (Commute.one_right _).add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_subset (Finset.range_mono (Nat.le_add_right m N)), Finset.sum_subset (Finset.range_mono (Nat.le_add_left N m))]
  · exact fun i _ l => by rw [Nat.choose_eq_zero_of_lt (by simp at l; omega), zero_smul]
  · exact fun i _ l => by rw [pow_eq_zero_of_le (by simp at l; omega) z, smul_zero]
theorem commutator_mem_of_conj_mem_of_tendsto {K A : Type} [NontriviallyNormedField K] [CompleteSpace K] [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul K A] [T2Space A] [FiniteDimensional K A] {c : ℕ → K} (c0 : ∀ n, c n ≠ 0) (c1 : Tendsto c atTop (𝓝 0))
    {u v : ℕ → A} {T T' B : A} (i : ∀ n, u n * v n = 1) (a : Tendsto (fun n => (c n)⁻¹ • (u n - 1)) atTop (𝓝 T)) (b : Tendsto (fun n => (c n)⁻¹ • (v n - 1)) atTop (𝓝 T')) (S : Submodule K A) (s : B ∈ S) (w : ∀ n, u n * B * v n ∈ S) : B * T - T * B ∈ S := by
  have : Tendsto v atTop (𝓝 1) := by simpa [c0] using (c1.smul b).add_const 1
  rw [← neg_mem_iff, neg_sub, ← mul_one (_ - _)]
  refine S.closed_of_finiteDimensional.mem_of_tendsto (((a.mul_const B).sub (a.const_mul B)).mul this) (.of_forall fun n => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, show ∀ u v : A, ((u - 1) * B - B * (u - 1)) * v = u * B * v - B * (u * v) from fun u v => by noncomm_ring, i, mul_one]
  exact S.smul_mem _ (sub_mem (w n) s)
variable {K : Type} [Field K] {h : ℕ} {T N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
def muBilinForm (R : Type) [CommRing R] (h : ℕ) : LinearMap.BilinForm R (Fin h ⊕ Fin h → R) := LinearMap.mk₂ R mu (fun _ _ _ => by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  (fun _ _ _ => by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring) (fun _ _ _ => by simp only [mu, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring)
  fun _ _ _ => by simp only [mu, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
theorem exists_muBilinForm_eq_dual (f : Dual K (Fin h ⊕ Fin h → K)) : ∃ y, ∀ u, muBilinForm K h u y = f u := ⟨Sum.elim (fun i => -f (Pi.single (.inr i) 1)) fun i => f (Pi.single (.inl i) 1), fun u => by
  rw [LinearMap.pi_apply_eq_sum_univ f u, Fintype.sum_sum_type, ← Finset.sum_add_distrib, muBilinForm, LinearMap.mk₂_apply, mu]
  exact Finset.sum_congr (M := K) rfl fun i _ => by simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_neg, sub_neg_eq_add]; congr <;> ext <;> simp [Pi.single_apply, eq_comm]⟩
theorem eq_zero_of_forall_muBilinForm_eq_zero {y} (z : ∀ u, muBilinForm K h u y = 0) : y = 0 := funext fun i => by
  rcases i with i | i
  · simpa [muBilinForm, mu, Pi.single_apply] using z (Pi.single (.inr i) 1)
  · simpa [muBilinForm, mu, Pi.single_apply] using z (Pi.single (.inl i) 1)
theorem t4_as (u v) : muBilinForm K h u v = -muBilinForm K h v u := by
  simp only [muBilinForm, LinearMap.mk₂_apply, mu, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
variable (t : ∀ u v, muBilinForm K h (T *ᵥ u) v + muBilinForm K h u (T *ᵥ v) = muBilinForm K h u v) (s : ∀ u v, muBilinForm K h (N *ᵥ u) v + muBilinForm K h u (N *ᵥ v) = 0) (c : N * T - T * N = N)
include t in
theorem exists_genEigenvector_form_ne_zero {β γ : K} (e : β + γ = 1) {u y} {m : ℕ} (z : (T - β • 1) ^ m *ᵥ u = 0) (W : Submodule K (Fin h ⊕ Fin h → K)) (w : ∀ y ∈ W, T *ᵥ y ∈ W) (a : y ∈ W) (n : muBilinForm K h u y ≠ 0) :
    ∃ y ∈ W, ∃ n : ℕ, (T - γ • 1) ^ n *ᵥ y = 0 ∧ muBilinForm K h u y ≠ 0 := by
  have ad (n : ℕ) (u y) : muBilinForm K h u ((T - γ • 1) ^ n *ᵥ y) = (-1) ^ n * muBilinForm K h ((T - β • 1) ^ n *ᵥ u) y := by
    induction n generalizing u with
    | zero => simp
    | succ n i =>
      rw [pow_succ', pow_succ (T - β • 1), ← mulVec_mulVec, ← mulVec_mulVec, pow_succ, mul_neg_one, neg_mul, ← i]
      simp only [sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination t u ((T - γ • 1) ^ n *ᵥ y) - muBilinForm K h u ((T - γ • 1) ^ n *ᵥ y) * e
  let f : End K W := (toLin' (T - γ • 1)).restrict fun y a => by simpa [sub_mulVec, smul_mulVec] using sub_mem (w y a) (W.smul_mem γ a)
  have fp (n : ℕ) (y : W) : ((f ^ n) y).1 = (T - γ • 1) ^ n *ᵥ y := by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← i]; rfl
  obtain ⟨k, k1, k2⟩ := (f.eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop m)).exists
  obtain ⟨y1, b1, _, ⟨y2, rfl⟩, q⟩ := Submodule.mem_sup.1 (k1.sup_eq_top.ge (Submodule.mem_top (x := ⟨y, a⟩)))
  refine ⟨y1, y1.2, k, (fp k y1).symm.trans (congrArg Subtype.val b1), fun o => n ?_⟩
  rw [show y = y1 + _ from (congrArg Subtype.val q).symm, map_add, o, fp, ad, ← pow_sub_mul_pow (T - β • 1) k2, ← mulVec_mulVec, z]
  simp
include c in
theorem t4_cm (β : K) (m : ℕ) : (T - β • 1) ^ m * N = N * (T - (β + 1) • 1) ^ m := by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ', mul_assoc, i, pow_succ', ← mul_assoc, ← mul_assoc, sub_mul, mul_sub, eq_add_of_sub_eq c]; simp only [add_smul, mul_add, one_smul, mul_one, smul_mul_assoc, mul_smul_comm, one_mul]; congr 1; abel
include t s c
theorem t4_two {l} {m : ℕ} (z : (T - (2 : K) • 1) ^ m *ᵥ l = 0) (n : N *ᵥ l ≠ 0) : ∃ (v : _) (m : ℕ), (T - (0 : K) • 1) ^ m *ᵥ v = 0 ∧ N *ᵥ v ≠ 0 := by
  obtain ⟨y, o⟩ := not_forall.1 (mt eq_zero_of_forall_muBilinForm_eq_zero n)
  obtain ⟨v, -, k, a, b⟩ := exists_genEigenvector_form_ne_zero t (β := 1) (γ := 0) (add_zero _) (u := N *ᵥ l) (y := y) (m := m) (by rw [mulVec_mulVec, t4_cm c, ← mulVec_mulVec, one_add_one_eq_two, z, mulVec_zero]) ⊤ (fun _ _ => trivial) trivial (by rwa [t4_as, neg_ne_zero])
  exact ⟨v, k, a, fun q => b (by simpa [q] using s l v)⟩
theorem t4_sec {a} {m : ℕ} (z : (T - (0 : K) • 1) ^ m *ᵥ a = 0) (n : ∀ u, N *ᵥ u ≠ a) : ∃ (y : _) (m : ℕ), (T - (1 : K) • 1) ^ m *ᵥ y = 0 ∧ (∀ j : ℕ, N *ᵥ (T - (1 : K) • 1) ^ j *ᵥ y = 0) ∧ mu a y ≠ 0 := by
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := (toLin' N).range) (x := a) (fun ⟨u, e⟩ => n u e) inferInstance
  obtain ⟨y, o⟩ := exists_muBilinForm_eq_dual f
  obtain ⟨v, w, k, a, b⟩ := exists_genEigenvector_form_ne_zero t (zero_add 1) z (toLin' N).ker (fun y (a : N *ᵥ y = 0) => show N *ᵥ _ = 0 by rw [mulVec_mulVec, eq_add_of_sub_eq c, add_mulVec, ← mulVec_mulVec, a, mulVec_zero, add_zero])
    (y := y) (eq_zero_of_forall_muBilinForm_eq_zero fun u => by simpa [o, show f (N *ᵥ u) = 0 from f2.le ⟨_, ⟨u, rfl⟩, rfl⟩] using s u y) (o _ ▸ f1)
  exact ⟨v, k, a, fun j => by rw [mulVec_mulVec, ← zero_add (1 : K), ← t4_cm c, ← mulVec_mulVec, show N *ᵥ v = 0 from w, mulVec_zero], b⟩
omit t s in
theorem t4_top {v} {m : ℕ} (z : (T - (0 : K) • 1) ^ m *ᵥ v = 0) (n : N *ᵥ v ≠ 0) : ∃ j : ℕ, N *ᵥ T ^ j *ᵥ v ≠ 0 ∧ ∀ i : ℕ, N *ᵥ (T - (0 : K) • 1) ^ (i + 1) *ᵥ T ^ j *ᵥ v = 0 := by
  simp only [zero_smul, sub_zero] at z ⊢
  obtain ⟨j, a, b⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun j => N *ᵥ T ^ j *ᵥ v = 0) (by simpa using n) ⟨m, by rw [z, mulVec_zero]⟩
  refine ⟨j, a, fun i => ?_⟩
  have := t4_cm c (-1) i
  rw [neg_add_cancel, zero_smul, sub_zero] at this
  rw [mulVec_mulVec v, pow_succ, mul_assoc, ← pow_succ', mulVec_mulVec, ← mul_assoc, ← this, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, b, mulVec_zero]
end ProPGrothendieck.SO.F
