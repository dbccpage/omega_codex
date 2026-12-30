import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime]
theorem norm_pow_sub_one_lt_one₅ {s : Qb p} (h : ‖s - 1‖ < 1) (n : ℕ) : ‖s ^ n - 1‖ < 1 := by
  have h1 : ‖s‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (s - 1) 1).trans (max_le h.le norm_one.le)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s ^ (n + 1) - 1 = s * (s ^ n - 1) + (s - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt ih
theorem exists_norm_pow_sub_one_lt_one₂ {s : Qb p} (h : ‖s‖ = 1) : ∃ N, 0 < N ∧ ‖s ^ N - 1‖ < 1 := by
  let W : Submodule ℚ_[p] (Qb p) := (Algebra.adjoin ℚ_[p] {s}).toSubmodule
  have : FiniteDimensional ℚ_[p] W := Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral s).fg_adjoin_singleton
  have : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
  let u : ℕ → W := fun n => ⟨s ^ n, pow_mem (Algebra.self_mem_adjoin_singleton _ s) n⟩
  obtain ⟨y, -, f, hf, l⟩ := (isCompact_closedBall (0 : W) 1).tendsto_subseq (x := u) fun n => by
    rw [mem_closedBall_zero_iff]; show ‖s ^ n‖ ≤ 1; simp [h]
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.1 l.cauchySeq 1 one_pos
  have k : ‖s ^ f (n + 1) - s ^ f n‖ < 1 := by
    have := hn (n + 1) (Nat.le_succ n); rwa [dist_eq_norm] at this
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_lt (hf (Nat.lt_succ_self n))
  refine ⟨d + 1, Nat.succ_pos d, ?_⟩
  rwa [e, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, h, one_pow, one_mul] at k
theorem exists_norm_pow_sub_one_lt_one_of_finite {S : Set (Qb p)} (f : S.Finite) : ∃ N, 0 < N ∧ ∀ s ∈ S, ‖s‖ = 1 → ‖s ^ N - 1‖ < 1 := by
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    by_cases e : ‖a‖ = 1
    · obtain ⟨M, hM, k⟩ := exists_norm_pow_sub_one_lt_one₂ e
      refine ⟨N * M, mul_pos hN hM, Set.forall_mem_insert.2 ⟨fun _ => ?_, fun s m n => ?_⟩⟩
      · rw [pow_mul']; exact norm_pow_sub_one_lt_one₅ k N
      · rw [pow_mul]; exact norm_pow_sub_one_lt_one₅ (h s m n) M
    · exact ⟨N, hN, Set.forall_mem_insert.2 ⟨fun n => (e n).elim, h⟩⟩
def annulusMinusRootClasses (ϖ : Qb p) (N : ℕ) : Set (Qb p) := {z | z ≠ 0 ∧ ‖ϖ‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖z ^ N - 1‖ = 1}
theorem mem_annulusMinusRootClasses_of_norm_lt_one {ϖ z : Qb p} {N : ℕ} (n : 0 < N) (h0 : z ≠ 0) (h1 : ‖ϖ‖ ≤ ‖z‖) (h2 : ‖z‖ < 1) : z ∈ annulusMinusRootClasses ϖ N := by
  refine ⟨h0, h1, h2.le, ?_⟩
  have : ‖z ^ N‖ < ‖(-1 : Qb p)‖ := by rw [norm_pow, norm_neg, norm_one]; exact pow_lt_one₀ (norm_nonneg _) h2 n.ne'
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne, max_eq_right this.le, norm_neg, norm_one]
theorem mem_annulusMinusRootClasses_or_near_rootOfUnity {ϖ z : Qb p} {N : ℕ} (n : 0 < N) (h1 : ‖ϖ‖ ≤ 1) (h2 : ‖z‖ = 1) : z ∈ annulusMinusRootClasses ϖ N ∨ ∃ y ∈ (X ^ N - C 1 : (Qb p)[X]).roots, ‖z - y‖ < 1 := by
  rw [or_iff_not_imp_right]; intro h; push Not at h
  refine ⟨fun e => by simp [e] at h2, h2 ▸ h1, h2.le, le_antisymm ?_ ?_⟩
  · rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [h2])
  · have := (IsAlgClosed.splits (X ^ N - C 1 : (Qb p)[X])).eval_eq_prod_roots_of_monic (monic_X_pow_sub_C 1 n.ne') z
    simp only [eval_sub, eval_pow, eval_X, eval_C] at this
    rw [this]
    refine Multiset.prod_induction (fun x => 1 ≤ ‖x‖) _ (fun a b ha hb => by rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb) (by simp) fun a m => ?_
    obtain ⟨y, m', rfl⟩ := Multiset.mem_map.1 m
    exact h y m'
theorem exists_annulusMinusRootClasses_preimage_subset_compl {B : Set (Qb p)} (f : B.Finite) (φ : Qb p → Qb p) (ϖ : Qb p) (h : ∀ b ∈ B, φ b ≠ 0 → ‖ϖ‖ ≤ ‖φ b‖ → 1 ≤ ‖φ b‖) :
    ∃ N, 0 < N ∧ {x | φ x ∈ annulusMinusRootClasses ϖ N} ⊆ Bᶜ := by
  obtain ⟨N, n, k⟩ := exists_norm_pow_sub_one_lt_one_of_finite (f.image φ)
  exact ⟨N, n, fun x m b => (k _ ⟨x, b, rfl⟩ (m.2.2.1.antisymm (h x b m.1 m.2.1))).ne m.2.2.2⟩
def isChartImage (P U : Set (Qb p)) : Prop := ∃ e c ϖ N, c ≠ 0 ∧ ϖ ∈ P ∧ 0 < N ∧ (U = {x | (x - e) / c ∈ annulusMinusRootClasses ϖ N} ∨ U = {x | c / (x - e) ∈ annulusMinusRootClasses ϖ N})
def hasFiniteChartCover (P B A : Set (Qb p)) : Prop := ∃ F : Set (Set (Qb p)), F.Finite ∧ (∀ U ∈ F, isChartImage P U ∧ U ⊆ Bᶜ ∧ Bornology.IsBounded U) ∧ A ⊆ ⋃₀ F
section
variable {P B A A' : Set (Qb p)}
theorem hasFiniteChartCover_empty : hasFiniteChartCover P B ∅ := ⟨∅, Set.finite_empty, by simp, by simp⟩
theorem hasFiniteChartCover_mono (h : A ⊆ A') (k : hasFiniteChartCover P B A') : hasFiniteChartCover P B A := by
  obtain ⟨F, a, b, c⟩ := k; exact ⟨F, a, b, h.trans c⟩
theorem hasFiniteChartCover_union (h : hasFiniteChartCover P B A) (k : hasFiniteChartCover P B A') : hasFiniteChartCover P B (A ∪ A') := by
  obtain ⟨F, a, b, c⟩ := h; obtain ⟨F', a', b', c'⟩ := k
  exact ⟨F ∪ F', a.union a', fun U m => m.elim (b U) (b' U), Set.sUnion_union F F' ▸ Set.union_subset_union c c'⟩
theorem hasFiniteChartCover_biUnion {ι : Type} {S : Set ι} (f : S.Finite) (A : ι → Set (Qb p)) (h : ∀ i ∈ S, hasFiniteChartCover P B (A i)) : hasFiniteChartCover P B (⋃ i ∈ S, A i) := by
  induction S, f using Set.Finite.induction_on with
  | empty => simpa using hasFiniteChartCover_empty
  | insert _ _ ih => rw [Set.forall_mem_insert] at h; rw [Set.biUnion_insert]; exact hasFiniteChartCover_union h.1 (ih h.2)
theorem hasFiniteChartCover_of_isChartImage (h : isChartImage P A) (k : A ⊆ Bᶜ) (e : Qb p) (R : ℝ) (b : ∀ x ∈ A, ‖x - e‖ ≤ R) : hasFiniteChartCover P B A :=
  ⟨{A}, Set.finite_singleton _, fun U m => m ▸ ⟨h, k, (Metric.isBounded_closedBall (x := e) (r := R)).subset fun x m => by simpa [dist_eq_norm] using b x m⟩, by simp⟩
theorem hasFiniteChartCover_annulusMinusRootClasses (f : B.Finite) (e : Qb p) {c ϖ : Qb p} (n : c ≠ 0) (m : ϖ ∈ P) (h : ∀ b ∈ B, b ≠ e → ‖ϖ‖ * ‖c‖ ≤ ‖b - e‖ → ‖c‖ ≤ ‖b - e‖) :
    ∃ N, 0 < N ∧ hasFiniteChartCover P B {x | (x - e) / c ∈ annulusMinusRootClasses ϖ N} := by
  have c0 := norm_pos_iff.2 n
  obtain ⟨N, z, k⟩ := exists_annulusMinusRootClasses_preimage_subset_compl f (fun x => (x - e) / c) ϖ fun b m u v => by
    rw [norm_div, le_div_iff₀ c0] at v ⊢
    rw [one_mul]; exact h b m (fun q => u (by simp [q])) v
  refine ⟨N, z, hasFiniteChartCover_of_isChartImage ⟨e, c, ϖ, N, n, m, z, .inl rfl⟩ k e ‖c‖ fun x u => ?_⟩
  have := u.2.2.1
  rwa [norm_div, div_le_one c0] at this
theorem hasFiniteChartCover_puncturedDisc (f : B.Finite) (m : 0 ∈ P) (e : Qb p) {c : Qb p} (n : c ≠ 0) (h : ∀ b ∈ B, b ≠ e → ‖c‖ ≤ ‖b - e‖) : hasFiniteChartCover P B {x | x ≠ e ∧ ‖x - e‖ < ‖c‖} := by
  obtain ⟨N, z, k⟩ := hasFiniteChartCover_annulusMinusRootClasses f e n m fun b u v _ => h b u v
  refine hasFiniteChartCover_mono (fun x u => ?_) k
  exact mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero (sub_ne_zero.2 u.1) n) (by rw [norm_zero]; exact norm_nonneg _) (by rw [norm_div, div_lt_one (norm_pos_iff.2 n)]; exact u.2)
theorem norm_sub_lt_of_norm_sub_lt {x y z : Qb p} {r : ℝ} (h : ‖x - y‖ < r) (k : ‖z - y‖ < r) : ‖x - z‖ < r := by
  rw [show x - z = (x - y) + -(z - y) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rwa [norm_neg]))
theorem hasFiniteChartCover_disc (f : B.Finite) (m : 0 ∈ P) (e : Qb p) {c : Qb p} (n : c ≠ 0) (h : ∀ b ∈ B, ‖c‖ ≤ ‖b - e‖) : hasFiniteChartCover P B {x | ‖x - e‖ < ‖c‖} := by
  obtain ⟨y, y0, y1⟩ := NormedField.exists_norm_lt (Qb p) (norm_pos_iff.2 n)
  have l : ‖e - (e - y)‖ < ‖c‖ := by simpa using y1
  refine hasFiniteChartCover_mono (fun x u => ?_) (hasFiniteChartCover_union (hasFiniteChartCover_puncturedDisc f m e n fun b u _ => h b u) (hasFiniteChartCover_puncturedDisc f m (e - y) n fun b u _ => not_lt.1 fun v => (h b u).not_gt (norm_sub_lt_of_norm_sub_lt v l)))
  by_cases q : x = e
  · exact .inr ⟨fun v => norm_pos_iff.1 y0 (sub_eq_self.1 (v.symm.trans q)), q ▸ l⟩
  · exact .inl ⟨q, u⟩
theorem hasFiniteChartCover_annulus (f : B.Finite) (m0 : 0 ∈ P) (e : Qb p) {c ϖ : Qb p} (n : c ≠ 0) (m : ϖ ∈ P) (w0 : 0 < ‖ϖ‖) (w1 : ‖ϖ‖ ≤ 1)
    (h : ∀ b ∈ B, ‖ϖ‖ * ‖c‖ ≤ ‖b - e‖ → ‖ϖ‖ * ‖b - e‖ ≤ ‖c‖ → ‖b - e‖ = ‖c‖) :
    hasFiniteChartCover P B {x | (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖ϖ‖ * ‖c‖ ≤ ‖x - e‖ ∧ ‖ϖ‖ * ‖x - e‖ ≤ ‖c‖} := by
  classical
  have c0 := norm_pos_iff.2 n
  have le : ∀ x : Qb p, ‖ϖ‖ * ‖x‖ ≤ ‖x‖ := fun x => mul_le_of_le_one_left (norm_nonneg _) w1
  obtain ⟨N, z, k⟩ := hasFiniteChartCover_annulusMinusRootClasses f e n m fun b u _ v => not_lt.1 fun l => l.ne (h b u v ((le _).trans l.le))
  obtain ⟨N', z', k'⟩ := exists_annulusMinusRootClasses_preimage_subset_compl f (fun x => c / (x - e)) ϖ fun b u v w => by
    have : 0 < ‖b - e‖ := norm_pos_iff.2 fun q => v (by simp [q])
    rw [norm_div, le_div_iff₀ this] at w ⊢
    rw [one_mul]; exact not_lt.1 fun l => l.ne' (h b u ((le _).trans l.le) w)
  have k2 := hasFiniteChartCover_of_isChartImage (P := P) ⟨e, c, ϖ, N', n, m, z', .inr rfl⟩ k' e (‖c‖ / ‖ϖ‖) fun x u => by
    have x0 : 0 < ‖x - e‖ := norm_pos_iff.2 fun q => u.1 (by simp [q])
    have := u.2.1
    rwa [norm_div, le_div_iff₀ x0, ← le_div_iff₀' w0] at this
  have k3 := hasFiniteChartCover_biUnion (P := P) (B := B) (S := {y | y ∈ (X ^ N - C 1 : (Qb p)[X]).roots ∧ ∀ b ∈ B, ‖c‖ ≤ ‖b - (e + c * y)‖})
    ((X ^ N - C 1 : (Qb p)[X]).roots.finite_toSet.subset fun y u => u.1) (fun y => {x | ‖x - (e + c * y)‖ < ‖c‖}) fun y u => hasFiniteChartCover_disc f m0 _ n u.2
  refine hasFiniteChartCover_mono (fun x ⟨a, u, v⟩ => ?_) (hasFiniteChartCover_union k (hasFiniteChartCover_union k2 k3))
  have x0 : 0 < ‖x - e‖ := (mul_pos w0 c0).trans_le u
  have x1 := norm_pos_iff.1 x0
  rcases lt_trichotomy ‖x - e‖ ‖c‖ with l | l | l
  · exact .inl (mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero x1 n) (by rwa [norm_div, le_div_iff₀ c0]) (by rwa [norm_div, div_lt_one c0]))
  · rcases mem_annulusMinusRootClasses_or_near_rootOfUnity (z := (x - e) / c) z w1 (by rw [norm_div, l, div_self c0.ne']) with q | ⟨y, q, r⟩
    · exact .inl q
    · rw [show (x - e) / c - y = (x - (e + c * y)) / c by field_simp; ring, norm_div, div_lt_one c0] at r
      exact .inr (.inr (Set.mem_biUnion (t := fun y => {x | ‖x - (e + c * y)‖ < ‖c‖}) ⟨q, fun b s => not_lt.1 fun w => (l ▸ a b s).not_gt (norm_sub_lt_of_norm_sub_lt r w)⟩ r))
  · exact .inr (.inl (mem_annulusMinusRootClasses_of_norm_lt_one z' (div_ne_zero n x1) (by rwa [norm_div, le_div_iff₀ x0]) (by rwa [norm_div, div_lt_one x0])))
theorem hasFiniteChartCover_nearest_point (f : B.Finite) (m0 : 0 ∈ P) (hP : ∀ S ∈ 𝓝 (1 : ℝ), ∃ ϖ ∈ P, ‖ϖ‖ ∈ S ∧ ‖ϖ‖ < 1) (e : Qb p) (R : ℝ) :
    hasFiniteChartCover P B {x | x ≠ e ∧ (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖x - e‖ ∈ Set.Icc 0 R} := by
  refine (isCompact_Icc (a := 0) (b := R)).induction_on (p := fun S => hasFiniteChartCover P B {x | x ≠ e ∧ (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖x - e‖ ∈ S})
    (by simpa using hasFiniteChartCover_empty) (fun S T h k => hasFiniteChartCover_mono (fun x u => by exact ⟨u.1, u.2.1, h u.2.2⟩) k)
    (fun S T h k => hasFiniteChartCover_mono (fun x u => by exact u.2.2.imp (fun v => ⟨u.1, u.2.1, v⟩) fun v => ⟨u.1, u.2.1, v⟩) (hasFiniteChartCover_union h k)) fun ρ ⟨r0, _⟩ => ?_
  obtain ⟨ε, e0, he⟩ : ∃ ε > 0, ∀ b ∈ B, ρ - ε < ‖b - e‖ → ‖b - e‖ < ρ + ε → ‖b - e‖ = ρ := by
    obtain ⟨ε, e0, h⟩ := Metric.isOpen_iff.1 ((f.image fun b => ‖b - e‖).subset (Set.sdiff_subset (t := {ρ}))).isClosed.isOpen_compl ρ (by simp)
    exact ⟨ε, e0, fun b m u v => by_contra fun w => h (by rw [Real.ball_eq_Ioo]; exact ⟨u, v⟩) ⟨⟨b, m, rfl⟩, w⟩⟩
  rcases r0.eq_or_lt with rfl | r0
  · obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) e0
    refine ⟨Set.Iio ‖c‖, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c0), hasFiniteChartCover_mono (fun x u => by exact ⟨u.1, u.2.2⟩) (hasFiniteChartCover_puncturedDisc f m0 e (norm_pos_iff.1 c0) fun b m n => not_lt.1 fun l => n ?_)⟩
    exact sub_eq_zero.1 (norm_eq_zero.1 (he b m (by linarith [norm_nonneg (b - e)]) (by linarith)))
  obtain ⟨ϖ, m, ⟨w0, w2, w3⟩, w1⟩ := hP {r | 0 < r ∧ ρ - ε < r * ρ ∧ ρ < r * r * (ρ + ε)} (by
    refine IsOpen.mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).and ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop)))) ⟨one_pos, ?_, ?_⟩ <;> linarith)
  obtain ⟨c, c1, c2, c3⟩ : ∃ c : Qb p, ρ ≤ ‖c‖ ∧ ‖ϖ‖ * ‖c‖ < ρ ∧ ∀ b ∈ B, ‖b - e‖ = ρ → ρ = ‖c‖ := by
    by_cases q : ∃ b ∈ B, ‖b - e‖ = ρ
    · obtain ⟨b, -, q⟩ := q
      exact ⟨b - e, q.ge, by rw [q]; exact mul_lt_of_lt_one_left r0 w1, fun _ _ _ => q.symm⟩
    · obtain ⟨n, u, v⟩ := exists_mem_Ioc_zpow r0 ((one_lt_inv₀ w0).2 w1)
      refine ⟨ϖ⁻¹ ^ (n + 1), by rwa [norm_zpow, norm_inv], ?_, fun b s t => (q ⟨b, s, t⟩).elim⟩
      rwa [norm_zpow, norm_inv, zpow_add_one₀ (inv_pos.2 w0).ne', mul_comm, mul_assoc, inv_mul_cancel₀ w0.ne', mul_one]
  refine ⟨{s | ‖ϖ‖ * ‖c‖ < s ∧ ‖ϖ‖ * s < ‖c‖}, mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop)))
    ⟨c2, (mul_lt_of_lt_one_left r0 w1).trans_le c1⟩), hasFiniteChartCover_mono (fun x u => by exact ⟨u.2.1, u.2.2.1.le, u.2.2.2.le⟩)
    (hasFiniteChartCover_annulus f m0 e (norm_pos_iff.1 (r0.trans_le c1)) m w0 w1.le fun b s u v => ?_)⟩
  have := he b s (w2.trans_le ((mul_le_mul_of_nonneg_left c1 w0.le).trans u))
    (lt_of_mul_lt_mul_left (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left v w0.le)).trans_lt (c2.trans w3)) (mul_pos w0 w0).le)
  exact this.trans (c3 b s this)
theorem exists_finite_chartCover_compl (f : B.Finite) (m0 : 0 ∈ P) (hP : ∀ S ∈ 𝓝 (1 : ℝ), ∃ ϖ ∈ P, ‖ϖ‖ ∈ S ∧ ‖ϖ‖ < 1) :
    ∃ (n : ℕ) (U : Fin n → Set (Qb p)), (∀ i, isChartImage P (U i)) ∧ ⋃ i, U i = Bᶜ ∧ ∃ M : ℝ, ∀ i j, i ≠ j → ∀ x ∈ U i ∩ U j, ‖x‖ ≤ M := by
  obtain ⟨R, hR⟩ := f.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm (Qb p) (max R 0)
  have c0 := (le_max_right _ _).trans_lt hc
  have n := norm_pos_iff.1 c0
  obtain ⟨N, z, k⟩ := exists_annulusMinusRootClasses_preimage_subset_compl f (fun x => c / (x - 0)) 0 fun b u v _ => by
    have : 0 < ‖b‖ := norm_pos_iff.2 fun q => v (by simp [q])
    rw [norm_div, sub_zero, one_le_div this]; exact (hR b u).trans ((le_max_left _ _).trans hc.le)
  obtain ⟨F, F0, F1, F2⟩ : hasFiniteChartCover P B {x | x ∉ B ∧ ‖x‖ ≤ ‖c‖} := by
    rcases B.eq_empty_or_nonempty with rfl | ne
    · obtain ⟨d, hd⟩ := NormedField.exists_lt_norm (Qb p) ‖c‖
      exact hasFiniteChartCover_mono (fun x u => by simpa using u.2.trans_lt hd) (hasFiniteChartCover_disc f m0 0 (norm_pos_iff.1 (c0.trans hd)) (by simp))
    · refine hasFiniteChartCover_mono (fun x u => ?_) (hasFiniteChartCover_biUnion f _ fun b _ => hasFiniteChartCover_nearest_point f m0 hP b (‖c‖ + R))
      obtain ⟨b, s, l⟩ := Set.exists_min_image B (fun b => ‖x - b‖) f ne
      exact Set.mem_iUnion₂.2 ⟨b, s, fun q => u.1 (q ▸ s), l, norm_nonneg _, (norm_sub_le _ _).trans (add_le_add u.2 (hR b s))⟩
  obtain ⟨M, hM⟩ := ((Bornology.isBounded_sUnion F0).2 fun U u => (F1 U u).2.2).exists_norm_le
  obtain ⟨l, U, i, r⟩ := (F0.insert {x | c / (x - 0) ∈ annulusMinusRootClasses 0 N}).fin_param
  have hU : ∀ j, U j = {x | c / (x - 0) ∈ annulusMinusRootClasses 0 N} ∨ U j ∈ F := fun j => Set.mem_insert_iff.1 (r ▸ Set.mem_range_self j)
  refine ⟨l, U, fun j => (hU j).elim (fun q => ⟨0, c, 0, N, n, m0, z, .inr q⟩) fun q => (F1 _ q).1, ?_, M, fun a b ne x u => hM x ?_⟩
  · refine (Set.iUnion_subset fun j => (hU j).elim (fun q => q ▸ k) fun q => (F1 _ q).2.1).antisymm fun x u => ?_
    rw [← Set.sUnion_range, r, Set.sUnion_insert]
    rcases le_or_gt ‖x‖ ‖c‖ with q | q
    · exact .inr (F2 ⟨u, q⟩)
    · have := c0.trans q
      exact .inl (mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero n (by simpa using this)) (by rw [norm_zero]; exact norm_nonneg _) (by rwa [norm_div, sub_zero, div_lt_one this]))
  · rcases hU a with q | q
    · rcases hU b with q' | q'
      · exact (ne (i (q.trans q'.symm))).elim
      · exact ⟨_, q', u.2⟩
    · exact ⟨_, q, u.1⟩
end
end ProPGrothendieck.SenTheoryCharts
