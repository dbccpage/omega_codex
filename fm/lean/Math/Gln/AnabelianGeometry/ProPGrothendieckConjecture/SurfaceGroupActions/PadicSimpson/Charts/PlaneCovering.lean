import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.PlaneCovering

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Polynomial Filter ProPGrothendieck.SenTheoryCharts
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime]
theorem norm_pow_sub_one_lt_one_of_norm_sub_lt_one {s t : Qb p} {N : ℕ} (h : ‖s‖ = 1) (k : ‖t - s‖ < 1) (l : ‖s ^ N - 1‖ < 1) : ‖t ^ N - 1‖ < 1 := by
  have s0 : s ≠ 0 := fun q => by simp [q] at h
  have a : ‖t / s - 1‖ < 1 := by rwa [div_sub_one s0, norm_div, h, div_one]
  rw [show t ^ N - 1 = s ^ N * ((t / s) ^ N - 1) + (s ^ N - 1) by rw [div_pow]; field_simp; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ l)
  rw [norm_mul, norm_pow, h, one_pow, one_mul]; exact norm_pow_sub_one_lt_one₅ a N
theorem norm_eq_of_norm_sub_lt_left₂ {u v : Qb p} (h : ‖u - v‖ < ‖u‖) : ‖v‖ = ‖u‖ := by
  rw [show v = u + -(u - v) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg, max_eq_left h.le]
def puncturedVoronoiCell (B : Set (Qb p)) (e : Qb p) : Set (Qb p) := {x | x ≠ e ∧ ∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖}
theorem covering_vo_subset_compl {B : Set (Qb p)} {e : Qb p} : puncturedVoronoiCell B e ⊆ Bᶜ := fun x u m => u.1 (by simpa [sub_eq_zero] using u.2 x m)
theorem exists_annulus_preimage_subset_voronoiCell {B : Set (Qb p)} (f : B.Finite) (e : Qb p) (φ : Qb p → Qb p) (ϖ : Qb p) (h0 : φ e = 0) (h1 : ∀ x b, ‖x - b‖ < ‖x - e‖ → ‖φ x - φ b‖ < ‖φ x‖)
    (h : ∀ b ∈ B, φ b ≠ 0 → ‖ϖ‖ ≤ ‖φ b‖ → 1 ≤ ‖φ b‖) : ∃ N, 0 < N ∧ {x | φ x ∈ annulusMinusRootClasses ϖ N} ⊆ puncturedVoronoiCell B e := by
  obtain ⟨N, n, k⟩ := exists_norm_pow_sub_one_lt_one_of_finite (f.image φ)
  refine ⟨N, n, fun x m => ⟨fun q => m.1 (q ▸ h0), fun b s => not_lt.1 fun l => ?_⟩⟩
  have a := h1 x b l
  have c := norm_eq_of_norm_sub_lt_left₂ a
  have d : ‖φ b‖ = 1 := (c ▸ m.2.2.1).antisymm (h b s (norm_pos_iff.1 (c ▸ norm_pos_iff.2 m.1)) (c ▸ m.2.1))
  exact (norm_pow_sub_one_lt_one_of_norm_sub_lt_one d (a.trans_le m.2.2.1) (k _ ⟨b, s, rfl⟩ d)).ne m.2.2.2
theorem norm_div_sub_div_lt {e c : Qb p} (n : c ≠ 0) (x b : Qb p) (h : ‖x - b‖ < ‖x - e‖) : ‖c / (x - e) - c / (b - e)‖ < ‖c / (x - e)‖ := by
  have x0 := (norm_nonneg _).trans_lt h
  have q : ‖b - e‖ = ‖x - e‖ := norm_eq_of_norm_sub_lt_left₂ (by rwa [sub_sub_sub_cancel_right])
  have x1 := norm_pos_iff.1 x0
  have b1 := norm_pos_iff.1 (q ▸ x0)
  rw [show c / (x - e) - c / (b - e) = c / (x - e) * (-(x - b) / (b - e)) by field_simp; ring, norm_mul]
  refine mul_lt_of_lt_one_right (norm_pos_iff.2 (div_ne_zero n x1)) ?_
  rwa [norm_div, norm_neg, q, div_lt_one x0]
def discMinusResidueClasses (N : ℕ) : Set (Qb p) := {z | z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ ‖(z - 1) ^ N - 1‖ = 1}
def isChartDomain (P Z : Set (Qb p)) : Prop := ∃ N, 0 < N ∧ ((∃ ϖ ∈ P, Z = annulusMinusRootClasses ϖ N) ∨ Z = discMinusResidueClasses N)
def isNearestPointChartImage (P B U : Set (Qb p)) : Prop := ∃ e ∈ B, U ⊆ puncturedVoronoiCell B e ∧ ∃ c Z, c ≠ 0 ∧ isChartDomain P Z ∧ (U = {x | (x - e) / c ∈ Z} ∨ U = {x | c / (x - e) ∈ Z})
def isCoveredByBoundedCharts (P B A : Set (Qb p)) : Prop := ∃ F : Set (Set (Qb p)), F.Finite ∧ (∀ U ∈ F, isNearestPointChartImage P B U ∧ Bornology.IsBounded U) ∧ A ⊆ ⋃₀ F
section
variable {P B A A' : Set (Qb p)}
theorem isCoveredByBoundedCharts_empty : isCoveredByBoundedCharts P B ∅ := ⟨∅, Set.finite_empty, by simp, by simp⟩
theorem isCoveredByBoundedCharts_mono (h : A ⊆ A') (k : isCoveredByBoundedCharts P B A') : isCoveredByBoundedCharts P B A := by
  obtain ⟨F, a, b, c⟩ := k; exact ⟨F, a, b, h.trans c⟩
theorem isCoveredByBoundedCharts_union (h : isCoveredByBoundedCharts P B A) (k : isCoveredByBoundedCharts P B A') : isCoveredByBoundedCharts P B (A ∪ A') := by
  obtain ⟨F, a, b, c⟩ := h; obtain ⟨F', a', b', c'⟩ := k
  exact ⟨F ∪ F', a.union a', fun U m => m.elim (b U) (b' U), Set.sUnion_union F F' ▸ Set.union_subset_union c c'⟩
theorem isCoveredByBoundedCharts_biUnion {ι : Type} {S : Set ι} (f : S.Finite) (A : ι → Set (Qb p)) (h : ∀ i ∈ S, isCoveredByBoundedCharts P B (A i)) : isCoveredByBoundedCharts P B (⋃ i ∈ S, A i) := by
  induction S, f using Set.Finite.induction_on with
  | empty => simpa using isCoveredByBoundedCharts_empty
  | insert _ _ ih => rw [Set.forall_mem_insert] at h; rw [Set.biUnion_insert]; exact isCoveredByBoundedCharts_union h.1 (ih h.2)
theorem isCoveredByBoundedCharts_of_chart_image (h : isNearestPointChartImage P B A) (e : Qb p) (R : ℝ) (b : ∀ x ∈ A, ‖x - e‖ ≤ R) : isCoveredByBoundedCharts P B A :=
  ⟨{A}, Set.finite_singleton _, fun U m => m ▸ ⟨h, (Metric.isBounded_closedBall (x := e) (r := R)).subset fun x m => by simpa [dist_eq_norm] using b x m⟩, by simp⟩
theorem isCoveredByBoundedCharts_annulusMinusRootClasses (f : B.Finite) {e : Qb p} (eB : e ∈ B) {c ϖ : Qb p} (n : c ≠ 0) (m : ϖ ∈ P) (h : ∀ b ∈ B, b ≠ e → ‖ϖ‖ * ‖c‖ ≤ ‖b - e‖ → ‖c‖ ≤ ‖b - e‖) :
    ∃ N, 0 < N ∧ isCoveredByBoundedCharts P B {x | (x - e) / c ∈ annulusMinusRootClasses ϖ N} := by
  have c0 := norm_pos_iff.2 n
  obtain ⟨N, z, k⟩ := exists_annulus_preimage_subset_voronoiCell f e (fun x => (x - e) / c) ϖ (by simp) (fun x b l => by
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, norm_div]; exact div_lt_div_of_pos_right l c0) fun b m u v => by
    rw [norm_div, le_div_iff₀ c0] at v ⊢
    rw [one_mul]; exact h b m (fun q => u (by simp [q])) v
  refine ⟨N, z, isCoveredByBoundedCharts_of_chart_image ⟨e, eB, k, c, _, n, ⟨N, z, .inl ⟨ϖ, m, rfl⟩⟩, .inl rfl⟩ e ‖c‖ fun x u => ?_⟩
  have := u.2.2.1
  rwa [norm_div, div_le_one c0] at this
theorem isCoveredByBoundedCharts_punctured_disc (f : B.Finite) (m : 0 ∈ P) {e : Qb p} (eB : e ∈ B) {c : Qb p} (n : c ≠ 0) (h : ∀ b ∈ B, b ≠ e → ‖c‖ ≤ ‖b - e‖) : isCoveredByBoundedCharts P B {x | x ≠ e ∧ ‖x - e‖ < ‖c‖} := by
  obtain ⟨N, z, k⟩ := isCoveredByBoundedCharts_annulusMinusRootClasses f eB n m fun b u v _ => h b u v
  refine isCoveredByBoundedCharts_mono (fun x u => ?_) k
  exact mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero (sub_ne_zero.2 u.1) n) (by rw [norm_zero]; exact norm_nonneg _) (by rw [norm_div, div_lt_one (norm_pos_iff.2 n)]; exact u.2)
theorem isCoveredByBoundedCharts_disc (f : B.Finite) {e : Qb p} (eB : e ∈ B) {c : Qb p} (n : c ≠ 0) (h : ∀ b ∈ B, ‖c‖ ≤ ‖b - (e + c)‖) : isCoveredByBoundedCharts P B {x | ‖x - (e + c)‖ < ‖c‖} := by
  have c0 := norm_pos_iff.2 n
  have d : ∀ x, (x - e) / c - 1 = (x - (e + c)) / c := fun x => by field_simp; ring
  obtain ⟨N, z, k⟩ := exists_norm_pow_sub_one_lt_one_of_finite (f.image fun b => (b - e) / c - 1)
  have bd : ∀ x ∈ {x | (x - e) / c ∈ discMinusResidueClasses N}, ‖x - e‖ ≤ ‖c‖ := fun x u => by
    have := u.2.1
    rwa [norm_div, div_le_one c0] at this
  refine isCoveredByBoundedCharts_mono (fun x u => ?_) (isCoveredByBoundedCharts_of_chart_image ⟨e, eB, fun x u => ⟨fun q => u.1 (by simp [q]), fun b s => not_lt.1 fun l => ?_⟩, c, _, n, ⟨N, z, .inr rfl⟩, .inl rfl⟩ e ‖c‖ bd)
  · have a : ‖(x - e) / c - 1‖ < 1 := by rwa [d, norm_div, div_lt_one c0]
    have b : ‖(x - e) / c‖ = 1 := by rw [← norm_one (α := Qb p)] at a ⊢; exact norm_eq_of_norm_sub_lt_left₂ (by rwa [norm_sub_rev])
    refine ⟨fun q => by simp [q] at b, b.le, ?_⟩
    rw [norm_sub_rev, ← norm_one (α := Qb p)]
    exact norm_eq_of_norm_sub_lt_left₂ (by rw [sub_sub_cancel, norm_pow, norm_one]; exact pow_lt_one₀ (norm_nonneg _) a z.ne')
  · have q : ‖b - e‖ = ‖x - e‖ := norm_eq_of_norm_sub_lt_left₂ (by rwa [sub_sub_sub_cancel_right])
    have a : ‖(b - e) / c - 1‖ = 1 := by
      rw [d, norm_div, div_eq_one_iff_eq c0.ne']
      refine le_antisymm ?_ (h b s)
      rw [show b - (e + c) = (b - e) + -c by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (q ▸ bd x u) (norm_neg c).le)
    refine (norm_pow_sub_one_lt_one_of_norm_sub_lt_one a ?_ (k _ ⟨b, s, rfl⟩ a)).ne u.2.2
    rw [sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_right, norm_div, div_lt_one c0]
    exact l.trans_le (bd x u)
theorem isCoveredByBoundedCharts_annulus (f : B.Finite) {e : Qb p} (eB : e ∈ B) {c ϖ : Qb p} (n : c ≠ 0) (m : ϖ ∈ P) (w0 : 0 < ‖ϖ‖) (w1 : ‖ϖ‖ ≤ 1)
    (h : ∀ b ∈ B, ‖ϖ‖ * ‖c‖ ≤ ‖b - e‖ → ‖ϖ‖ * ‖b - e‖ ≤ ‖c‖ → ‖b - e‖ = ‖c‖) :
    isCoveredByBoundedCharts P B {x | (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖ϖ‖ * ‖c‖ ≤ ‖x - e‖ ∧ ‖ϖ‖ * ‖x - e‖ ≤ ‖c‖} := by
  classical
  have c0 := norm_pos_iff.2 n
  have le : ∀ x : Qb p, ‖ϖ‖ * ‖x‖ ≤ ‖x‖ := fun x => mul_le_of_le_one_left (norm_nonneg _) w1
  obtain ⟨N, z, k⟩ := isCoveredByBoundedCharts_annulusMinusRootClasses f eB n m fun b u _ v => not_lt.1 fun l => l.ne (h b u v ((le _).trans l.le))
  obtain ⟨N', z', k'⟩ := exists_annulus_preimage_subset_voronoiCell f e (fun x => c / (x - e)) ϖ (by simp) (norm_div_sub_div_lt n) fun b u v w => by
    have : 0 < ‖b - e‖ := norm_pos_iff.2 fun q => v (by simp [q])
    rw [norm_div, le_div_iff₀ this] at w ⊢
    rw [one_mul]; exact not_lt.1 fun l => l.ne' (h b u ((le _).trans l.le) w)
  have k2 := isCoveredByBoundedCharts_of_chart_image (P := P) ⟨e, eB, k', c, _, n, ⟨N', z', .inl ⟨ϖ, m, rfl⟩⟩, .inr rfl⟩ e (‖c‖ / ‖ϖ‖) fun x u => by
    have x0 : 0 < ‖x - e‖ := norm_pos_iff.2 fun q => u.1 (by simp [q])
    have := u.2.1
    rwa [norm_div, le_div_iff₀ x0, ← le_div_iff₀' w0] at this
  have k3 := isCoveredByBoundedCharts_biUnion (P := P) (B := B) (S := {y | y ∈ (X ^ N - C 1 : (Qb p)[X]).roots ∧ c * y ≠ 0 ∧ ∀ b ∈ B, ‖c * y‖ ≤ ‖b - (e + c * y)‖})
    ((X ^ N - C 1 : (Qb p)[X]).roots.finite_toSet.subset fun y u => u.1) (fun y => {x | ‖x - (e + c * y)‖ < ‖c * y‖}) fun y u => isCoveredByBoundedCharts_disc f eB u.2.1 u.2.2
  refine isCoveredByBoundedCharts_mono (fun x ⟨a, u, v⟩ => ?_) (isCoveredByBoundedCharts_union k (isCoveredByBoundedCharts_union k2 k3))
  have x0 : 0 < ‖x - e‖ := (mul_pos w0 c0).trans_le u
  have x1 := norm_pos_iff.1 x0
  rcases lt_trichotomy ‖x - e‖ ‖c‖ with l | l | l
  · exact .inl (mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero x1 n) (by rwa [norm_div, le_div_iff₀ c0]) (by rwa [norm_div, div_lt_one c0]))
  · rcases mem_annulusMinusRootClasses_or_near_rootOfUnity (z := (x - e) / c) z w1 (by rw [norm_div, l, div_self c0.ne']) with q | ⟨y, q, r⟩
    · exact .inl q
    · rw [show (x - e) / c - y = (x - (e + c * y)) / c by field_simp; ring, norm_div, div_lt_one c0] at r
      have g : ‖c * y‖ = ‖x - e‖ := norm_eq_of_norm_sub_lt_left₂ (by rwa [sub_sub, l])
      rw [← l, ← g] at r
      exact .inr (.inr (Set.mem_biUnion (t := fun y => {x | ‖x - (e + c * y)‖ < ‖c * y‖}) ⟨q, norm_pos_iff.1 (g ▸ x0), fun b s => not_lt.1 fun w => (g ▸ a b s).not_gt (norm_sub_lt_of_norm_sub_lt r w)⟩ r))
  · exact .inr (.inl (mem_annulusMinusRootClasses_of_norm_lt_one z' (div_ne_zero n x1) (by rwa [norm_div, le_div_iff₀ x0]) (by rwa [norm_div, div_lt_one x0])))
theorem isCoveredByBoundedCharts_bounded_voronoiCell (f : B.Finite) (m0 : 0 ∈ P) (hP : ∀ S ∈ 𝓝 (1 : ℝ), ∃ ϖ ∈ P, ‖ϖ‖ ∈ S ∧ ‖ϖ‖ < 1) {e : Qb p} (eB : e ∈ B) (R : ℝ) :
    isCoveredByBoundedCharts P B {x | x ≠ e ∧ (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖x - e‖ ∈ Set.Icc 0 R} := by
  refine (isCompact_Icc (a := 0) (b := R)).induction_on (p := fun S => isCoveredByBoundedCharts P B {x | x ≠ e ∧ (∀ b ∈ B, ‖x - e‖ ≤ ‖x - b‖) ∧ ‖x - e‖ ∈ S})
    (by simpa using isCoveredByBoundedCharts_empty) (fun S T h k => isCoveredByBoundedCharts_mono (fun x u => by exact ⟨u.1, u.2.1, h u.2.2⟩) k)
    (fun S T h k => isCoveredByBoundedCharts_mono (fun x u => by exact u.2.2.imp (fun v => ⟨u.1, u.2.1, v⟩) fun v => ⟨u.1, u.2.1, v⟩) (isCoveredByBoundedCharts_union h k)) fun ρ ⟨r0, _⟩ => ?_
  obtain ⟨ε, e0, he⟩ : ∃ ε > 0, ∀ b ∈ B, ρ - ε < ‖b - e‖ → ‖b - e‖ < ρ + ε → ‖b - e‖ = ρ := by
    obtain ⟨ε, e0, h⟩ := Metric.isOpen_iff.1 ((f.image fun b => ‖b - e‖).subset (Set.sdiff_subset (t := {ρ}))).isClosed.isOpen_compl ρ (by simp)
    exact ⟨ε, e0, fun b m u v => by_contra fun w => h (by rw [Real.ball_eq_Ioo]; exact ⟨u, v⟩) ⟨⟨b, m, rfl⟩, w⟩⟩
  rcases r0.eq_or_lt with rfl | r0
  · obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt (Qb p) e0
    refine ⟨Set.Iio ‖c‖, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds c0), isCoveredByBoundedCharts_mono (fun x u => by exact ⟨u.1, u.2.2⟩) (isCoveredByBoundedCharts_punctured_disc f m0 eB (norm_pos_iff.1 c0) fun b m n => not_lt.1 fun l => n ?_)⟩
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
    ⟨c2, (mul_lt_of_lt_one_left r0 w1).trans_le c1⟩), isCoveredByBoundedCharts_mono (fun x u => by exact ⟨u.2.1, u.2.2.1.le, u.2.2.2.le⟩)
    (isCoveredByBoundedCharts_annulus f eB (norm_pos_iff.1 (r0.trans_le c1)) m w0 w1.le fun b s u v => ?_)⟩
  have := he b s (w2.trans_le ((mul_le_mul_of_nonneg_left c1 w0.le).trans u))
    (lt_of_mul_lt_mul_left (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left v w0.le)).trans_lt (c2.trans w3)) (mul_pos w0 w0).le)
  exact this.trans (c3 b s this)
theorem exists_finite_chart_cover_compl (f : B.Finite) (ne : B.Nonempty) (m0 : 0 ∈ P) (hP : ∀ S ∈ 𝓝 (1 : ℝ), ∃ ϖ ∈ P, ‖ϖ‖ ∈ S ∧ ‖ϖ‖ < 1) :
    ∃ (n : ℕ) (U : Fin n → Set (Qb p)), (∀ i, isNearestPointChartImage P B (U i)) ∧ ⋃ i, U i = Bᶜ ∧ ∃ M : ℝ, ∀ i j, i ≠ j → ∀ x ∈ U i ∩ U j, ‖x‖ ≤ M := by
  obtain ⟨e, eB⟩ := id ne
  obtain ⟨R, hR⟩ := (f.image (· - e)).isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm (Qb p) (max R 0)
  have c0 := (le_max_right _ _).trans_lt hc
  have n := norm_pos_iff.1 c0
  obtain ⟨N, z, k⟩ := exists_annulus_preimage_subset_voronoiCell f e (fun x => c / (x - e)) 0 (by simp) (norm_div_sub_div_lt n) fun b u v _ => by
    have : 0 < ‖b - e‖ := norm_pos_iff.2 fun q => v (by simp [q])
    rw [norm_div, one_le_div this]; exact (hR _ ⟨b, u, rfl⟩).trans ((le_max_left _ _).trans hc.le)
  obtain ⟨F, F0, F1, F2⟩ : isCoveredByBoundedCharts P B {x | x ∉ B ∧ ‖x - e‖ ≤ ‖c‖} := by
    refine isCoveredByBoundedCharts_mono (fun x u => ?_) (isCoveredByBoundedCharts_biUnion f _ fun b s => isCoveredByBoundedCharts_bounded_voronoiCell f m0 hP s ‖c‖)
    obtain ⟨b, s, l⟩ := Set.exists_min_image B (fun b => ‖x - b‖) f ne
    exact Set.mem_iUnion₂.2 ⟨b, s, fun q => u.1 (q ▸ s), l, norm_nonneg _, (l e eB).trans u.2⟩
  obtain ⟨M, hM⟩ := ((Bornology.isBounded_sUnion F0).2 fun U u => (F1 U u).2).exists_norm_le
  obtain ⟨l, U, i, r⟩ := (F0.insert {x | c / (x - e) ∈ annulusMinusRootClasses 0 N}).fin_param
  have hU : ∀ j, U j = {x | c / (x - e) ∈ annulusMinusRootClasses 0 N} ∨ U j ∈ F := fun j => Set.mem_insert_iff.1 (r ▸ Set.mem_range_self j)
  have ch : ∀ j, isNearestPointChartImage P B (U j) := fun j => (hU j).elim (fun q => ⟨e, eB, q ▸ k, c, _, n, ⟨N, z, .inl ⟨0, m0, rfl⟩⟩, .inr q⟩) fun q => (F1 _ q).1
  refine ⟨l, U, ch, ?_, M, fun a b ne x u => hM x ?_⟩
  · refine (Set.iUnion_subset fun j => let ⟨_, _, s, _⟩ := ch j; s.trans covering_vo_subset_compl).antisymm fun x u => ?_
    rw [← Set.sUnion_range, r, Set.sUnion_insert]
    rcases le_or_gt ‖x - e‖ ‖c‖ with q | q
    · exact .inr (F2 ⟨u, q⟩)
    · have := c0.trans q
      exact .inl (mem_annulusMinusRootClasses_of_norm_lt_one z (div_ne_zero n (norm_pos_iff.1 this)) (by rw [norm_zero]; exact norm_nonneg _) (by rwa [norm_div, div_lt_one this]))
  · rcases hU a with q | q
    · rcases hU b with q' | q'
      · exact (ne (i (q.trans q'.symm))).elim
      · exact ⟨_, q', u.2⟩
    · exact ⟨_, q, u.1⟩
end
end ProPGrothendieck.PadicSimpsonCocycles
