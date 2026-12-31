import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EndInCone

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone Hadamard HeightLimitLattices HadamardCones
universe u
section
variable {X : Type u} [MetricSpace X] [Hadamard X] [HCone X] {s : ℕ → ℕ → X → X} (h : IsCopyExchange s) {x : ℕ → X}
theorem IsCopyExchange.fix {A : Set ℕ} {z} : z ∈ (h.on A).Fix ↔ ∀ i ∈ A, ∀ k ∈ A, s i k z = z :=
  IsometryFamily.fix_of.trans ⟨fun e i a k b => e (⟨i, a⟩, ⟨k, b⟩), fun e p => e _ p.1.2 _ p.2.2⟩
theorem IsCopyExchange.anti {A B : Set ℕ} (l : A ⊆ B) : (h.on B).Fix ⊆ (h.on A).Fix := fun _ m => h.fix.2 fun i a k b => h.fix.1 m i (l a) k (l b)
theorem IsCopyExchange.nrm_le {A B : Set ℕ} (l : A ⊆ B) (z) : nrm ((h.on B).av z) ≤ nrm ((h.on A).av z) := by
  have := (IsometryFamily.norm_mean_le_and_inner_mean_eq_sq (h.on B) z).2.ge.trans ((IsometryFamily.inner_le_inner_average (h.anti l (IsometryFamily.average_mem_fix _ z)) z).trans ((le_abs_self _).trans (abs_coneInner_le _ _)))
  by_contra k; nlinarith [nrm_nonneg ((h.on A).av z)]
theorem IsCopyExchange.swap (i k) (T : Set ℕ) (z) : (h.on (Equiv.swap i k '' T)).av (s i k z) = s i k ((h.on T).av z) :=
  IsometryFamily.map_average₂ (h.iso i k) (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨(⟨_, _, p.1.2, rfl⟩, ⟨_, _, p.2.2, rfl⟩), rfl⟩, h.conj i k _ _⟩) (h.fix.2 (by
    rintro _ ⟨a, m, rfl⟩ _ ⟨b, m', rfl⟩; rw [← h.conj, h.fix.1 (IsometryFamily.average_mem_fix _ z) a m b m']))
theorem IsCopyExchange.fin (e : ∀ i k a, s i k (x a) = x (Equiv.swap i k a)) {A : Set ℕ} (I : A.Infinite) {a} (m : a ∈ A) (n : ℕ) :
    ∀ T : Set ℕ, T.Finite → a ∈ T → (T \ A).ncard = n → nrm ((h.on A).av (x a)) ≤ nrm ((h.on T).av (x a)) := by
  induction n with
  | zero => exact fun T f _ c => h.nrm_le (diff_eq_empty.1 ((ncard_eq_zero f.diff).1 c)) _
  | succ n ih =>
    intro T f mT c
    obtain ⟨t, tT, tA⟩ := nonempty_of_ncard_ne_zero (s := T \ A) (by omega)
    obtain ⟨t', tA', tT'⟩ := (I.diff f).nonempty
    have ea : Equiv.swap t t' a = a := Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact tA m) (by rintro rfl; exact tT' mT)
    have k := h.swap t t' T (x a)
    rw [e, ea] at k
    rw [← (h.iso t t').nrm_eq ((h.on T).av _), ← k]
    refine ih _ (f.image _) ⟨a, mT, ea⟩ ?_
    have : Equiv.swap t t' '' T \ A = (T \ A) \ {t} := by
      ext y; simp only [Equiv.image_eq_preimage_symm, Equiv.symm_swap, mem_diff, mem_preimage, mem_singleton_iff, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [this, ncard_diff_singleton_of_mem (show t ∈ T \ A from ⟨tT, tA⟩), c]; rfl
end
theorem exStmt : MeanIndependentOfCopySet.{u} := fun X _ _ _ s h x e A I a m => by
  have o : (h.on univ).av (x a) = (h.on univ).av (x 0) := IsometryFamily.mean_eq_of_mem_orbit (by
    have := IsometryFamily.Orb.step (E := h.on univ) (σ := s 0 a) ⟨(⟨0, trivial⟩, ⟨a, trivial⟩), rfl⟩ (.refl (x := x 0))
    rwa [e, Equiv.swap_apply_left] at this)
  have q : (⋂ n, (h.on (Iic n)).Fix) = (h.on univ).Fix := Subset.antisymm (fun z k => h.fix.2 fun i _ l _ =>
    h.fix.1 (mem_iInter.1 k (max i l)) i (mem_Iic.2 (le_max_left _ _)) l (mem_Iic.2 (le_max_right _ _))) (subset_iInter fun _ => h.anti (subset_univ _))
  have t := tendsto_proj_iInter (fun n => (h.on (Iic n)).cconv) (fun _ _ l => h.anti (Iic_subset_Iic.2 l)) (q ▸ ⟨0, (h.on univ).cone_fixedSet.zero⟩) (x a)
  rw [q] at t
  rw [← o]
  exact IsometryFamily.mean_eq_of_norm_mean_le (h.anti (subset_univ _) (IsometryFamily.average_mem_fix _ _)) (IsometryFamily.norm_mean_le_and_inner_mean_eq_sq _ _).2.ge (ge_of_tendsto (t.dist (tendsto_const_nhds (x := 0)))
    ((eventually_ge_atTop a).mono fun n l => h.fin e I m _ _ (finite_Iic n) l rfl))
section
variable {X : Type u} [MetricSpace X] [Hadamard X] [HCone X] {E : IsometryFamily X} {ρ : X → X} {x y : X}
theorem parts_lemma67 (k : E.Comm ρ) (i : Iso ρ) (x) : ρ (E.av x) = E.av (ρ x) :=
  (IsometryFamily.map_average₂ i (fun σ a => ⟨σ, a, k σ a⟩) fun σ a => by rw [← k σ a, E.average_mem_fix x σ a]).symm
theorem free_cancel (i : Iso ρ) (f : ρ y = y) (p : 0 ≤ ip x y) (fr : E.Free y) (a : x ∈ E.Fix) (b : ρ x ∈ E.Fix) :
    dist (ρ (x ⊞₂ y)) (x ⊞₂ y) = dist (ρ x) x := by
  have := (fr.perp (B := {ρ x, x}) (by rintro _ (rfl | rfl) <;> assumption) (by
    rintro _ (rfl | rfl); exacts [by rwa [← f, i.cone_inner_map_map, coneInner_comm], coneInner_comm _ y ▸ p])).assoc.2.2.2
  rwa [i.box, f, box_comm _ y, box_comm _ y]
end
theorem offStmt : OffStatement.{u} := fun X _ _ _ s h x e A B τ φ I I' i i' k k' k'' a m b m' q q' => by
  have a₁ := exStmt X s h x e A I a m
  have a₂ := exStmt X s h x e B I' b m'
  conv_lhs => rw [← a₁, parts_lemma67 k i, q, ← parts_lemma67 k' i', a₁, ← a₂, parts_lemma67 k'' i', q', a₂]
theorem parts_lemma66 : CommutatorBesideFreeSource.{u} := fun X _ _ _ σ τ ρ x y E h i a b i' f e fr m m' =>
  dist_eq_zero.1 (by rw [← free_cancel i' f h.perp.ge fr m m', e h.sum (by rw [i.box, a, b]), dist_self])
theorem colStmt : ConstantsTimesColumns.{u} := fun X _ _ _ σ σ' τ ρ y h E E' a i e f k m fr i' t t' i'' k' r c n n' =>
  parts_lemma66 X σ τ ρ y _ E' ((a.congr i e f).average_right k m (.of_le E'.cone_fixedSet (cone_convexHull _) (singleton_subset_iff.2 n) (sub_co _)
    (by rintro _ rfl z o; rw [coneInner_comm, (IsometryFamily.norm_eq_and_inner_fixed_eq_of_mem_orbit o).2 _ m, coneInner_comm, a.perp]) fun x b z o => coneInner_comm z x ▸ fr z o x b))
    i' t t' i'' (k'.fix i'' r) c (fr _ (E.average_mem_hull_orbit h)) n n'
theorem varStmt : ShiftedPointFar.{u} := fun X _ _ _ σ x w a m E i f p l e mw ma => by
  have q := ip_quadrilateral_le₂ (x ⊞₂ a) (w ⊞₂ a) (σ a) (σ m)
  have k := IsometryFamily.inner_le_inner_average (E.cone_fixedSet.box mw ma) (σ a)
  have a₁ : ip (x ⊞₂ a) (σ a) = nrm a ^ 2 := by
    rw [← f, i.cone_inner_map_map, coneInner_comm, box_comm, inner_box_self₄, coneInner_comm, p.ip0 rfl (by simp), add_zero]
  have a₂ : ip (x ⊞₂ a) (σ m) = ip a m := by rw [← f, i.cone_inner_map_map, p.assoc.2.2.1]
  rw [e, coneInner_comm, coneInner_comm (σ m)] at k
  rw [a₁, a₂, i.dist_eq] at q
  have d := dist_sq_eq a m
  by_contra n
  nlinarith [mul_le_mul_of_nonneg_right (dist_box_left x w a) (dist_nonneg (x := a) (y := m)), dist_nonneg (x := x) (y := w), not_le.1 n]
theorem defStmt : DistanceToMeanNonexpanding.{u} := fun X _ _ _ Y _ _ _ r a m E l f => by
  have := pow_le_pow_left₀ dist_nonneg ((dist_proj_le E.cconv (r a) f).trans (by simpa using l.dist_le_mul a m)) 2
  have k := dist_sq_eq (r a) (E.av (r a))
  rw [(E.norm_mean_le_and_inner_mean_eq_sq _).2] at k
  exact (by linarith : _ = dist (r a) (E.av (r a)) ^ 2).trans_le this
theorem parts_lemma68 : ColumnShiftStatement.{u} := fun X _ _ _ σ τ ρ x h m E i i' i'' f t e r p fr a b => by
  have d : dist (τ h) m = dist h m := by rw [← i'.dist_eq h m, t]
  have := dist_triangle (σ (x ⊞₂ h)) (σ (x ⊞₂ τ h)) (x ⊞₂ h)
  rw [i.dist_eq, f, dist_comm (x ⊞₂ τ h), ← e, free_cancel i'' r p fr a b] at this
  linarith [dist_box_right x h (τ h), dist_triangle_right h (τ h) m]
theorem parts_lemma69 : MeanOfShiftsStatement.{u} := fun X _ _ _ ρ x E i => ⟨fun f => by simpa [IsometryFamily.mean_eq_self_of_mem_fixedSet f] using E.lipschitzWith_one_mean.dist_le_mul (ρ x) x,
  fun σ i' k e => ⟨by simpa [parts_lemma67 k i', e, i.dist_eq] using E.lipschitzWith_one_mean.dist_le_mul (ρ (σ x)) (ρ x), fun h E' a r f fr o =>
    have p : ip (ρ x) h = 0 := by rw [← r, i.cone_inner_map_map, a.perp]
    (Arr.of_eq i' p a.fix (by rw [e, ← r, ← i.box, a.eq, i.box])).average_left k f
      (fr.perp o fun z m => by rw [coneInner_comm, (IsometryFamily.norm_eq_and_inner_fixed_eq_of_mem_orbit m).2 _ f, p]).symm⟩⟩
theorem invStmt : GradedPointExchangeMap.{u} := fun X _ _ _ Y _ _ _ r ι m P P' h d e e' n => by
  have a := d P (by simp)
  have b := d P' (by simp)
  have l : dist (r m) (r (ι m)) * dist (r P) (r P') ≤ dist (ι m) m * dist P P' := mul_le_mul (by simpa [dist_comm] using h.1.dist_le_mul m (ι m))
    (by simpa using h.1.dist_le_mul P P') dist_nonneg dist_nonneg
  have q := ip_quadrilateral_le₂ (r m) (r (ι m)) (r P) (r P')
  have q' := ip_quadrilateral_le₂ (r m) (r (ι m)) (r P') (r P)
  rw [e] at a; rw [e'] at b; rw [dist_comm (r P')] at q'
  simp only [ip, h.2, n, a, b] at q q' ⊢
  cases abs_cases ((nrm m ^ 2 + nrm P' ^ 2 - dist (r m) (r P) ^ 2) / 2 - (nrm m ^ 2 + nrm P' ^ 2 - dist (r m) (r P') ^ 2) / 2) <;> linarith
theorem meanStmt : MeanStatement.{u} := fun X _ _ _ m g P J c C f h => by
  have mP : ∀ i < J, P i ∈ co (insert g (P '' Iio J)) := fun i l => sub_co _ (.inr ⟨i, l, rfl⟩)
  have a : nrm (boxSum P J) ^ 2 ≤ J * (J * nrm g ^ 2 + C ^ 2) := by
    rw [f.nrm_sum mP, ← nsmul_eq_mul, ← congrArg (· • _) (Finset.card_range J)]
    refine Finset.sum_le_card_nsmul _ _ _ fun i l => ?_
    obtain ⟨a, b, -, d⟩ := h i (Finset.mem_range.1 l)
    have := dist_sq_eq (P i) g
    refine (Finset.sum_le_sum (g := fun k => nrm g ^ 2 + if i = k then C ^ 2 else 0) fun k l' => ?_).trans (by simp [Finset.sum_add_distrib, l])
    split_ifs with e
    · rw [← e, coneInner_self]; rw [coneInner_comm, b] at this; linarith [pow_le_pow_left₀ dist_nonneg a 2]
    · simp [d k (Finset.mem_range.1 l') e]
  have b : ip g (boxSum P J) = J * nrm g ^ 2 := by
    rw [flatCone_inner_boxSum f (sub_co _ (.inl rfl)) mP, Finset.sum_congr rfl fun i l => (h i (Finset.mem_range.1 l)).2.1]; simp
  have d : dist (boxSum P J) ((J : ℝ≥0) • g) ≤ √J * |C| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul J.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq, coneInner_smul_right, nrm_smul, coneInner_comm, b, NNReal.coe_natCast]; linarith
  have e := product_sub_product_le m (boxSum P J) ((J : ℝ≥0) • g)
  have k := (Finset.card_nsmul_le_sum _ _ c fun i l => (h i (Finset.mem_range.1 l)).2.2.1).trans (sum_ip_le_ip_boxSum₂ m P J)
  rw [coneInner_smul_right, NNReal.coe_natCast] at e
  rw [Finset.card_range, nsmul_eq_mul] at k
  linarith [mul_le_mul_of_nonneg_left d (nrm_nonneg m)]
theorem parts_lemma63 : ConeEndCount.{u} := ⟨fun X _ _ _ M M' F g ϱ c H η ε r c0 e a b d d' => by
  have H0 : 0 ≤ H := by nlinarith
  have k : dist M M' * dist F g ≤ 4 * H * √(c * ϱ) := abs_le_of_sq_le_sq' (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact (mul_le_mul d d' (by positivity) (by positivity)).trans_eq (by ring)) (by positivity) |>.2
  have l : η * √H ≤ H / 2 := by nlinarith [Real.sq_sqrt H0, sq_nonneg (2 * η - √H)]
  linarith [ip_quadrilateral_le₂ M M' F g, mul_le_mul_of_nonneg_left l r], fun ϱ c H H0 c0 h => by
  have k : ϱ ≤ 8 * √(c * ϱ) := le_of_mul_le_mul_right (by linarith [le_of_forall_pos_le_add h]) H0
  by_contra n
  have p : 0 < ϱ := by linarith [not_le.1 n]
  nlinarith [Real.sq_sqrt (show 0 ≤ c * ϱ by positivity), mul_self_le_mul_self p.le k, not_le.1 n]⟩
theorem cone_end : MeanIndependentOfCopySet.{u} ∧ OffStatement.{u} ∧ CommutatorBesideFreeSource.{u} ∧ ConstantsTimesColumns.{u} ∧ ShiftedPointFar.{u} ∧ DistanceToMeanNonexpanding.{u} ∧ ColumnShiftStatement.{u} ∧ MeanOfShiftsStatement.{u} ∧ GradedPointExchangeMap.{u} ∧ MeanStatement.{u} ∧ ConeEndCount.{u} :=
  ⟨exStmt, offStmt, parts_lemma66, colStmt, varStmt, defStmt, parts_lemma68, parts_lemma69, invStmt, meanStmt, parts_lemma63⟩

end TranscendenceDegreeOne.E
