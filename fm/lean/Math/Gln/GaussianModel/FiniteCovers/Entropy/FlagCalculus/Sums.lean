import Gln.GaussianModel.FiniteCovers.Entropy.FlagCalculus.Transport

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives ProbabilityTheory Function Rules

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} {α β κ₀ κ₁ : Type*}

namespace Model
variable (M : Model G Ω) (k : Ω → α) (k' : Ω → β) (k₀ : Ω → κ₀) (k₁ : Ω → κ₁) (γ : Equiv.Perm Ω) (s t : ℝ)

section
variable [Fintype Ω]

theorem norm_flag_sq : ‖M.flag k‖ ^ 2 = ent k := sq_of_law (M.law_flag k) (ent_nonneg k)
theorem norm_flag : ‖M.flag k‖ = √(ent k) := by simp [← M.norm_flag_sq]

end

abbrev fintype : Fintype Ω := @Fintype.ofFinite _ M.finite

@[simp] theorem mean_flag : (M.flag k).mean = 0 := let := M.fintype; mean_of_law (M.law_flag k)
@[simp] theorem mean_total : (M.total t).mean = 0 := let := M.fintype; mean_of_law (M.law_total t)
@[simp] theorem mean_neg : (M.neg k).mean = 0 := by simp [neg]

section
variable [Fintype Ω] {k k'}

theorem pair_flag_of_factors (h : k.FactorsThrough k') : pair (M.flag k) (M.flag k') = ent k := by
  obtain ⟨y, -, -, -, -, j, a, -⟩ := M.exists_part k' k
  rw [M.flag_congr (k := k') (k' := fun x => (k' x, k x)) (by simpa using fun _ _ e => h e), ← a, add_comm, Flag.pair_comm, pair_add_self,
    Flag.pair_comm, pair_of_joint j]
  simp [norm_flag_sq]

theorem d2_flag_of_factors (h : k.FactorsThrough k') : d2 (M.flag k) (M.flag k') = √(given k' k) := by
  rw [d2_eq, norm_flag_sq, norm_flag_sq, M.pair_flag_of_factors h, given_of_factors h]; ring_nf

theorem joint_flag_of_info (h : info k k' = 0) : joint (M.flag k) (M.flag k') = (M.flag k).law.prod (M.flag k').law := by
  obtain ⟨y, -, -, -, -, j, -, d⟩ := M.exists_part k k'
  rwa [d2_eq_zero.1 ((d.trans (by simp [h])).antisymm (d2_nonneg ..))] at j

theorem flag_add_of_info (h : info k k' = 0) : M.flag k + M.flag k' = M.flag fun x => (k x, k' x) := by
  obtain ⟨y, -, -, -, -, -, a, d⟩ := M.exists_part k k'
  rwa [d2_eq_zero.1 ((d.trans (by simp [h])).antisymm (d2_nonneg ..))] at a

end

private theorem along_of (h : M.neg id = M.hidden id) (e : M.neg k = M.hidden k) : Along (M.total 1) (M.total (-1)) (M.flag k) := by
  let := M.fintype
  rw [total_one]; constructor
  · simpa [← h, neg] using sq_of_law (M.law_hidden id) (given_nonneg ..)
  have a := sq_of_law (M.law_hidden k) (given_nonneg ..)
  have b := sq_of_law (M.law_hidden fun _ => ()) (given_nonneg ..)
  rw [← total_eq_hidden, given_const] at b; rw [← e, neg, Flag.norm_add_sq, norm_flag_sq, given_id_eq] at a
  rw [M.pair_flag_of_factors (injective_id.factorsThrough k)]; linarith

private theorem whole_neg {T} (k : States T → α) : (whole G T).neg k = (whole G T).hidden k := by
  rw [neg, whole_flag, whole_total, whole_hidden, G.flag_add_neg]

theorem neg_eq_hidden : M.neg k = M.hidden k := by
  let := M.fintype
  obtain ⟨T, l, rfl⟩ := M.exists_whole
  rw [neg, total_eq_hidden, hidden_restrict, hidden_restrict, ← whole_neg, ← whole_neg, flag_restrict, neg, neg,
    (along_of _ _ (whole_neg _) (whole_neg _)).assoc (along_of _ _ (whole_neg _) (whole_neg _)), flag_add_of_info]
  · exact congrArg (· + _) (flag_congr _ (by simp))
  · exact ((info_mono (by simp +contextual [FactorsThrough]) (by simp [FactorsThrough])).trans l.info_rest.le).antisymm (info_nonneg ..)

theorem neg_restrict (l : Lens Ω A) (k : A → α) : (M.restrict l).neg k = M.neg fun x => (k (l.get x), l.rest x) := by
  rw [neg_eq_hidden, neg_eq_hidden, hidden_restrict]

variable {k k'} in
theorem joint_flag_neg (h : k.FactorsThrough k') : joint (M.flag k) (M.neg k') = (M.flag k).law.prod (M.neg k').law := by
  rw [neg_eq_hidden, M.joint_hidden h]

theorem total_opposite : M.total 1 + M.total (-1) = 0 := (M.along_of id (M.neg_eq_hidden _) (M.neg_eq_hidden _)).1

@[simp] theorem total_zero : M.total 0 = 0 := line_zero
theorem total_add : M.total (s + t) = M.total s + M.total t := by simpa only [← total_eq_line] using (line_linear M.total_opposite).1 s t

variable {s} in
theorem smul_total (h : 0 ≤ s) : s • M.total t = M.total (s * t) := by
  simpa only [← total_eq_line] using ((line_linear M.total_opposite).2 s h t).symm

namespace Parallel
variable {M} {y z : L.SubspaceFlag}

theorem along (a : M.Parallel y) : Along (M.total 1) (M.total (-1)) y := ⟨M.total_opposite, a⟩
theorem add (a : M.Parallel y) (b : M.Parallel z) : M.Parallel (y + z) := (a.along.add b.along).2
theorem smul (a : M.Parallel y) (c : ℝ) : M.Parallel (c • y) := (a.along.smul c).2

theorem gate (a : M.Parallel y) (γ) : M.Parallel (M.gate γ • y) := by
  rwa [Parallel, ← M.gate_smul_total γ 1, ← M.gate_smul_total γ (-1), pair_aut, pair_aut]

theorem pair_total (a : M.Parallel y) (t) : pair y (M.total t) = t * pair y (M.total 1) := by
  simpa only [← total_eq_line] using a.along.pair_line t

theorem pair_add (a : M.Parallel y) (b : M.Parallel z) (t) : pair (y + z) (M.total t) = pair y (M.total t) + pair z (M.total t) := by
  simpa only [← total_eq_line] using a.along.pair_add b.along t

theorem pair_add_total (a : M.Parallel y) (b : M.Parallel z) (t) : pair y (z + M.total t) = pair y z + pair y (M.total t) := by
  simpa only [← total_eq_line] using a.along.pair_add_line b.along t

theorem add_total (a : M.Parallel y) (b : M.Parallel z) (s t) : y + M.total s + (z + M.total t) = y + z + M.total (s + t) := by
  simpa only [← total_eq_line] using a.along.add_shift b.along s t

theorem d2_add_total (a : M.Parallel y) (b : M.Parallel z) (t) : d2 (y + M.total t) (z + M.total t) = d2 y z := by
  simpa only [← total_eq_line] using a.along.d2_shift b.along t

end Parallel

theorem parallel_flag : M.Parallel (M.flag k) := (M.along_of k (M.neg_eq_hidden _) (M.neg_eq_hidden _)).2
theorem parallel_total : M.Parallel (M.total t) := by rw [total_eq_line]; exact (along_line M.total_opposite t).2
theorem parallel_neg : M.Parallel (M.neg k) := (M.parallel_flag k).add (M.parallel_total _)

variable {k k'} in
theorem neg_congr (e : ∀ x y, k x = k y ↔ k' x = k' y) : M.neg k = M.neg k' := by rw [neg, neg, M.flag_congr e]

@[simp] theorem flag_const (a : α) : (M.flag fun _ => a) = 0 := by let := M.fintype; simpa using M.norm_flag fun _ => a
@[simp] theorem neg_const (a : α) : (M.neg fun _ => a) = M.total (-1) := by simp [neg]

variable {k} in
theorem flag_of_injective (h : Injective k) : M.flag k = M.total 1 := (M.flag_congr fun _ _ => h.eq_iff).trans M.total_one.symm

variable {k} in
theorem neg_of_injective (h : Injective k) : M.neg k = 0 := by rw [neg, M.flag_of_injective h, total_opposite]

theorem neg_add_total : M.neg k + M.total 1 = M.flag k := by simpa [neg] using (M.parallel_flag k).along.cancel (-1)
theorem flag_add_neg : M.flag k + M.neg k' = M.flag k + M.flag k' + M.total (-1) := (M.parallel_flag k).along.assoc (M.parallel_flag k').along
theorem neg_add_flag : M.neg k + M.flag k' = M.flag k + M.neg k' := by rw [add_comm, flag_add_neg, flag_add_neg, add_comm (M.flag k)]
@[simp] theorem d2_neg : d2 (M.neg k) (M.neg k') = d2 (M.flag k) (M.flag k') := (M.parallel_flag k).d2_add_total (M.parallel_flag k') _

variable [Fintype Ω]

theorem law_neg : (M.neg k).law = gaussianReal 0 (given id k).toNNReal := by rw [neg_eq_hidden, law_hidden]
theorem norm_neg : ‖M.neg k‖ = √(given id k) := by simp [← sq_of_law (M.law_neg k) (given_nonneg ..)]

theorem pair_flag_total : pair (M.flag k) (M.total t) = t * ent k := by
  rw [(M.parallel_flag k).pair_total, total_one, M.pair_flag_of_factors (injective_id.factorsThrough k)]

theorem pair_total : pair (M.total s) (M.total t) = s * t * ent (id : Ω → Ω) := by
  rw [(M.parallel_total s).pair_total, total_one, Flag.pair_comm, pair_flag_total]; ring

theorem pair_neg_total : pair (M.neg k) (M.total t) = -t * given id k := by
  rw [neg, (M.parallel_flag k).pair_add (M.parallel_total _), pair_flag_total, pair_total, given_id_eq]; ring

theorem pair_flag_neg : pair (M.flag k) (M.neg k') = pair (M.flag k) (M.flag k') - ent k := by
  rw [neg, (M.parallel_flag k).pair_add_total (M.parallel_flag k'), pair_flag_total]; ring

theorem pair_neg : pair (M.neg k) (M.neg k') = pair (M.flag k) (M.flag k') - ent k - ent k' + ent (id : Ω → Ω) := by
  refine ((M.parallel_neg k).pair_add_total (M.parallel_flag k') _).trans ?_
  rw [pair_neg_total, Flag.pair_comm, pair_flag_neg, Flag.pair_comm, given_id_eq]; ring

theorem exists_chart {ι : Type} [Fintype ι] {A : ι → Type} (e : Ω ≃ ∀ i, A i) : ∃ q : (ι → ℝ) → L.SubspaceFlag,
    (∀ c, (q c).In (C ·) ∧ (q c).In (On G.sites ·) ∧ (q c).law = gaussianReal 0 (∑ i, c i ^ 2 * ent (e · i)).toNNReal) ∧
    (∀ c c', q (c + c') = q c + q c' ∧ pair (q c) (q c') = ∑ i, c i * c' i * ent (e · i)) ∧ (∀ c, ∀ t ≥ (0 : ℝ), q (t • c) = t • q c) ∧
    ∀ S : Set ι, q (S.indicator 1) = M.flag (fun x => S.domRestrict (e x)) ∧ q (-Sᶜ.indicator 1) = M.neg fun x => S.domRestrict (e x) := by
  classical
  let l (i) : Lens Ω (A i) := (Lens.ofEquiv e).trans (.apply i)
  have : ∀ i, Fintype (A i) := fun i => (M.restrict (l i)).fintype
  have := fun i => (M.restrict (l i)).nonempty; have := M.nonempty
  obtain ⟨P, r, w⟩ := exists_pi G A
  obtain ⟨δ, h⟩ := exists_moves (M.restrict (.ofEquiv e)) P
  obtain ⟨q, -, law, add, smul, le, mem⟩ := exists_sum (f := fun i => (M.restrict (l i)).total) (τ := G.gate δ) (n := fun i => ent (e · i))
    (U := fun i => G.sitesOf ({r i} : Finset _)) (fun i j n => G.disjoint_sitesOf (by simpa))
    (fun i t => by have := sited_total _ (w i).1 (w i).2 t; rwa [← (h.restrict _).total] at this) (fun _ => ent_nonneg _)
    (fun i t => by rw [law_total, ← (l i).uniform.ent_eq]; rfl) (fun i => total_add _) (fun i s p t => (smul_total _ t p).symm) .univ
  have sq (c) := sq_of_law (law c) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ent_nonneg _))
  have pos (S : Set ι) : q (S.indicator 1) = M.flag fun x => S.domRestrict (e x) := by
    refine eq_of_le (sq _).le ?_ ((Finset.sum_le_sum fun i _ => ?_).trans (le ..))
    · rw [norm_flag_sq]; refine (ent_pi_le _).trans_eq ((Finset.sum_set_coe (f := fun i => ent (e · i)) S).trans ?_)
      simp [Set.indicator_apply, Finset.sum_ite, Set.filter_mem_univ_eq_toFinset]
    by_cases m : i ∈ S; swap; · simp [m]
    simp only [Set.indicator_of_mem m, Pi.one_apply, one_pow, one_mul, total_one]
    exact (M.pair_flag_of_factors fun _ _ f => congrFun f ⟨i, m⟩).ge
  have neg : q (-1) = M.total (-1) := by
    refine eq_of_le (sq _).le ?_ ((Finset.sum_le_sum fun i _ => ?_).trans (le ..))
    · rw [← Flag.pair_self, pair_total, ent_congr (k := id) (k' := e) (by simp)]; simpa using ent_pi_le e
    · rw [Pi.neg_apply, Pi.one_apply, ← neg_const _ (), neg_restrict, pair_neg_total, given_id_rest (fun _ => ()), given_const, ← (l i).uniform.ent_eq id]
      simp [l]
  refine ⟨q, fun c => ⟨mem _ C.ample.closed (fun _ => const_total _) c, mem _ (On.closed _) (fun _ => on_total _) c, law c⟩,
    fun c c' => ⟨add c c', ?_⟩, smul, fun S => ⟨pos S, ?_⟩⟩
  · have := Flag.norm_add_sq (q c) (q c')
    simp only [← add c c', sq, Pi.add_apply, add_sq, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this ⊢; linarith
  · rw [Model.neg, ← pos, ← neg, ← add, Set.indicator_compl, neg_sub, sub_eq_add_neg]

end Model
end FiniteCoverTheory.Entropy
