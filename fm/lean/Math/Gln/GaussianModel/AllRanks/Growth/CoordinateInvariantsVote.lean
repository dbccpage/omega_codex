import Gln.GaussianModel.AllRanks.Growth.ModelInvariants
import Gln.GaussianModel.AllRanks.Growth.CodeShortFormula

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Flag GaussianFoundations.Nullstellensatz Maass Lin.Sub Filter Topology Finset

variable {k Ω : Lin} [Tensor k] [Tensor Ω] {B Λ : Type} {S R : Set Site} {s : Finset (B × Λ)} {w η t t' : ℝ} {m d : ℕ}

def TorsionFree (k : Lin) : Prop := ∀ (a : ℤ) (x : Unit → k.M), a ≠ 0 → a • x = 0 → x = 0

theorem TorsionFree.saturated (h : TorsionFree k) (j : SitedFieldEmbedding k Ω) : Saturated Ω := fun X a x n m => by
  let f : Mat Unit Unit := intMat fun _ _ => a
  have app {M : Type} [AddCommGroup M] (x : Unit → M) : f.app x = a • x := by ext; simp [f]
  have z : (ker f : k.Sub Unit) = ⊥ := le_bot_iff.1 fun x m => mem_bot.2 (h a x n (by simpa [app] using m))
  replace z : (ker f : Ω.Sub Unit) = ⊥ := by simpa using congr(j $z)
  have : X = X.comap f := eq_of_le_of_rk_le (fun x m => Lin.Sub.mem_comap.2 (app x ▸ zsmul_mem m a)) <| by
    rw [← rk_exact f (X.comap f), z]; simpa using rk_mono (map_le_iff.2 le_rfl)
  rwa [this, Lin.Sub.mem_comap, app]

variable (e : Formula k B Λ Unit)

@[reducible] def copies (m : ℕ) : Formula k B Λ (Fin m × Unit) :=
  ⟨⟨Fin m × e.Slots, Fin m × e.Frames, Prod.map id e.frame, fun a => e.kind a.2, fun x => e.label x.2⟩,
    (Lin.Sub.pi fun _ : Fin m => e.rel).comap (.pull fun x => x.2.map (x.1, ·) (x.1, ·))⟩

theorem eval_copies (j : SitedFieldEmbedding k Ω) (T g) : (copies e m).eval j T g = Lin.Sub.pi fun b => e.eval j T fun a => g (b, a) := by
  have el (x : Fin m × e.Slots → Ω.M) (y : Fin m × Unit → Ω.M) (b) :
      (fun i : e.Slots ⊕ Unit => Sum.elim x y (i.map (b, ·) (b, ·))) = Sum.elim (fun i => x (b, i)) fun i => y (b, i) := by ext (_ | _) <;> rfl
  ext y
  simp only [Formula.eval, mem_relImage, Lin.Sub.mem_pi, Lin.Sub.Rel, Hom.map_comap, Lax.map_pi, Lin.Sub.mem_comap, Mat.pull_app, el, spread, mem_directSumSub₂]
  exact ⟨fun ⟨x, h, r⟩ b => ⟨_, fun i => h (b, i), r b⟩, fun h => by choose x h r using h; exact ⟨fun i => x i.1 i.2, fun i => h i.1 i.2, r⟩⟩

@[reducible] def codeFormula (m d : ℕ) : Formula k B Λ Unit :=
  ((copies e m).comap (intMat fun b (i : Fin d) => (b.1.1 : ℤ) ^ i.1)).map (valueAt d m)

theorem eval_codeFormula [NeZero m] (j : SitedFieldEmbedding k Ω) (T g) :
    (codeFormula e m d).eval j T g = code ⊤ (fun b => e.eval j T fun a => g (.ofNat m b, a)) m d := by
  rw [Formula.eval_map, Formula.eval_comap, eval_copies, code]
  congr 1; ext x
  simp only [Lin.Sub.mem_comap, Lin.Sub.mem_pi, mem_solutions, Lin.Sub.mem_pow, Lin.Sub.mem_top, implies_true, true_and, Fin.forall_iff, valueAt, intMat_app]
  exact forall₂_congr fun b l => by simp [Fin.ofNat, Nat.mod_eq_of_lt l]

theorem eventually_isStep [Complete Ω] [NeZero m] (c : S.Countable) (r : On S e.rel) (j : SitedFieldEmbedding k Ω) {T} {g₀ : e.Frames → Equiv.Perm Site}
    (p : Placed S e.frame fun x => perm (g₀ (e.frame x)) (e.kernels T x)) : ∀ᶠ g in fresh (Fin m × e.Frames), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ c, IsStep (shadow S (ind (e.eval j T g₀)) t) (fun b => e.eval j T fun a => g (.ofNat m b, a)) m (1 - t) c := by
  obtain ⟨U, u, o⟩ := exists_on_family (e.kernels T)
  filter_upwards [eventually_isFresh (c.union u),
    eventually_all.2 fun b : Fin m => (tendsto_fresh_comp (Prod.mk_right_injective b)).eventually ((tendsto_fresh_mul 1 g₀⁻¹).eventually (p.conj c))] with g f conj t ⟨t0, t1⟩
  set y := shadow S (ind (e.eval j T g₀))
  have same (b) : shadow S (ind (e.eval j T fun a => g (b, a))) = y := by
    obtain ⟨π, fix, h⟩ := conj b
    simp only [one_mul, perm_mul, Pi.inv_apply, perm_inv_perm] at h
    convert shadow_copy fix (e.eval j T g₀) using 3
    simp [Formula.eval, spread, h, On.fixed (j.on r) fix]
  have on (b) : On (S ∪ ⋃ a, g (b, a) '' (S ∪ U)) (e.eval j T fun a => g (b, a)) := (On _).relImage (On.inl (j.on r)) <| (On _).directSumSub_mem fun x =>
    On.inr (On.mono (On.image (On.inr (S := S) (o x)) _) (Set.subset_iUnion (fun a => g (b, a) '' (S ∪ U)) _))
  have spec (b) := same b ▸ (shadow_spec (Shadow.lawSupportedIn_ind _) ((isLat_class _).ind (on b)) S).1
  refine ⟨rk (y t) - y.meanOn (y t), by linarith, by linarith, fun i _ => by rw [← (spec (.ofNat m i)).eq, meanOn_ind, excess_eq_rank_sub_rank_inf₂, inf_comm],
    fun i l => ⟨On _, (spec (.ofNat m i)).mem t, fun b lt => On.mono (on _) (Set.union_subset_union_right _ ?_), fun F h => ?_⟩⟩
  · refine Disjoint.subset_compl_left (Set.disjoint_iUnion_right.2 fun a => ((f.disjoint _).mono_left Set.subset_union_left).union_left
      (Set.disjoint_iUnion_left.2 fun _ => f.pairwise ?_))
    simp [Fin.ext_iff, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt (lt.trans l), lt.ne']
  · have := (spec (.ofNat m i)).max t h
    simp only [meanOn_ind, inf_comm (e.eval ..)] at this
    rw [← (spec (.ofNat m i)).eq, meanOn_ind, excess_eq_rank_sub_rank_inf₂, inf_comm]; linarith

theorem gap_codeFormula [Complete Ω] (z : TorsionFree k) (c : S.Countable) (r : On S e.rel) (j : SitedFieldEmbedding k Ω) {T} {g₀ : e.Frames → Equiv.Perm Site}
    (p : Placed S e.frame fun x => perm (g₀ (e.frame x)) (e.kernels T x)) (pos : 0 < η) (big : 1 ≤ m * η ^ 4) (t0 : 0 ≤ t) (t1 : t' ≤ 1)
    (lo : m * (1 - t' + 2 * η) ≤ d) (hi : d + 1 ≤ m * (1 - t - 2 * η)) : letI y := shadow S (ind (e.eval j T g₀))
    (codeFormula e m (d + 1)).gap j T (y t') ≤ 2 * η + (rk (y t) - rk (y t')) := by
  have : NeZero m := ⟨fun z => by norm_num [z] at big⟩
  have gap : t + 4 * η ≤ t' := by nlinarith [m.cast_nonneg (α := ℝ)]
  obtain ⟨g, a, b⟩ := ((eventually_isStep e (m := m) c r j p).and ((codeFormula e m (d + 1)).eventually_gap j T (shadow S (ind (e.eval j T g₀)) t'))).exists
  obtain ⟨⟨_, h⟩, _, h'⟩ := And.intro (a t ⟨t0, by linarith⟩) (a t' ⟨by linarith, t1⟩)
  rw [← b, eval_codeFormula, dist_eq_excess_add_excess, ← excess_of_ge₂ (Flag.antitone _ (by linarith : t ≤ t')), two_mul, add_assoc]
  exact add_le_add (h'.excess_le_code (z.saturated j) pos (by linarith) big lo) ((excess_triangle₄ ..).trans
    (add_le_add (h.excess_code_le (z.saturated j) pos (by linarith) big (mod_cast hi)) le_rfl))

theorem exists_mix {α : Type} [Fintype α] (Q : Partition k α) (c : S.Countable) (q : Q.In (On Sᶜ)) (e : α → Formula k B Λ Unit)
    (r : ∀ a, On S (e a).rel) (u : ∀ a, Uses s w (e a).toLayout) : ∃ E : Formula k B Λ Unit, Uses s (Fintype.card α * w) E.toLayout ∧
      ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding k Ω) (T) {X : α → Ω.Sub Unit}, (∀ a, On S (X a)) →
        E.gap j T ((Q.image j.toEmb).mix X) ≤ ∑ a, rk (Q a) * (e a).gap j T (X a) := by
  unfold Partition.mix Fintype.card
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => exact ⟨.const ⊥, ⟨nofun, by simp⟩, by simp⟩
  | cons a t n h =>
    obtain ⟨E, v, h⟩ := h
    let A := (e a).image (relOfMat 1 ⊓ (Q a).comap .snd)
    refine ⟨A.sup E, ((u a).sum v).mono le_rfl (by simp; linarith), fun j T X o => ?_⟩
    obtain ⟨U, cu, oq⟩ := exists_on (Q a)
    obtain ⟨g, x, y, z, p⟩ := (((e a).eventually_gap j T (X a)).fresh_inl.and ((E.eventually_gap j T (t.sup fun a => X a ⊓ (Q.image j.toEmb a).pow Unit)).fresh_inr.and
      (((A.sup E).eventually_gap j T ((cons a t n).sup fun a => X a ⊓ (Q.image j.toEmb a).pow Unit)).and
        (eventually_placed cu (e a).frame ((e a).kernels T)).fresh_inl))).exists
    have ev (g) : A.eval j T g = (e a).eval j T g ⊓ (j (Q a)).pow Unit := by rw [Formula.eval_image]; ext; simp [show ∀ (A B : Lin.Sub _ (Unit ⊕ Unit)) x y, (A ⊓ B).Rel x y ↔ A.Rel x y ∧ Sum.elim x y ∈ B from fun _ _ _ _ => Iff.rfl]
    rw [← z, Formula.eval_sup, sup_cons, sum_cons]
    refine (dist_sup_sup ..).trans (add_le_add ?_ (y.trans_le (h j T o)))
    rw [ev, ← x, mul_comm, ← j.rk_eq]
    exact (dist_inf_pow ⟨S, o a, j.on (q a)⟩ ((Apart _).relImage ⟨S, j.on (r a), j.on (q a)⟩ ((Apart _).directSumSub_mem fun x => Indep.symm ⟨U, j.on oq, p.off x⟩))).le

theorem vote_dist_coordInvariant_mixture_le [Complete Ω] {u : Label Ω ℝ} (b : IsUniformDisjointLabel u S R) (X : Ω.Sub Unit) (n : ℕ) :
    dist (subspaceMixtureVote u S X) ((equalLabelPartition u n).mix fun r => shadow S (ind X) ((r + 1) / (n + 1))) ≤
      ∑ r, rk (equalLabelPartition u n r) * (rk (shadow S (ind X) (r / (n + 1))) - rk (shadow S (ind X) ((r + 1) / (n + 1)))) := by
  have on (t) := shadow_on (Shadow.lawSupportedIn_ind X) S t
  have off (t) : (equalLabelPartition u n).Off (shadow S (ind X) t) := fun _ => On.indep (on t) (b.on _) b.disjoint
  have cell : ∀ᵐ t : ℝ ∂u.law, letI r := Fin.ofNat (n + 1) (⌈t * (n + 1)⌉₊ - 1); t ∈ Set.Icc (r / (n + 1) : ℝ) ((r + 1) / (n + 1)) := by
    rw [b.uniform]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ⟨p, q⟩
    have z : 0 < ⌈t * (n + 1)⌉₊ := by positivity
    have : ⌈t * (n + 1)⌉₊ ≤ n + 1 := Nat.ceil_le.2 (by grw [q]; simp)
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.cast_pred z, Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [Nat.le_ceil (t * (n + 1)), Nat.ceil_lt_add_one (by positivity : 0 ≤ t * (n + 1))]
  have lo : ((equalLabelPartition u n).mix fun r => shadow S (ind X) ((r + 1) / (n + 1))) ≤ subspaceMixtureVote u S X :=
    ((Label.hasIntegral_mix _ _ fun _ => b.off (on _)).le_iff (b.hasIntegral X)).2 (cell.mono fun _ h => Flag.antitone _ h.2)
  have hi : subspaceMixtureVote u S X ≤ (equalLabelPartition u n).mix fun r => shadow S (ind X) (r / (n + 1)) :=
    ((b.hasIntegral X).le_iff (Label.hasIntegral_mix _ _ fun _ => b.off (on _))).2 (cell.mono fun _ h => Flag.antitone _ h.1)
  grw [dist_comm, dist_of_le lo, hi, Partition.rk_mix _ fun _ => off _, Partition.rk_mix _ fun _ => off _]
  simp [mul_sub]

theorem rk_equalLabelPartition_le {u : Label k ℝ} (h : u.IsUniform) (n : ℕ) (r) : rk (equalLabelPartition u n r) ≤ (n + 1 : ℝ)⁻¹ := by
  rw [equalLabelPartition, Label.partition_apply, Label.rk_eq, h, MeasureTheory.measureReal_restrict_apply' measurableSet_Ioc]
  refine (MeasureTheory.measureReal_mono (s₂ := Set.Icc (r / (n + 1) : ℝ) ((r + 1) / (n + 1))) ?_ (by simp)).trans_eq ?_
  · rintro t ⟨rfl, p, q⟩
    have z : 0 < ⌈t * (n + 1)⌉₊ := by positivity
    have : ⌈t * (n + 1)⌉₊ ≤ n + 1 := Nat.ceil_le.2 (by grw [q]; simp)
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.cast_pred z, Set.mem_Icc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> linarith [Nat.le_ceil (t * (n + 1)), Nat.ceil_lt_add_one (by positivity : 0 ≤ t * (n + 1))]
  · rw [Real.volume_real_Icc_of_le (by gcongr; simp)]; ring
  · exact (Measurable.of_discrete (f := fun j => Fin.ofNat (n + 1) (j - 1))).comp (measurable_mul_const _).nat_ceil .of_discrete

open Classical in
@[simps] def Rule.mixtureRuleVote (z : TorsionFree k) {u : Label k ℝ} (b : IsUniformDisjointLabel u S R) (r : On S e.rel) : Rule k B Λ Unit where
  val _ _ _ := e.formulaMixtureVote u S
  labels := univ.image fun x => (e.kind (e.frame x), e.label x)
  sites := S ∪ R
  countable := b.shared.union b.countable
  on_val := e.on_formulaMixtureVote b r
  near := by
    refine ⟨4096 * 5 ^ 5 * Fintype.card e.Slots, fun x o => ?_⟩
    have lo := (Nat.lt_floor_add_one (4 * x)).le
    have hi : ⌊4 * x⌋₊ + 1 ≤ 5 * x := by linarith [Nat.floor_le (by positivity : 0 ≤ 4 * x)]
    generalize ⌊4 * x⌋₊ = n at lo hi
    let E (i : Fin (n + 1)) := codeFormula e (4096 * (n + 1) ^ 4) (1024 * (n + 1) ^ 3 * (4 * (n - i) + 1) + 1)
    obtain ⟨F, v, h⟩ := exists_mix (s := univ.image fun x => (e.kind (e.frame x), e.label x)) (w := 4096 * (n + 1) ^ 4 * Fintype.card e.Slots)
      (equalLabelPartition u n) b.shared (fun _ => On.compl (b.on _) b.disjoint) E
      (fun _ => (On S).relComp (On S).relOfMat ((On S).relComp ((On S).relSymm (On S).relOfMat) ((On S).comap ((On S).pi fun _ => r))))
      fun _ => ⟨fun x => mem_image_of_mem _ (mem_univ x.2), by simp [E]⟩
    refine ⟨F, v.mono le_rfl ?_, fun j T => ?_⟩
    · calc _ = 4096 * (n + 1 : ℝ) ^ 5 * Fintype.card e.Slots := by simp; ring
        _ ≤ _ := by grw [hi]; linarith
    obtain ⟨g, p⟩ := (eventually_placed b.shared e.frame (e.kernels T)).exists
    set y := shadow S (ind (e.eval j T g))
    have step (i : Fin (n + 1)) : (E i).gap j T (y ((i + 1) / (n + 1))) ≤ 2 * (8 * (n + 1) : ℝ)⁻¹ + (rk (y (i / (n + 1))) - rk (y ((i + 1) / (n + 1)))) := by
      have : (i : ℝ) ≤ n := mod_cast i.is_le
      have one : 1 ≤ (n + 1 : ℝ) ^ 3 := one_le_pow₀ (by simp)
      refine gap_codeFormula e z b.shared r j p (by positivity) ?_ (by positivity) (by bound) ?_ ?_ <;> push_cast [i.is_le] <;> field_simp <;> nlinarith
    have total : ∑ i : Fin (n + 1), rk (equalLabelPartition u n i) * (rk (y (i / (n + 1))) - rk (y ((i + 1) / (n + 1)))) ≤ (n + 1 : ℝ)⁻¹ := by
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rk_equalLabelPartition_le b.uniform n i)
        (sub_nonneg.2 (rk_mono (Flag.antitone _ (by gcongr; simp))))).trans ?_
      have := sum_range_sub' (fun i => rk (y (i / (n + 1)))) (n + 1)
      rw [sum_range] at this; push_cast at this
      rw [← mul_sum, this]; exact mul_le_of_le_one_right (by positivity) ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))
    have near := vote_dist_coordInvariant_mixture_le (b.image j) (e.eval j T g) n
    rw [← e.vote_mixture_eq_of_placed b.shared r j p, show equalLabelPartition (u.image j.toEmb) n = (equalLabelPartition u n).image j.toEmb from rfl] at near
    simp only [Partition.image_apply, j.rk_eq] at near
    refine (F.gap_le_dist ..).trans ((add_le_add (near.trans total) ((h j T fun _ => shadow_on (Shadow.lawSupportedIn_ind _) S _).trans
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (rk_nonneg _)))).trans ?_)
    simp only [mul_add (rk _), sum_add_distrib, ← sum_mul, Partition.sum_rk, mul_inv]
    have := inv_anti₀ (by positivity) lo
    rw [mul_inv] at this; linarith [show 0 ≤ (n + 1 : ℝ)⁻¹ by positivity]

end Grand.Growth
