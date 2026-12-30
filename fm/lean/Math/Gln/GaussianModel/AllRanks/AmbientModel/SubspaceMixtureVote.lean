import Gln.GaussianModel.RankTwo.Planes.Shadows.SupermodularFlags
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Nullstellensatz GaussianFoundations.Galois Maass Lin.Sub MeasureTheory Filter Topology Set
open RankTwoForms.Planes.Shadow (total total_apply in_total)

theorem dist_total_le {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {x : GaussianFoundations.Flag α} {X : ℕ → α}
    (a : ∀ k, pair (ind (X k)) (total X k) ≤ pair x (total X k)) (b : ∀ k, pair (ind (X k)) x = ‖x‖ ^ 2) {k : ℕ} (p : 0 < k) :
    dist ((k : ℝ)⁻¹ • total X k) x ≤ rk (⊤ : α) / √k := by
  have key (k : ℕ) : ‖total X k‖ ^ 2 - 2 * k * pair (total X k) x + k ^ 2 * ‖x‖ ^ 2 ≤ k * rk (⊤ : α) := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have c := mul_le_mul_of_nonneg_left (le_pair_add_left (total X k) (ind (X k)) x) (k + 1).cast_nonneg
      have a := a k
      rw [Flag.pair_comm, Flag.pair_comm x] at a; rw [b] at c
      rw [total, Flag.norm_add_sq, norm_ind, Real.sq_sqrt (rk_nonneg _)]
      push_cast at c ⊢; nlinarith [rk_le_top (X k), sq_nonneg ‖x‖]
  rw [← Real.sqrt_mul_self (rk_nonneg (⊤ : α)), ← Real.sqrt_div' _ k.cast_nonneg, mul_div_assoc]
  refine Real.le_sqrt_of_sq_le ((dist_sq_le ..).trans (mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)))
  rw [d2_sq, Flag.norm_smul _ (by positivity), pair_smul_left _ _ (by positivity)]
  convert div_le_div_of_nonneg_right (key k) (sq_nonneg (k : ℝ)) using 1 <;> field_simp

section
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι : Type} [Finite ι] {u : Label L ℝ} {S R T : Set Site} {X Y Z : L.Sub ι} {P : Class L}

structure IsUniformDisjointLabel (u : Label L ℝ) (S R : Set Site) : Prop where
  uniform : u.IsUniform
  shared : S.Countable
  countable : R.Countable
  disjoint : Disjoint S R
  on : u.In (On R)

def subspaceMixtureVote (u : Label L ℝ) (S : Set Site) (X : L.Sub ι) : L.Sub ι := u.integral (shadow S (ind X))

def equalLabelPartition (u : Label L ℝ) (n : ℕ) : Maass.Partition L (Fin (n + 1)) :=
  u.partition (fun t => Fin.ofNat (n + 1) (⌈t * (n + 1)⌉₊ - 1)) fun _ =>
    (Measurable.of_discrete (f := fun j => Fin.ofNat (n + 1) (j - 1))).comp (measurable_mul_const _).nat_ceil .of_discrete

def sortedMixture (u : Label L ℝ) (n : ℕ) (X : ℕ → L.Sub ι) : L.Sub ι := (equalLabelPartition u n).mix fun r => sorted X (n + 1) (r + 1)

theorem sortedMixture_mem {X : ℕ → L.Sub ι} (h : u.In P) (x : ∀ i, P (X i)) (n) : P (sortedMixture u n X) :=
  Partition.In.mix h.partition fun _ => sorted_induction (P ·) P.top P.bot P.sup P.inf (fun i _ => x i) _

theorem map_sortedMixture (φ : Emb L L') (n) (X : ℕ → L.Sub ι) : φ (sortedMixture u n X) = sortedMixture (u.image φ) n fun i => φ (X i) := by
  simp only [sortedMixture, Partition.map_mix, map_sorted (fun X : L.Sub ι => φ X) φ.map_top φ.map_bot φ.map_sup φ.map_inf]; rfl

theorem IsUniformDisjointLabel.image (b : IsUniformDisjointLabel u S R) (j : SitedFieldEmbedding L L') : IsUniformDisjointLabel (u.image j.toEmb) S R :=
  ⟨b.uniform.image _, b.shared, b.countable, b.disjoint, fun V => j.on (b.on V)⟩

variable [Complete L] [Complete L']

theorem exists_isUniformDisjointLabel {k : SubField L} (p : k.HasPackings) (c : S.Countable) : ∃ u R, IsUniformDisjointLabel u S R ∧ u.In k.toClass :=
  let ⟨u, R, w, m, r, d, o⟩ := p.exists_isUniform c; ⟨u, R, ⟨w, c, r, d, o⟩, m⟩

theorem shadow_copy {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (X : L.Sub ι) : shadow S (ind (perm g X)) = shadow S (ind X) := by
  have := shadow_perm (Shadow.lawSupportedIn_ind X) g S
  rw [Site.image_of_fix f, Nullstellensatz.img, map_ind] at this
  exact this.trans (GaussianFoundations.Flag.ext fun t => On.fixed (shadow_on (Shadow.lawSupportedIn_ind X) S t) f)

theorem vote_mixture_perm {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (X : L.Sub ι) : subspaceMixtureVote u S (perm g X) = subspaceMixtureVote u S X := by rw [subspaceMixtureVote, shadow_copy f, subspaceMixtureVote]

theorem vote_mixture_congr_inter {S'} (o : On T X) (e : S ∩ T = S' ∩ T) : subspaceMixtureVote u S X = subspaceMixtureVote u S' X := by
  rw [subspaceMixtureVote, shadow_congr (Shadow.lawSupportedIn_ind X) ((isLat_class _).ind o) e, subspaceMixtureVote]

namespace IsUniformDisjointLabel
variable (b : IsUniformDisjointLabel u S R)
include b

omit [Complete L] in
theorem off (x : On S X) : u.Off X := b.on.off (On.compl x b.disjoint.symm)

theorem hasIntegral (X : L.Sub ι) : u.HasIntegral (shadow S (ind X)) (subspaceMixtureVote u S X) :=
  Label.hasIntegral_flag fun t => b.off (shadow_on (Shadow.lawSupportedIn_ind X) S t)

theorem on_subspaceMixtureVote (X : L.Sub ι) : On (S ∪ R) (subspaceMixtureVote u S X) :=
  (b.hasIntegral X).mem (On.closed _) (fun V => On.inr (b.on V)) fun t => On.inl (shadow_on (Shadow.lawSupportedIn_ind X) S t)

theorem rk_subspaceMixtureVote (X : L.Sub ι) : rk (subspaceMixtureVote u S X) = rk X := by
  rw [b.uniform.rk_eq_mean (b.hasIntegral X) (lawSupportedIn_shadow (Shadow.lawSupportedIn_ind X) S), mean_shadow (Shadow.lawSupportedIn_ind X), mean_ind]

theorem dist_subspaceMixtureVote_le (X Y : L.Sub ι) : dist (subspaceMixtureVote u S X) (subspaceMixtureVote u S Y) ≤ dist X Y := by
  have x := Shadow.lawSupportedIn_ind X
  have y := Shadow.lawSupportedIn_ind Y
  grw [b.uniform.dist_eq_dist (b.hasIntegral X) (b.hasIntegral Y) (lawSupportedIn_shadow x S) (lawSupportedIn_shadow y S), dist_shadow_le x y]
  refine (((integrates_dist ..).unique (RankTwoForms.Planes.Shadow.integrates_Ioc zero_le_one (dist X Y)) fun t => ?_).trans (by simp)).le
  simp only [ind_apply, indicator, mem_Ioc]; split_ifs <;> grind [dist_self]

theorem vote_exc_mixture_le (X Y : L.Sub ι) : exc (subspaceMixtureVote u S X) (subspaceMixtureVote u S Y) ≤ exc X Y := by
  have := b.dist_subspaceMixtureVote_le X Y
  simp only [dist_eq_two_mul_excess, b.rk_subspaceMixtureVote] at this; linarith

theorem vote_mixture_mono (l : X ≤ Y) : subspaceMixtureVote u S X ≤ subspaceMixtureVote u S Y :=
  excess_eq_zero₂.1 (((b.vote_exc_mixture_le X Y).trans (excess_eq_zero₂.2 l).le).antisymm (exc_nonneg ..))

theorem vote_mixture_eq_self_of_on (x : On S X) : subspaceMixtureVote u S X = X :=
  b.uniform.eq (b.hasIntegral X) (Label.hasIntegral_const (b.off x)) fun t m => by
    simp [shadow_eq_self ((isLat_class _).ind x), ind_apply, m.1.not_ge, m.2.le]

theorem vote_dist_self_mixture_le (X : L.Sub ι) : dist X (subspaceMixtureVote u S X) ≤ 2 * distOver S X X := by
  obtain ⟨Z, -, o, d⟩ := SubField.exists_on_dist_le_distOver ⊤ b.shared (X := X) trivial
  linarith [dist_triangle_left X (subspaceMixtureVote u S X) Z, b.vote_mixture_eq_self_of_on o ▸ b.dist_subspaceMixtureVote_le Z X]

theorem rk_inf_le (o : On S Z) (X : L.Sub ι) : rk (X ⊓ Z) ≤ rk (subspaceMixtureVote u S X ⊓ Z) := by
  rw [b.uniform.rk_inf_eq_meanOn (b.hasIntegral X) (lawSupportedIn_shadow (Shadow.lawSupportedIn_ind X) S) (b.off o), ← meanOn_ind]
  exact meanOn_le_shadow (Shadow.lawSupportedIn_ind X) (fun _ => on_univ _) o inter_subset_left

theorem map_subspaceMixtureVote (j : SitedFieldEmbedding L L') (X : L.Sub ι) : j (subspaceMixtureVote u S X) = subspaceMixtureVote (u.image j.toEmb) S (j X) := by
  refine ((b.hasIntegral X).image j).unique ((b.image j).hasIntegral _) fun t => ?_
  have := shadow_img (Shadow.lawSupportedIn_ind X) j S
  rw [Nullstellensatz.img, map_ind] at this; exact (DFunLike.congr_fun this t).symm

theorem dist_sortedMixture_le {g : ℕ → Equiv.Perm Site} (h : Copies S T g) (d : ∀ i, Disjoint R (g i '' T)) (o : On (S ∪ T) X) (n : ℕ) :
    dist (sortedMixture u n fun i => perm (g i) X) (subspaceMixtureVote u S X) ≤ Nat.card ι / √(n + 1) := by
  have on (i) := On.copy o (h.fix i)
  have s (k) := (shadow_spec (Shadow.lawSupportedIn_ind (perm (g k) X)) ((isLat_class _).ind (on k)) S).1
  simp only [shadow_copy (h.fix _)] at s
  have rate := dist_total_le (X := fun i => perm (g i) X) (fun k => (s k).pair_le fun t => by
    rw [total_apply]
    exact sorted_induction (On _ ·) (On _).top (On _).bot (On _).sup (On _).inf (fun i l => On.mono (on i) (union_subset_union_right _
      ((h.shared i).union_left (h.pairwise l.ne')).subset_compl_left)) _) (fun k => (s k).pair_self) n.add_one_pos
  have off (i) : u.Off (perm (g i) X) := b.on.off (On.compl (on i) (b.disjoint.symm.union_right (d i)))
  have i := Label.hasIntegral_flag ((in_total (isLat_class _) off (n + 1)).smul (isLat_class _) (n + 1 : ℝ)⁻¹)
  rw [rk_top, Nat.cast_succ] at rate
  rw [sortedMixture, equalLabelPartition, b.uniform.eq (Label.hasIntegral_mix _ _ fun _ => sorted_induction (u.Off ·) u.Off.top u.Off.bot u.Off.sup u.Off.inf (fun i _ => off i) _) i,
    i.dist_eq (b.hasIntegral X), b.uniform]
  · exact ((setIntegral_le_integral (integrates_dist ..).integrable (.of_forall fun _ => dist_nonneg)).trans_eq (integrates_dist ..).eq).trans rate
  rintro t ⟨p, q⟩
  have : 0 < ⌈t * (n + 1)⌉₊ := by positivity
  have : ⌈t * (n + 1)⌉₊ ≤ n + 1 := Nat.ceil_le.2 (by grw [q]; simp)
  rw [Flag.smul_apply _ (by positivity), total_apply, div_inv_eq_mul, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; congr 1; omega

theorem tendsto_tally {g : ℕ → Equiv.Perm Site} (h : Copies S T g) (d : ∀ i, Disjoint R (g i '' T)) (o : On (S ∪ T) X) :
    Tendsto (fun n => sortedMixture u n fun i => perm (g i) X) atTop (𝓝 (subspaceMixtureVote u S X)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (b.dist_sortedMixture_le h d o)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))

theorem exists_tendsto (X : L.Sub ι) : ∃ g : ℕ → Equiv.Perm Site, (∀ i, ∀ s ∈ S, g i s = s) ∧ (∀ i, On Rᶜ (perm (g i) X)) ∧
    Tendsto (fun n => sortedMixture u n fun i => perm (g i) X) atTop (𝓝 (subspaceMixtureVote u S X)) := by
  obtain ⟨T, t, d, o⟩ := exists_on_union S X
  obtain ⟨g, h, r⟩ := exists_copies ℕ b.shared t b.countable d
  exact ⟨g, h.fix, fun i => On.compl (On.copy o (h.fix i)) (b.disjoint.symm.union_right (r i)), b.tendsto_tally h r o⟩

theorem vote_mixture_mem_subField {F : SubField L} (m : u.In F.toClass) (x : F X) : F (subspaceMixtureVote u S X) :=
  let ⟨_, _, _, l⟩ := b.exists_tendsto X
  (F.closed ι).mem_of_tendsto l (.of_forall (sortedMixture_mem m fun _ => F.perm_mem _ x))

end IsUniformDisjointLabel
end

theorem IsUniformDisjointLabel.vote_bdl_mixture_and_ht_le {L : Lin} [World L] {ι : Type} [Finite ι] {u : Label L ℝ} {S R : Set Site} {X : L.Sub ι} (b : IsUniformDisjointLabel u S R)
    (m : u.In Neutral) (x : Bdl X) : Bdl (subspaceMixtureVote u S X) ∧ ht (subspaceMixtureVote u S X) ≤ ht X := by
  obtain ⟨g, -, r, lim⟩ := RankTwoForms.Planes.Shadow.exists_tendsto_shadow b.shared b.countable b.disjoint X
  set Y := fun i => perm (g i) X
  have i (k : ℕ) := Label.hasIntegral_flag fun t => b.on.off ((in_total (isLat_class _) r k).smul (isLat_class _) (k : ℝ)⁻¹ t)
  refine bdl_and_height_le_of_tendsto (Z := fun k : ℕ => u.integral ⇑((k : ℝ)⁻¹ • total Y k)) (l := atTop) ?_ tendsto_const_nhds (Eventually.frequently ?_)
  · rw [tendsto_iff_dist_tendsto_zero] at lim ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) lim
    rw [(i k).dist_eq (b.hasIntegral X), b.uniform]
    exact (setIntegral_le_integral (integrates_dist ..).integrable (.of_forall fun _ => dist_nonneg)).trans_eq (integrates_dist ..).eq
  filter_upwards [eventually_gt_atTop 0] with k q
  have bd := in_total (X := Y) (isLat_class Bdl) (fun i => (subbundle_perm_iff _).2 x) k
  have s := RankTwoForms.Planes.Shadow.integrates_total Y k ht ht_bot
  simp only [ht_top, ite_self, sub_zero] at s
  have e (t) : ((k : ℝ)⁻¹ • total Y k) t = total Y k (t / (k : ℝ)⁻¹) := by rw [Flag.smul_apply _ (by positivity)]
  have j := s.integrable.comp_div (R := (k : ℝ)⁻¹) (by positivity)
  refine (((i k).congr e).ht_eq m (fun _ => bd _) (b.uniform ▸ j.integrableOn)).imp_right fun h => ?_
  rw [h, b.uniform]
  grw [setIntegral_le_integral j (.of_forall fun _ => ht_nonneg (bd _)), Measure.integral_comp_div fun t => ht (total Y k t), s.eq, smul_eq_mul,
    sum_sorted_le (X := Y) (Bdl ·) ht Bdl.sup Bdl.inf ht_sup_add_inf fun i _ => (subbundle_perm_iff _).2 x, abs_of_pos (by positivity)]
  simp only [Y, ht_perm _ x, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp; rfl

end Grand
