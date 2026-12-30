import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.LocalSubspaces
import Gln.GaussianModel.FiniteCovers.ApproximateModules.SmallHeight
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub MeasureTheory Set Filter Topology
variable {L : Lin} [World L] {Z : Flow} {ι : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} {Ω : SubField L}

variable (𝒰 Ω) in
def smalls : Families fun _ : ℕ => L where
  Mem X := (∀ i, Ω (X i) ∧ Bdl (X i)) ∧ Tendsto (fun i => ht (X i)) 𝒰 (𝓝 0)
  top := ⟨fun _ => ⟨Class.top _, Class.top _⟩, by simp [Degrees.ht_top]⟩
  inf h k := ⟨fun i => ⟨Class.inf _ (h.1 i).1 (k.1 i).1, Class.inf _ (h.1 i).2 (k.1 i).2⟩,
    squeeze_zero (fun i => ht_nonneg (Class.inf _ (h.1 i).2 (k.1 i).2)) (fun i => ht_inf_le (h.1 i).2 (k.1 i).2) (by simpa using h.2.add k.2)⟩
  map h := ⟨fun i => (h.1 i).imp (Class.map _) (Class.map _), squeeze_zero (fun i => ht_nonneg (Class.map _ (h.1 i).2)) (fun i => ht_map_le _ (h.1 i).2) h.2⟩
  comap h := ⟨fun i => (h.1 i).imp (Class.comap _) (Class.comap _),
    squeeze_zero (fun i => ht_nonneg (Class.comap _ (h.1 i).2)) (fun i => ht_comap_le _ (h.1 i).2) h.2⟩

instance : (smalls 𝒰 Ω).HasSites :=
  ⟨fun g _ h => ⟨fun i => (h.1 i).imp (Ω.perm_mem g) (Invariant.bdl_perm g), h.2.congr fun i => (Invariant.ht_perm g (h.1 i).2).symm⟩,
    fun _ => Families.supported_of_countable⟩

theorem smalls_top {X : ℕ → L.Sub ι} (h : smalls 𝒰 Ω X) : smalls 𝒰 ⊤ X := ⟨fun i => ⟨trivial, (h.1 i).2⟩, h.2⟩

section
variable (le : (𝒰 : Filter ℕ) ≤ atTop)
include le

theorem exists_smalls {p : ℕ → ℕ → L.Sub ι → Prop} (h : ∀ n : ℕ, ∀ᶠ i in 𝒰, ∃ X, (Ω X ∧ Bdl X) ∧ ht X ≤ 1 / (n + 1) ∧ p n i X) :
    ∃ X N, smalls 𝒰 Ω X ∧ Tendsto N 𝒰 atTop ∧ ∀ᶠ i in 𝒰, p (N i) i (X i) := by
  obtain ⟨N, t, k⟩ := exists_slowly le h
  obtain ⟨X, x⟩ := Eventually.choice (k.mono fun i ⟨X, a, b⟩ => (⟨⟨X, a⟩, b⟩ : ∃ X : {X : L.Sub ι // Ω X ∧ Bdl X}, ht X.1 ≤ 1 / (N i + 1) ∧ p (N i) i X))
  exact ⟨fun i => X i, N, ⟨fun i => (X i).2, squeeze_zero' (.of_forall fun i => ht_nonneg (X i).2.2) (x.mono fun _ => And.left)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)⟩, t, x.mono fun _ => And.right⟩

theorem eventually_of_smalls {p : ℕ → L.Sub ι → Prop} (h : ∀ X, smalls 𝒰 Ω X → ∀ᶠ i in 𝒰, p i (X i)) :
    ∃ δ > 0, ∀ᶠ i in 𝒰, ∀ X, Ω X → Bdl X → ht X ≤ δ → p i X := by
  by_contra n
  obtain ⟨X, _, s, -, k⟩ := exists_smalls (Ω := Ω) le (p := fun _ i X => ¬p i X) fun m =>
    (Ultrafilter.eventually_not.2 fun k => n ⟨1 / (m + 1), by positivity, k⟩).mono (by simp [and_assoc])
  exact (h X s).frequently k

theorem exists_limit_field (near : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, Ω X → Bdl Y → ∃ W, Ω W ∧ Bdl W ∧ dist W X + ht W ≤ dist Y X + Nat.card ι * ht Y) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (Λ : UltraOn 𝒰 (smalls 𝒰 Ω) K), Λ.Termwise ∧ (Integers.Large L → Closure Ω → ApproximateModules.Closed K) := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) le (by simp)
  have rep {ι : Type} [Finite ι] {Y : L'.Sub ι} (n : Neutral Y) (c : Y ∈ closure {Y | ∃ X, (∀ i, Ω (X i)) ∧ Λ.To X Y}) : ∃ X, smalls 𝒰 Ω X ∧ Λ.To X Y := by
    obtain ⟨B, b⟩ := Λ.exists_best (neutral_iff.1 n).1
    obtain ⟨X, N, s, t, k⟩ := exists_smalls (Ω := Ω) le (p := fun n i X => dist X (B i) ≤ 1 / (n + 1)) fun m => by
      have e : (0 : ℝ) < 1 / (m + 1) / 3 := by positivity
      obtain ⟨_, ⟨X, x, t⟩, d⟩ := Metric.mem_closure_iff.1 c _ e
      filter_upwards [(b.lim.tendsto_dist t).eventually_lt_const d, 
        (b.tendsto_ht.const_mul (Nat.card ι : ℝ)).eventually_lt_const ((mul_eq_zero_of_right _ (neutral_iff.1 n).2).trans_lt e)] with i d h
      obtain ⟨W, w, u, l⟩ := near (x i) (b.bdl i)
      exact ⟨W, ⟨w, u⟩, by linarith [dist_nonneg (x := W) (y := X i)], by linarith [dist_triangle_right W (B i) (X i), ht_nonneg u]⟩
    exact ⟨X, s, Λ.to_congr b.lim (squeeze_zero' (.of_forall fun _ => dist_nonneg) k (tendsto_one_div_add_atTop_nhds_zero_nat.comp t))⟩
  let k : SubField L' :=
    { toClass := Neutral ⊓ Λ.cls fun _ => Ω.toClass
      closed := fun ι _ => isClosed_of_closure_subset fun Y c =>
        have n : Neutral Y := closure_minimal (fun _ => And.left) (closed_neutral ι) c
        ⟨n, (rep n (closure_mono (fun _ h => h.2.imp fun _ => And.symm) c)).imp fun _ h => ⟨h.2, fun i => (h.1.1 i).1⟩⟩
      perm_mem := fun g _ ⟨n, _, t, m⟩ => ⟨(neutral_perm g).2 n, _, Λ.to_perm g t, fun i => Ω.perm_mem g (m i)⟩ }
  have ex {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : ∃ Y, smalls 𝒰 Ω X → Λ.To X (k.incl Y) := by
    by_cases s : smalls 𝒰 Ω X; swap; exact ⟨⊤, by simp [s]⟩
    have t := Λ.to_lim (X := X) (.of_ht_le (C := 1) ((s.2.eventually_le_const one_pos).mono fun i l => ⟨(s.1 i).2, by simpa⟩))
    obtain ⟨Y, e⟩ := k.exists_incl ⟨neutral_iff_le.2 (t.ht_le_of_tendsto (.of_forall fun i => ⟨(s.1 i).2, by simp⟩) s.2), X, t, fun i => (s.1 i).1⟩
    exact ⟨Y, fun _ => e ▸ t⟩
  choose lim t using @ex
  have eq {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} {Y} (s : smalls 𝒰 Ω X) (h : Λ.To X (k.incl Y)) : lim X = Y := k.incl.eq_iff.1 ((t X s).unique h)
  exact ⟨k.lin, inferInstance, inferInstance, ⟨lim, fun Y =>
    (rep (k.incl_mem Y).1 (subset_closure ((k.incl_mem Y).2.imp fun _ => And.symm))).imp fun _ h => ⟨h.1, eq h.1 h.2⟩,
    fun a b => eq (Families.inf _ a b) (by simpa using Λ.to_inf (t _ a) (t _ b)), fun f _ a => eq (Families.map _ a) (by simpa using Λ.to_map f (t _ a)),
    fun f _ a => eq (Families.comap _ a) (by simpa using Λ.to_comap f (t _ a)), fun a => by simpa using Λ.tendsto_rk (t _ a)⟩,
    ⟨fun g _ a => (eq (Families.perm_mem _ g a) (by simpa using Λ.to_perm g (t _ a))).symm⟩,
    fun _ h => ApproximateModules.closed_small Integers.Large.swaps h.const h.closed Λ fun _ => and_congr_right' (exists_congr fun _ => and_comm)⟩

end

namespace Probes
variable [Sheaves L] [Places L] (D : Probes L Z) {X : ℕ → L.Sub ι}

def red (X : ℕ → L.Sub ι) (ξ : Index L) : (D.loc ξ).Sub ι := redAt _ _ (X ξ.i)

variable {D}

theorem locals_smalls (h : smalls D.𝒰 Ω X) : D.locals ⊤ (D.red X) := locals_red (smalls_top h).1

theorem Pt.lim_tracks (x : D.Pt) {H : ℕ → ℝ} {W : ℕ → ∀ (v : L.Place) a, (Loc v a).Sub ι} (h : ∀ i, Tracks (H i) (X i) (W i)) (t : Tendsto H D.𝒰 (𝓝 0))
    (s : smalls D.𝒰 ⊤ X) (w : D.locals ⊤ fun ξ => W ξ.i ξ.v _) : x.Λ.lim (D.red X) = x.Λ.lim fun ξ => W ξ.i ξ.v _ := by
  refine ((x.Λ.lim_eq_iff w (locals_smalls s)).2 (Tendsto.mono_left ?_ x.le)).symm
  refine Metric.tendsto_nhds.2 fun ε e => most_iff.2 fun η q => few_of_integral_le e ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ (p : 0 < τ)
  filter_upwards [t.eventually_le_const (u := ε * η * τ) (by positivity)] with i l
  obtain ⟨δ, int, n, le, k⟩ := (h i).hasTotalLengthLeCost_dist_of_tracks
  have b : ∀ᵐ v, ‖order (D.P i).J v * (δ v / order (D.P i).J v)‖ ≤ δ v := n.mono fun v (n : 0 ≤ δ v) => by
    by_cases z : order (D.P i).J v = 0 <;> simp [z, n, mul_div_cancel₀, abs_of_nonneg n]
  have j := int.mono' ((measurable_order _).aemeasurable.mul (int.aemeasurable.div (measurable_order _).aemeasurable)).aestronglyMeasurable b
  refine ⟨fun v => δ v / order (D.P i).J v / τ, .div_const ?_ _, ?_, ?_⟩
  · refine (integrable_withDensity_iff_integrable_smul' (measurable_order _).ennreal_ofReal (by simp)).2 ?_
    simpa [order_nonneg] using! j
  · rw [integral_div, integral_weight, div_le_iff₀ p]
    linarith [le_of_abs_le (norm_integral_le_of_norm_le int b), ht_nonneg (s.1 i).2]
  · filter_upwards [(D.P i).ae_good, (D.P i).ae_of (Eventually.and n k)] with v g ⟨n, k⟩
    refine ⟨div_nonneg (div_nonneg n g.pos.le) p.le, fun d => ?_⟩
    rw [div_div, mul_comm, le_div_iff₀' (mul_pos p g.pos)]
    exact le_trans (mul_le_mul_of_nonneg_left (by simpa [red] using d) (mul_pos p g.pos).le) (k g.regular _ (mul_pos p g.pos))

theorem Pt.exists_emb (x : D.Pt) {K : Lin} [Tensor K] (Λ : UltraOn D.𝒰 (smalls D.𝒰 (⊤ : SubField L)) K) [Λ.Termwise] :
    ∃ e : SitedFieldEmbedding K x.K, ∀ {ι : Type} [Finite ι] {X : ℕ → L.Sub ι}, smalls D.𝒰 ⊤ X → e (Λ.lim X) = x.Λ.lim (D.red X) := by
  have r {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} (s : smalls D.𝒰 ⊤ X) : rk (x.Λ.lim (D.red X)) = rk (Λ.lim X) :=
    tendsto_nhds_unique (x.Λ.tendsto_rk (locals_smalls s)) (by simpa [red, Function.comp_def] using (Λ.tendsto_rk s).comp (D.tendsto_i.mono_left x.le))
  have inf {ι : Type} [Finite ι] {X Y : ℕ → L.Sub ι} (s : smalls D.𝒰 ⊤ X) (t : smalls D.𝒰 ⊤ Y) :
      x.Λ.lim (D.red fun i => X i ⊓ Y i) = x.Λ.lim (D.red X) ⊓ x.Λ.lim (D.red Y) :=
    (x.lim_tracks (fun i => (Tracks.leaf (s.1 i).2).inf (.leaf (t.1 i).2)) (by simpa using s.2.add t.2) (Families.inf _ s t)
      (Families.inf _ (locals_smalls s) (locals_smalls t))).trans (x.Λ.lim_inf (locals_smalls s) (locals_smalls t))
  have ex {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ W, ∀ X, smalls D.𝒰 ⊤ X → Λ.lim X = Y → W = x.Λ.lim (D.red X) := by
    obtain ⟨Y, t, rfl⟩ := Λ.surjective Y
    refine ⟨x.Λ.lim (D.red Y), fun X s e => dist_eq_zero.1 ?_⟩
    rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← inf t s, r (Families.inf _ t s), r s, r t, Λ.lim_inf t s, e]; simp
  choose φ e using @ex
  have e {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} (s : smalls D.𝒰 ⊤ X) := e _ X s rfl
  refine ⟨⟨⟨.mk' φ (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => ?_⟩, fun g X => ?_⟩, e⟩ <;> obtain ⟨X, s, rfl⟩ := Λ.surjective X <;>
    have l := locals_smalls s
  · obtain ⟨Y, t, rfl⟩ := Λ.surjective Y
    rw [← Λ.lim_inf s t, e (Families.inf _ s t), e s, e t, inf s t]
  · rw [← Λ.lim_map f s, e (Families.map _ s), e s, ← x.Λ.lim_map f l]
    exact x.lim_tracks (fun i => (Tracks.leaf (s.1 i).2).map f) s.2 (Families.map _ s) (Families.map _ l)
  · rw [← Λ.lim_comap f s, e (Families.comap _ s), e s, ← x.Λ.lim_comap f l]
    exact x.lim_tracks (fun i => (Tracks.leaf (s.1 i).2).comap f) s.2 (Families.comap _ s) (Families.comap _ l)
  · exact (congrArg rk (e s)).trans (r s)
  · change φ _ = perm g (φ _)
    rw [← Λ.lim_perm g s, e (Families.perm_mem _ g s), e s, ← x.Λ.lim_perm g l]; unfold red; simp only [perm_redAt]

end Probes
end FiniteCoverTheory.Shadows
