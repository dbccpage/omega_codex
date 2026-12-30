import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence IsUltrametricDist

def isOneRelatorProPGroup (p : ℕ) {ι O : Type} [Group O] [TopologicalSpace O] (y : ι → O) (w : FreeGroup ι) : Prop := FreeGroup.lift y w = 1 ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ a : ι → P, FreeGroup.lift a w = 1 → ∃! t : O →* P, IsLocallyConstant t ∧ t ∘ y = a

theorem map_freeGroup_lift {ι G H : Type} [Group G] [Group H] (f : G →* H) (a : ι → G) (w : FreeGroup ι) :
    f (FreeGroup.lift a w) = FreeGroup.lift (f ∘ a) w :=
  DFunLike.congr_fun (show f.comp (FreeGroup.lift a) = FreeGroup.lift (f ∘ a) by ext i; simp) w

theorem denseRange_freeGroup_lift_of_oneRelator {p : ℕ} [Fact p.Prime] {ι O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O]
    [TotallyDisconnectedSpace O] {x : ι → O} {w : FreeGroup ι} (hp : ∀ N : Subgroup O, IsOpen (N : Set O) → N.Normal → ∃ e, N.index = p ^ e)
    (hs : isOneRelatorProPGroup p x w) : DenseRange (FreeGroup.lift x) := by
  change Dense ((FreeGroup.lift x).range : Set O)
  rw [FreeGroup.range_lift_eq_closure, dense_iff_inter_open]
  rintro W hW ⟨a, ha⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun y => a * y) ⁻¹' W) (hW.preimage (by fun_prop)) (by simpa using ha)
  obtain ⟨e, he⟩ := hp U.toOpenSubgroup U.isOpen' U.isNormal'
  set N : Subgroup O := U.toOpenSubgroup.toSubgroup with hN
  haveI : N.Normal := U.isNormal'
  have hcard : Nat.card (O ⧸ N) = p ^ e := he
  haveI : Finite (O ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hP : IsPGroup p (O ⧸ N) := IsPGroup.of_card hcard
  set q := QuotientGroup.mk' N with hq
  set K : Subgroup (O ⧸ N) := (Subgroup.closure (Set.range x)).map q with hK
  let y : ι → K := fun i => ⟨q (x i), Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  have hr : FreeGroup.lift (q ∘ x) w = 1 := by rw [← map_freeGroup_lift, hs.1, map_one]
  have hr' : FreeGroup.lift y w = 1 := by
    apply K.subtype_injective
    rw [map_freeGroup_lift, map_one]; exact hr
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := hs.2 K (hP.to_subgroup K) _ hr'
  have hql : IsLocallyConstant q := by
    haveI : DiscreteTopology (O ⧸ N) := QuotientGroup.discreteTopology U.isOpen'
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have : K.subtype.comp t = q := by
    refine (hs.2 _ hP _ hr).unique ⟨t1.comp K.subtype, ?_⟩ ⟨hql, rfl⟩
    funext i; exact congrArg Subtype.val (congrFun t2 i)
  have ha' : q a ∈ K := by rw [← this]; exact (t a).2
  obtain ⟨b, hb, hab⟩ := ha'
  have : a⁻¹ * b ∈ N := QuotientGroup.eq.1 hab.symm
  exact ⟨b, by simpa using hU this, hb⟩

theorem exists_continuous_extension_freeGroup_lift {p : ℕ} [Fact p.Prime] {ι O : Type} [Group O] [TopologicalSpace O] {x : ι → O} {w : FreeGroup ι}
    (hs : isOneRelatorProPGroup p x w) (N : ℕ → Subgroup (FreeGroup ι)) [∀ n, (N n).Normal] (ha : Antitone N)
    (hf : ∀ n, Finite (FreeGroup ι ⧸ N n) ∧ IsPGroup p (FreeGroup ι ⧸ N n)) (hr : ∀ n, w ∈ N n)
    {R : Type} [MetricSpace R] [CompleteSpace R] (c : FreeGroup ι → R) (δ : ℕ → ℝ) (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hc : ∀ n f g, f⁻¹ * g ∈ N n → dist (c f) (c g) ≤ δ n) :
    ∃ L : O → R, Continuous L ∧ ∀ f, L (FreeGroup.lift x f) = c f := by
  have hu := fun n => haveI := (hf n).1
    hs.2 _ (hf n).2 (QuotientGroup.mk' (N n) ∘ FreeGroup.of)
      (by rw [← map_freeGroup_lift, FreeGroup.lift_of_apply]; exact (QuotientGroup.eq_one_iff _).2 (hr n))
  choose t ht using fun n => (hu n).exists
  have h1 : ∀ n f, t n (FreeGroup.lift x f) = QuotientGroup.mk f := by
    intro n f
    rw [map_freeGroup_lift, (ht n).2, ← map_freeGroup_lift, FreeGroup.lift_of_apply]; rfl
  have h2 : ∀ m n, m ≤ n → ∀ a f, t n a = QuotientGroup.mk f → t m a = QuotientGroup.mk f := by
    intro m n hmn a f haf
    let j : FreeGroup ι ⧸ N n →* FreeGroup ι ⧸ N m := QuotientGroup.map _ _ (MonoidHom.id _) (ha hmn)
    have : t m = j.comp (t n) := by
      refine (hu m).unique (ht m) ⟨(ht n).1.comp j, ?_⟩
      funext i; exact (congrArg j (congrFun (ht n).2 i)).trans rfl
    rw [this, MonoidHom.comp_apply, haf]; rfl
  have h3 : ∀ a, ∃ L, ∀ n f, t n a = QuotientGroup.mk f → dist L (c f) ≤ δ n := by
    intro a
    choose s hs' using fun n => QuotientGroup.mk_surjective (t n a)
    have k : ∀ n m f, n ≤ m → t n a = QuotientGroup.mk f → dist (c (s m)) (c f) ≤ δ n := fun n m f hnm e =>
      hc n _ _ (QuotientGroup.eq.1 ((h2 n m hnm a _ (hs' m).symm).symm.trans e))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => c (s n)) δ
      (fun n m hnm => by rw [dist_comm]; exact k n m _ hnm (hs' n).symm) hδ)
    refine ⟨L, fun n f e => le_of_tendsto (hL.dist tendsto_const_nhds) ?_⟩
    filter_upwards [Filter.eventually_ge_atTop n] with m hm using k n m f hm e
  choose L hL using h3
  refine ⟨L, ?_, fun f => ?_⟩
  · refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨f, e⟩ := QuotientGroup.mk_surjective (t n a)
    filter_upwards [(ht n).1.eventually_eq a] with b hb
    have := hL a n f e.symm
    have := hL b n f (hb.trans e.symm)
    have := dist_triangle_right (L b) (L a) (c f)
    linarith
  · exact dist_le_zero.1 (ge_of_tendsto' hδ fun n => hL _ n f (h1 n f))

@[ext] structure heisenbergGroupOver (R : Type) [CommRing R] where
  a : R
  b : R
  c : R

instance heisenberg_group_instance (R : Type) [CommRing R] : Group (heisenbergGroupOver R) where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, u.a * u.b - u.c⟩
  mul_assoc u v w := heisenbergGroupOver.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    change u.c + v.c + u.a * v.b + w.c + (u.a + v.a) * w.b = u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b); ring)
  one_mul u := heisenbergGroupOver.ext (zero_add _) (zero_add _) (by change 0 + u.c + 0 * u.b = u.c; ring)
  mul_one u := heisenbergGroupOver.ext (add_zero _) (add_zero _) (by change u.c + 0 + u.a * 0 = u.c; ring)
  inv_mul_cancel u := heisenbergGroupOver.ext (neg_add_cancel _) (neg_add_cancel _) (by change u.a * u.b - u.c + u.c + -u.a * u.b = 0; ring)

section
variable {R : Type} [CommRing R] (u v : heisenbergGroupOver R)
theorem heisenberg_mul : u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl
theorem heisenberg_inv : u⁻¹ = ⟨-u.a, -u.b, u.a * u.b - u.c⟩ := rfl
theorem heisenberg_conj : u * v * u⁻¹ = ⟨v.a, v.b, v.c + (u.a * v.b - v.a * u.b)⟩ := by
  ext <;> simp only [heisenberg_mul, heisenberg_inv] <;> ring
theorem heisenberg_commutator : u * v * u⁻¹ * v⁻¹ = ⟨0, 0, u.a * v.b - v.a * u.b⟩ := by
  ext <;> simp only [heisenberg_mul, heisenberg_inv] <;> ring
theorem heisenberg_pow (n : ℕ) : u ^ n = ⟨n * u.a, n * u.b, n * u.c + n.choose 2 * (u.a * u.b)⟩ := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ' n 1]
    ext <;> simp only [heisenberg_mul, Nat.choose_one_right] <;> push_cast <;> ring
def heisenbergAbelianHom : Multiplicative (R × R) →* heisenbergGroupOver R where
  toFun z := ⟨0, z.toAdd.1, z.toAdd.2⟩
  map_one' := rfl
  map_mul' y z := by simp [heisenberg_mul]
end

section
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
def heisenbergCongruenceSubgroup (s t : ℝ) (h0 : 0 ≤ s) (ht : s * s ≤ t) : Subgroup (heisenbergGroupOver R) where
  carrier := {g | ‖g.a‖ ≤ s ∧ ‖g.b‖ ≤ s ∧ ‖g.c‖ ≤ t}
  one_mem' := ⟨norm_zero.trans_le h0, norm_zero.trans_le h0, norm_zero.trans_le ((mul_self_nonneg s).trans ht)⟩
  mul_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨ultrametric_norm_add_le_of_le_of_le a1 b1, ultrametric_norm_add_le_of_le_of_le a2 b2, ultrametric_norm_add_le_of_le_of_le (ultrametric_norm_add_le_of_le_of_le a3 b3) ((norm_mul_le_mul_of_le_of_le a1 b2).trans ht)⟩
  inv_mem' := fun ⟨a1, a2, a3⟩ => ⟨(norm_neg _).trans_le a1, (norm_neg _).trans_le a2, ultrametric_norm_sub_le_of_le_of_le ((norm_mul_le_mul_of_le_of_le a1 a2).trans ht) a3⟩

theorem exists_heisenberg_coordinates_on_generators {p : ℕ} [Fact p.Prime] [NormOneClass R] [CompleteSpace R] {ι O : Type} [Fintype ι] [Group O] [TopologicalSpace O] [IsTopologicalGroup O]
    {x : ι → O} {w : FreeGroup ι} (hs : isOneRelatorProPGroup p x w) (hR : DenseRange (FreeGroup.lift x)) (hp : ‖(p : R)‖ < 1) (g : ι → heisenbergGroupOver R) (hw : FreeGroup.lift g w = 1) :
    ∃ A B C : O → R, Continuous A ∧ Continuous B ∧ Continuous C ∧ (∀ i, g i = ⟨A (x i), B (x i), C (x i)⟩) ∧
      ∀ u v, A (u * v) = A u + A v ∧ B (u * v) = B u + B v ∧ C (u * v) = C u + C v + A u * B v := by
  set φ := FreeGroup.lift g with hφ
  obtain ⟨r, r0, rp, r1⟩ : ∃ r : ℝ, 0 < r ∧ ‖(p : R)‖ ≤ r ∧ r < 1 := ⟨max 2⁻¹ _, lt_max_of_lt_left (by norm_num), le_max_right _ _, max_lt (by norm_num) hp⟩
  obtain ⟨K, K0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ‖(g i).a‖ ≤ K ∧ ‖(g i).b‖ ≤ K :=
    ⟨‖fun i => ((g i).a, (g i).b)‖, norm_nonneg _, fun i => norm_prod_le_iff.1 (norm_le_pi_norm (fun i => ((g i).a, (g i).b)) i)⟩
  obtain ⟨D, hD, hD'⟩ : ∃ D : ℝ, K * K ≤ r * D ∧ ∀ i, ‖(g i).c‖ ≤ D :=
    ⟨max (K * K / r) ‖fun i => (g i).c‖, (div_le_iff₀' r0).1 (le_max_left _ _), fun i => (norm_le_pi_norm (fun i => (g i).c) i).trans (le_max_right _ _)⟩
  have D0 : 0 ≤ D := nonneg_of_mul_nonneg_right ((mul_self_nonneg K).trans hD) r0
  have q1 : ∀ n, r ^ n * K ≤ K := fun n => mul_le_of_le_one_left K0 (pow_le_one₀ r0.le r1.le)
  have q2 : ∀ n, K * (r ^ n * K) ≤ r ^ (n + 1) * D := fun n => by
    have := mul_le_mul_of_nonneg_left hD (pow_nonneg r0.le n)
    rw [pow_succ]; linarith
  have q3 : ∀ n, r ^ (n + 1) * D ≤ r ^ n * D := fun n => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r0.le r1.le n.le_succ) D0
  let N : ℕ → Subgroup (FreeGroup ι) := fun n =>
    (heisenbergCongruenceSubgroup (r ^ n * K) (r ^ n * D) (by positivity) ((mul_le_mul_of_nonneg_right (q1 n) (by positivity)).trans ((q2 n).trans (q3 n)))).comap φ
  have hN : ∀ n f, f ∈ N n ↔ ‖(φ f).a‖ ≤ r ^ n * K ∧ ‖(φ f).b‖ ≤ r ^ n * K ∧ ‖(φ f).c‖ ≤ r ^ n * D := fun _ _ => Iff.rfl
  have h0 : N 0 = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    refine (hN _ _).2 ?_
    simp only [φ, FreeGroup.lift_apply_of, pow_zero, one_mul]
    exact ⟨(hK i).1, (hK i).2, hD' i⟩
  have hb : ∀ f, ‖(φ f).a‖ ≤ K ∧ ‖(φ f).b‖ ≤ K ∧ ‖(φ f).c‖ ≤ D := fun f => by
    simpa using (hN 0 f).1 (h0 ▸ trivial)
  have hm : ∀ n a b, b ∈ N n → ‖(φ a).a * (φ b).b - (φ b).a * (φ a).b‖ ≤ r ^ (n + 1) * D := fun n a b h =>
    (ultrametric_norm_sub_le_of_le_of_le (norm_mul_le_mul_of_le_of_le (hb a).1 h.2.1) (by rw [mul_comm]; exact norm_mul_le_mul_of_le_of_le (hb a).2.1 h.1)).trans (q2 n)
  haveI : ∀ n, (N n).Normal := fun n => ⟨fun b h a => by
    rw [hN, map_mul, map_mul, map_inv, heisenberg_conj]
    exact ⟨h.1, h.2.1, ultrametric_norm_add_le_of_le_of_le h.2.2 ((hm n a b h).trans (q3 n))⟩⟩
  have hf := finite_isPGroup_quotient_of_filtration (p := p) N h0 (fun n a _ b h => by
      rw [hN, map_mul, map_mul, map_mul, map_inv, map_inv, heisenberg_commutator]
      exact ⟨norm_zero.trans_le (by positivity), norm_zero.trans_le (by positivity), hm n a b h⟩)
    (fun n a h => by
      rw [hN, map_pow, heisenberg_pow]
      refine ⟨?_, ?_, ultrametric_norm_add_le_of_le_of_le ?_ ?_⟩
      · rw [pow_succ', mul_assoc]; exact norm_mul_le_mul_of_le_of_le rp h.1
      · rw [pow_succ', mul_assoc]; exact norm_mul_le_mul_of_le_of_le rp h.2.1
      · rw [pow_succ', mul_assoc]; exact norm_mul_le_mul_of_le_of_le rp h.2.2
      · simpa only [one_mul] using norm_mul_le_mul_of_le_of_le (norm_natCast_le_one R (p.choose 2)) ((norm_mul_le_mul_of_le_of_le (hb a).1 h.2.1).trans (q2 n)))
  have ha : Antitone N := fun m n hmn f h => by
    have := pow_le_pow_of_le_one r0.le r1.le hmn
    exact (hN _ _).2 ⟨h.1.trans (by gcongr), h.2.1.trans (by gcongr), h.2.2.trans (by gcongr)⟩
  have hr : ∀ n, w ∈ N n := fun n => by rw [Subgroup.mem_comap, hw]; exact one_mem _
  have lim : ∀ s : ℝ, Filter.Tendsto (fun n : ℕ => r ^ n * s) Filter.atTop (nhds 0) := fun s => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).mul_const s
  have e : ∀ a b, φ b = φ a * φ (a⁻¹ * b) := fun a b => by simp
  obtain ⟨A, A1, A2⟩ := exists_continuous_extension_freeGroup_lift hs N ha hf hr (fun f => (φ f).a) _ (lim K) fun n a b h => by
    rw [dist_comm, dist_eq_norm, e a b, heisenberg_mul, add_sub_cancel_left]; exact h.1
  obtain ⟨B, B1, B2⟩ := exists_continuous_extension_freeGroup_lift hs N ha hf hr (fun f => (φ f).b) _ (lim K) fun n a b h => by
    rw [dist_comm, dist_eq_norm, e a b, heisenberg_mul, add_sub_cancel_left]; exact h.2.1
  obtain ⟨C, C1, C2⟩ := exists_continuous_extension_freeGroup_lift hs N ha hf hr (fun f => (φ f).c) _ (lim D) fun n a b h => by
    rw [dist_comm, dist_eq_norm, e a b, heisenberg_mul, add_assoc, add_sub_cancel_left]
    exact ultrametric_norm_add_le_of_le_of_le h.2.2 ((norm_mul_le_mul_of_le_of_le (hb a).1 h.2.1).trans ((q2 n).trans (q3 n)))
  refine ⟨A, B, C, A1, B1, C1, fun i => ?_, fun u v => ?_⟩
  · ext
    · simpa [φ] using (A2 (.of i)).symm
    · simpa [φ] using (B2 (.of i)).symm
    · simpa [φ] using (C2 (.of i)).symm
  · refine hR.induction_on₂ (p := fun u v => A (u * v) = A u + A v ∧ B (u * v) = B u + B v ∧ C (u * v) = C u + C v + A u * B v)
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))) (fun f f' => ?_) u v
    rw [← map_mul]
    simp only [A2, B2, C2, map_mul φ, heisenberg_mul, and_self]

theorem norm_hom_le_of_norm_generators_le {ι O : Type} [Group O] [TopologicalSpace O] {x : ι → O} (hR : DenseRange (FreeGroup.lift x)) {A : O → R} (hA : Continuous A)
    (h : ∀ u v, A (u * v) = A u + A v) {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ i, ‖A (x i)‖ ≤ K) (u : O) : ‖A u‖ ≤ K := by
  have h1 : A 1 = 0 := by simpa using h 1 1
  refine hR.induction_on u (isClosed_le (by fun_prop) continuous_const) fun f => ?_
  induction f using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => simpa [h1]
  | of i => simpa using hK i
  | inv_of i _ =>
    have := h (x i)⁻¹ (x i)
    rw [inv_mul_cancel, h1] at this
    simpa [eq_neg_of_add_eq_zero_left this.symm] using hK i
  | mul a b ha hb => rw [map_mul, h]; exact ultrametric_norm_add_le_of_le_of_le ha hb
end
end ProPGrothendieck.PadicSimpsonCocycles
