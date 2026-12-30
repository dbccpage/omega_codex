import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron
open Set Filter Topology
variable {X X' M N R ι : Type} [TopologicalSpace X] [TopologicalSpace X'] [AddCommGroup M] [AddCommGroup N] [CommRing R]
  {O O₁ U W : Set X} {O' U' : Set X'} {m m' : Set X → M} {y : X}

theorem IsTest.empty : IsTest O ∅ := ⟨isCompact_empty, isOpen_empty, empty_subset _⟩
theorem IsTest.of_sub (h : IsTest O U) (s : U ⊆ O₁) : IsTest O₁ U := ⟨h.1, h.2, s⟩
theorem IsTest.mono (h : IsTest O U) (s : O ⊆ O₁) : IsTest O₁ U := h.of_sub (h.3.trans s)
protected theorem IsTest.univ (h : IsTest O U) : IsTest univ U := h.of_sub (subset_univ _)
theorem IsTest.union (h : IsTest O U) (k : IsTest O W) : IsTest O (U ∪ W) := ⟨h.1.union k.1, h.2.union k.2, union_subset h.3 k.3⟩
theorem IsTest.biUnion {s : Finset ι} {U : ι → Set X} (h : ∀ i ∈ s, IsTest O (U i)) : IsTest O (⋃ i ∈ s, U i) :=
  ⟨s.isCompact_biUnion fun i m => (h i m).1, isOpen_biUnion fun i m => (h i m).2, iUnion₂_subset fun i m => (h i m).3⟩
protected theorem IsTest.prod (h : IsTest O U) (k : IsTest O' U') : IsTest (O ×ˢ O') (U ×ˢ U') :=
  ⟨h.1.prod k.1, h.2.prod k.2, Set.prod_mono h.3 k.3⟩
protected theorem IsTest.pi [Finite ι] {O U : ι → Set X} (h : ∀ i, IsTest (O i) (U i)) : IsTest (univ.pi O) (univ.pi U) :=
  ⟨isCompact_univ_pi fun i => (h i).1, isOpen_set_pi finite_univ fun i _ => (h i).2, Set.pi_mono fun i _ => (h i).3⟩
protected theorem IsTest.image (h : IsTest O U) (e : X ≃ₜ X') (s : MapsTo e O O') : IsTest O' (e '' U) :=
  ⟨h.1.image e.continuous, e.isOpenMap _ h.2, (s.mono_left h.3).image_subset⟩

variable (O M) in
def dists : AddSubgroup (Set X → M) where
  carrier := {m | IsDist O m}
  zero_mem' _ _ _ _ _ := by simp
  add_mem' a b U W h k d := by simp only [Pi.add_apply, a U W h k d, b U W h k d]; abel
  neg_mem' a U W h k d := by simp only [Pi.neg_apply, a U W h k d]; abel

theorem IsDist.zero : IsDist O fun _ => (0 : M) := (dists M O).zero_mem
theorem IsDist.add (h : IsDist O m) (k : IsDist O m') : IsDist O fun U => m U + m' U := (dists M O).add_mem h k
theorem IsDist.neg (h : IsDist O m) : IsDist O fun U => -m U := (dists M O).neg_mem h
theorem IsDist.sub (h : IsDist O m) (k : IsDist O m') : IsDist O fun U => m U - m' U := (dists M O).sub_mem h k
theorem IsDist.sum {s : Finset ι} {m : ι → Set X → M} (h : ∀ i ∈ s, IsDist O (m i)) : IsDist O fun U => ∑ i ∈ s, m i U := by
  rw [← Finset.sum_fn]; exact (dists M O).sum_mem h
protected theorem IsDist.map (h : IsDist O m) (f : M →+ N) : IsDist O fun U => f (m U) := fun U W a b d => by simp [h U W a b d]
theorem IsDist.smul [Module R M] (h : IsDist O m) (r : R) : IsDist O fun U => r • m U := fun U W a b d => by simp [h U W a b d]
theorem IsDist.const_mul {m : Set X → R} (h : IsDist O m) (r : R) : IsDist O fun U => r * m U := h.smul r
theorem IsDist.mul_const {m : Set X → R} (h : IsDist O m) (r : R) : IsDist O fun U => m U * r := h.map (.mulRight r)
protected theorem IsDist.cob {c : List ι → Set X → M} {s : List ι} (h : ∀ t ⊆ s, IsDist O (c t)) :
    IsDist O fun U => ArtinSoluble.Z.K.cob (c · U) s := by
  simp only [← ArtinSoluble.Z.K.cob_apply]; exact ArtinSoluble.Z.K.cob_mem (S := dists M O) fun t ht _ => h t ht
theorem IsDist.mono (h : IsDist O m) (s : O₁ ⊆ O) : IsDist O₁ m := fun U W a b => h U W (a.mono s) (b.mono s)
protected theorem IsDist.congr (h : IsDist O m) (e : ∀ U, IsTest O U → m' U = m U) : IsDist O m' := fun U W a b d => by
  rw [e _ a, e _ b, e _ (a.union b), h U W a b d]
theorem IsDist.empty (h : IsDist O m) : m ∅ = 0 := by simpa using h ∅ ∅ .empty .empty (by simp)
protected theorem IsDist.image {m : Set X' → M} (h : IsDist O' m) (e : X ≃ₜ X') (s : MapsTo e O O') : IsDist O fun U => m (e '' U) :=
  fun U W a b d => by
    simp only [image_union]; exact h _ _ (a.image e s) (b.image e s) (disjoint_image_of_injective e.injective d)

theorem IsDist.biUnion (h : IsDist O m) {s : Finset ι} {U : ι → Set X} (t : ∀ i ∈ s, IsTest O (U i))
    (d : (s : Set ι).PairwiseDisjoint U) : m (⋃ i ∈ s, U i) = ∑ i ∈ s, m (U i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.empty
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at t
    rw [Finset.coe_insert, pairwiseDisjoint_insert_of_notMem hi] at d
    rw [Finset.set_biUnion_insert, h _ _ t.1 (.biUnion t.2) (disjoint_iUnion₂_right.2 d.2), ih t.2 d.1, Finset.sum_insert hi]

def smallTestSets (y : X) : Filter (Set X) := (𝓝 y).smallSets ⊓ 𝓟 {U | IsTest univ U}

theorem eventually_smallTestSets {Q : Set X → Prop} : (∀ᶠ U in smallTestSets y, Q U) ↔ ∃ O ∈ 𝓝 y, ∀ U, IsTest O U → Q U := by
  rw [smallTestSets, eventually_inf_principal, eventually_smallSets]
  exact exists_congr fun O => and_congr_right fun _ => forall_congr' fun U => ⟨fun h t => h t.3 t.univ, fun h s t => h (IsTest.of_sub t s)⟩

theorem eventually_isTest (h : O ∈ 𝓝 y) : ∀ᶠ U in smallTestSets y, IsTest O U := eventually_smallTestSets.2 ⟨O, h, fun _ => id⟩

variable [T2Space X]

theorem IsTest.isClopen (h : IsTest O U) : IsClopen U := ⟨h.1.isClosed, h.2⟩
theorem IsTest.inter (h : IsTest O U) (k : IsClopen W) : IsTest O (U ∩ W) := ⟨h.1.inter_right k.1, h.2.inter k.2, inter_subset_left.trans h.3⟩
protected theorem IsTest.diff (h : IsTest O U) (k : IsClopen W) : IsTest O (U \ W) := h.inter k.compl

theorem IsDist.inter_add_diff (h : IsDist O m) (t : IsTest O U) (k : IsClopen W) : m (U ∩ W) + m (U \ W) = m U := by
  rw [← h _ _ (t.inter k) (t.diff k) (Set.disjoint_left.2 fun _ a b => b.2 a.2)]; simp

theorem IsDist.union_eq (h : IsDist O m) (t : IsTest O U) (k : IsTest O W) : m (U ∪ W) = m U + m W - m (U ∩ W) := by
  have := h _ _ (t.diff k.isClopen) k (Set.disjoint_left.2 fun _ a => a.2)
  rw [show U \ W ∪ W = U ∪ W by simp] at this
  rw [this, ← h.inter_add_diff t k.isClopen]; abel

protected theorem IsDist.restrict (h : IsDist O m) (t : IsTest O U) : IsDist O₁ fun W => m (U ∩ W) := fun _ _ a b d => by
  simp only [inter_union_distrib_left]
  exact h _ _ (t.inter a.isClopen) (t.inter b.isClopen) (d.mono inter_subset_right inter_subset_right)

theorem IsDist.mem_of_cover (h : IsDist O m) (t : IsTest O U) {Q : AddSubgroup M} {𝓑 : Set (Set X)}
    (int : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ∩ B' ∈ 𝓑) (mem : ∀ B ∈ 𝓑, IsTest O B ∧ m B ∈ Q) (cov : ∀ y ∈ U, ∃ B ∈ 𝓑, y ∈ B ∧ B ⊆ U) : m U ∈ Q := by
  choose B hB my sub using fun y : U => cov y y.2
  obtain ⟨s, hs⟩ := t.1.elim_finite_subcover B (fun y => (mem _ (hB y)).1.2) fun y hy => mem_iUnion.2 ⟨_, my ⟨y, hy⟩⟩
  have key (s : Finset U) : ∀ C, IsTest O C → (∀ y, C ∩ B y ∈ 𝓑) → m (C ∩ ⋃ y ∈ s, B y) ∈ Q := by
    induction s using Finset.induction_on with
    | empty => simp [h.empty]
    | insert y s _ ih =>
      intro C c hC
      rw [Finset.set_biUnion_insert, inter_union_distrib_left,
        h.union_eq (mem _ (hC y)).1 (c.inter (IsTest.biUnion fun y _ => (mem _ (hB y)).1).isClopen), ← inter_inter_distrib_left, ← inter_assoc]
      exact Q.sub_mem (Q.add_mem (mem _ (hC y)).2 (ih C c hC)) (ih _ (mem _ (hC y)).1 fun z => int _ (hC y) _ (hB z))
  simpa only [inter_eq_left.2 hs] using key s U t fun y => by rw [inter_eq_right.2 (sub y)]; exact hB y

theorem isDist_indicator (a : M) : IsDist O fun U : Set X => U.indicator fun _ => a := fun _ _ _ _ d => indicator_union_of_disjoint d _

theorem exists_dist (B : ι → Set X) (v : ι → M) (test : ∀ i, IsTest O (B i)) (int : ∀ i j, ∃ k, B k = B i ∩ B j)
    (cov : ∀ U, IsTest O U → ∀ y ∈ U, ∃ i, y ∈ B i ∧ B i ⊆ U)
    (rel : ∀ (s : Finset ι) (n : ι → ℤ), (∀ y, ∑ i ∈ s, (if y ∈ B i then n i else 0) = 0) → ∑ i ∈ s, n i • v i = 0) :
    ∃ m, IsDist O m ∧ ∀ i, m (B i) = v i := by
  let F := Finsupp.linearCombination ℤ fun i => (B i).indicator fun _ => (1 : ℤ)
  let G := Finsupp.linearCombination ℤ v
  have key {a b} (h : F a = F b) : G a = G b := by
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    generalize a - b = a at h
    exact rel a.support a fun y => by simpa [F, Finsupp.linearCombination_apply, Finsupp.sum, indicator_apply] using congrFun h y
  have ex (U) (t : IsTest O U) : ∃ a, F a = U.indicator fun _ => 1 := by
    refine (isDist_indicator (1 : ℤ)).mem_of_cover t (Q := F.toAddMonoidHom.range) (𝓑 := range B) (by simpa using int) ?_
      (by simpa using cov U t)
    rintro _ ⟨i, rfl⟩
    exact ⟨test i, .single i 1, by simp [F]⟩
  choose! a ha using ex
  refine ⟨fun U => G (a U), fun U W t t' d => ?_, fun i => ?_⟩
  · rw [← map_add]
    exact key (by rw [map_add, ha _ t, ha _ t', ha _ (t.union t')]; exact indicator_union_of_disjoint d _)
  · exact (key (b := .single i 1) (by rw [ha _ (test i)]; simp [F])).trans (by simp [G])

variable [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem exists_test (h : O ∈ 𝓝 y) : ∃ U, IsTest O U ∧ y ∈ U := by
  obtain ⟨C, hC, sub, c⟩ := local_compact_nhds h
  obtain ⟨U, cl, my, s⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 hC
  exact ⟨U, ⟨c.of_isClosed_subset cl.1 s, cl.2, s.trans sub⟩, my⟩

theorem IsDist.mem_of_local (h : IsDist O m) (t : IsTest O U) {Q : AddSubgroup M} (loc : ∀ y ∈ U, ∀ᶠ W in smallTestSets y, m W ∈ Q) : m U ∈ Q := by
  refine h.mem_of_cover t (𝓑 := {B | IsTest O B ∧ ∀ W, IsTest B W → m W ∈ Q})
    (fun B a B' b => ⟨a.1.inter b.1.isClopen, fun W w => a.2 W (w.mono inter_subset_left)⟩)
    (fun B a => ⟨a.1, a.2 B (a.1.of_sub subset_rfl)⟩) fun y hy => ?_
  obtain ⟨N, hN, q⟩ := eventually_smallTestSets.1 (loc y hy)
  obtain ⟨B, b, my⟩ := exists_test (inter_mem hN (t.2.mem_nhds hy))
  exact ⟨B, ⟨b.mono (inter_subset_right.trans t.3), fun W w => q W (w.mono (b.3.trans inter_subset_left))⟩, my, b.3.trans inter_subset_right⟩

theorem IsDist.eq_of_local (h : IsDist O m) (h' : IsDist O m') (t : IsTest O U) (loc : ∀ y ∈ U, m =ᶠ[smallTestSets y] m') : m U = m' U :=
  sub_eq_zero.1 ((h.sub h').mem_of_local t (Q := ⊥) fun y hy => (loc y hy).mono fun _ e => sub_eq_zero.2 e)

theorem sum_eq_zero_of_local {s : Finset ι} {m : ι → Set X → M} {O U : ι → Set X} (h : ∀ i ∈ s, IsDist (O i) (m i))
    (t : ∀ i ∈ s, IsTest (O i) (U i)) (loc : ∀ y, ∀ᶠ W in smallTestSets y, ∑ i ∈ s, (if y ∈ U i then m i W else 0) = 0) : ∑ i ∈ s, m i (U i) = 0 := by
  have := (IsDist.sum fun i hi => (h i hi).restrict (t i hi)).eq_of_local .zero (IsTest.biUnion fun i hi => (t i hi).univ) fun y _ => by
    have : ∀ i ∈ s, ∀ᶠ W in smallTestSets y, m i (U i ∩ W) = if y ∈ U i then m i W else 0 := fun i hi => by
      split_ifs with hy
      · exact (eventually_isTest ((t i hi).2.mem_nhds hy)).mono fun W w => by rw [inter_eq_right.2 w.3]
      · exact (eventually_isTest ((t i hi).isClopen.compl.2.mem_nhds hy)).mono fun W w => by
          rw [(subset_compl_iff_disjoint_left.1 w.3).inter_eq, (h i hi).empty]
    filter_upwards [s.eventually_all.2 this, loc y] with W a b
    exact (Finset.sum_congr rfl a).trans b
  exact (Finset.sum_congr rfl fun i hi => by rw [inter_eq_left.2 (Finset.subset_set_biUnion_of_mem (f := U) hi)]).trans this

theorem IsDist.sum_eq_zero [Module R M] (h : IsDist O m) {s : Finset ι} {U : ι → Set X} (t : ∀ i ∈ s, IsTest O (U i)) (r : ι → R)
    (rel : ∀ y, ∑ i ∈ s, (if y ∈ U i then r i else 0) = 0) : ∑ i ∈ s, r i • m (U i) = 0 :=
  sum_eq_zero_of_local (fun i _ => h.smul (r i)) t fun y => .of_forall fun W => by
    simpa [Finset.sum_smul] using congrArg (· • m W) (rel y)

variable (R O) in
def schwartzFunctionsOn : Submodule R (X → R) := .span R (range fun U : {U // IsTest O U} => U.1.indicator 1)

theorem IsTest.mem_schwartzFunctionsOn (t : IsTest O U) : U.indicator 1 ∈ schwartzFunctionsOn R O := Submodule.subset_span ⟨⟨U, t⟩, rfl⟩

theorem mem_schwartzFunctionsOn {f : X → R} (lc : IsLocallyConstant f) (t : IsTest O U) (z : ∀ y ∉ U, f y = 0) : f ∈ schwartzFunctionsOn R O := by
  have d : IsDist O fun U : Set X => U.indicator f := fun _ _ _ _ d => indicator_union_of_disjoint d _
  rw [← indicator_eq_self.2 (Function.support_subset_iff'.2 z)]
  refine d.mem_of_local t (Q := (schwartzFunctionsOn R O).toAddSubgroup) fun y hy => ?_
  filter_upwards [eventually_isTest (t.2.mem_nhds hy), eventually_isTest (lc.eventually_eq y)] with W a b
  have : W.indicator f = f y • W.indicator 1 := funext fun x => by
    by_cases hx : x ∈ W
    · simpa [hx] using b.3 hx
    · simp [hx]
  exact this ▸ (schwartzFunctionsOn R O).smul_mem (f y) (a.mono t.3).mem_schwartzFunctionsOn

theorem IsDist.exists_linear [Module R M] (h : IsDist O m) :
    ∃ I : schwartzFunctionsOn R O →ₗ[R] M, ∀ U (t : IsTest O U), I ⟨_, t.mem_schwartzFunctionsOn⟩ = m U := by
  let F₀ := Finsupp.linearCombination R fun U : {U // IsTest O U} => U.1.indicator (1 : X → R)
  have e : LinearMap.range F₀ = schwartzFunctionsOn R O := Finsupp.range_linearCombination _
  let F := F₀.codRestrict (schwartzFunctionsOn R O) fun a => e.le ⟨a, rfl⟩
  have su : Function.Surjective F := fun f => (e.ge f.2).imp fun _ h => Subtype.ext h
  let G := Finsupp.linearCombination R fun U : {U // IsTest O U} => m U
  have le : LinearMap.ker F ≤ LinearMap.ker G := fun a ha => h.sum_eq_zero (s := a.support) (fun U _ => U.2) a fun y => by
    have : F₀ a = 0 := congrArg Subtype.val ha
    simpa [F₀, Finsupp.linearCombination_apply, Finsupp.sum, indicator_apply] using congrFun this y
  refine ⟨Submodule.liftQ _ G le ∘ₗ (F.quotKerEquivOfSurjective su).symm.toLinearMap, fun U t => ?_⟩
  rw [show ⟨_, t.mem_schwartzFunctionsOn⟩ = F (.single ⟨U, t⟩ 1) from Subtype.ext (by simp [F, F₀])]
  simp [G]

theorem exists_glue {O : ι → Set X} (o : ∀ i, IsOpen (O i)) {m : ι → Set X → M} (h : ∀ i, IsDist (O i) (m i))
    (agree : ∀ i j U, IsTest (O i) U → IsTest (O j) U → m i U = m j U) :
    ∃ m', IsDist (⋃ i, O i) m' ∧ ∀ i U, IsTest (O i) U → m' U = m i U := by
  refine (exists_dist (O := ⋃ i, O i) (fun a : Σ i, {U // IsTest (O i) U} => a.2.1) (fun a => m a.1 a.2)
    (fun a => a.2.2.mono (subset_iUnion _ _)) (fun a b => ⟨⟨a.1, _, a.2.2.inter b.2.2.isClopen⟩, rfl⟩) (fun U t y hy => ?_)
    fun s n rel => ?_).imp fun m' k => ⟨k.1, fun i U t => k.2 ⟨i, U, t⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (t.3 hy)
    obtain ⟨B, b, my⟩ := exists_test (((o i).inter t.2).mem_nhds ⟨hi, hy⟩)
    exact ⟨⟨i, B, b.mono inter_subset_left⟩, my, b.3.trans inter_subset_right⟩
  refine sum_eq_zero_of_local (s := s) (fun a _ => (h a.1).smul (n a)) (fun a _ => a.2.2) fun y => ?_
  by_cases ex : ∃ i, y ∈ O i
  · obtain ⟨i, hi⟩ := ex
    have : ∀ a ∈ s, ∀ᶠ W in smallTestSets y, (if y ∈ a.2.1 then n a • m a.1 W else 0) = (if y ∈ a.2.1 then n a else 0) • m i W := fun a _ => by
      split_ifs with hy
      · filter_upwards [eventually_isTest ((o i).mem_nhds hi), eventually_isTest ((o _).mem_nhds (a.2.2.3 hy))] with W b c
        rw [agree _ _ W b c]
      · simp
    filter_upwards [s.eventually_all.2 this] with W e
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, rel, zero_smul]
  · exact .of_forall fun W => Finset.sum_eq_zero fun a _ => if_neg fun hy => ex ⟨_, a.2.2.3 hy⟩

variable [T2Space X'] [LocallyCompactSpace X'] [TotallyDisconnectedSpace X']

theorem IsTest.exists_prod {W : Set (X × X')} (t : IsTest (O ×ˢ O') W) {y} (hy : y ∈ W) :
    ∃ U U', IsTest O U ∧ IsTest O' U' ∧ y ∈ U ×ˢ U' ∧ U ×ˢ U' ⊆ W := by
  obtain ⟨N, hN, N', hN', s⟩ := mem_nhds_prod_iff.1 (t.2.mem_nhds hy)
  obtain ⟨U, a, b⟩ := exists_test hN
  obtain ⟨U', a', b'⟩ := exists_test hN'
  have s := (a.prod a').3.trans s
  exact ⟨U, U', a.of_sub fun x h => (t.3 (s (mk_mem_prod h b'))).1, a'.of_sub fun x h => (t.3 (s (mk_mem_prod b h))).2, ⟨b, b'⟩, s⟩

theorem IsDist.ext_prod {m m' : Set (X × X') → M} (h : IsDist (O ×ˢ O') m) (h' : IsDist (O ×ˢ O') m') {W} (t : IsTest (O ×ˢ O') W)
    (e : ∀ U U', IsTest O U → IsTest O' U' → U ×ˢ U' ⊆ W → m (U ×ˢ U') = m' (U ×ˢ U')) : m W = m' W := by
  refine sub_eq_zero.1 ((h.sub h').mem_of_cover t (Q := ⊥) (𝓑 := {B | B ⊆ W ∧ ∃ U U', IsTest O U ∧ IsTest O' U' ∧ B = U ×ˢ U'}) ?_ ?_ fun y hy => ?_)
  · rintro _ ⟨s, U, U', a, a', rfl⟩ _ ⟨-, V, V', b, b', rfl⟩
    exact ⟨inter_subset_left.trans s, _, _, a.inter b.isClopen, a'.inter b'.isClopen, prod_inter_prod⟩
  · rintro _ ⟨s, U, U', a, a', rfl⟩
    exact ⟨a.prod a', sub_eq_zero.2 (e U U' a a' s)⟩
  · obtain ⟨U, U', a, a', k⟩ := t.exists_prod hy
    exact ⟨_, ⟨k.2, U, U', a, a', rfl⟩, k⟩

theorem IsDist.exists_prod {m : Set X → R} {m' : Set X' → R} (h : IsDist O m) (h' : IsDist O' m') :
    ∃ p, IsDist (O ×ˢ O') p ∧ ∀ U U', IsTest O U → IsTest O' U' → p (U ×ˢ U') = m U * m' U' := by
  refine (exists_dist (fun a : {U // IsTest O U} × {U // IsTest O' U} => a.1.1 ×ˢ a.2.1) (fun a => m a.1 * m' a.2) (fun a => a.1.2.prod a.2.2)
    (fun a b => ⟨(⟨_, a.1.2.inter b.1.2.isClopen⟩, ⟨_, a.2.2.inter b.2.2.isClopen⟩), prod_inter_prod.symm⟩) (fun W t y hy => ?_)
    fun s n rel => ?_).imp fun p k => ⟨k.1, fun U U' a b => k.2 (⟨U, a⟩, ⟨U', b⟩)⟩
  · obtain ⟨U, U', a, a', k⟩ := t.exists_prod hy
    exact ⟨(⟨U, a⟩, ⟨U', a'⟩), k⟩
  refine .trans (by simp [mul_assoc]) (h'.sum_eq_zero (s := s) (fun a _ => a.2.2) (fun a => n a • m a.1) fun y' => ?_)
  refine .trans (by simp) (h.sum_eq_zero (s := s) (fun a _ => a.1.2) (fun a => if y' ∈ a.2.1 then n a else 0) fun y => ?_)
  simpa [ite_and] using rel (y, y')

variable [Fintype ι] {O : ι → Set X}

theorem IsTest.exists_pi {W : Set (ι → X)} (t : IsTest (univ.pi O) W) {y} (hy : y ∈ W) :
    ∃ U : ι → Set X, (∀ i, IsTest (O i) (U i)) ∧ y ∈ univ.pi U ∧ univ.pi U ⊆ W := by
  obtain ⟨N, hN, s⟩ := isOpen_pi_iff'.1 t.2 y hy
  choose U a b using fun i => exists_test ((hN i).1.mem_nhds (hN i).2)
  have s := (IsTest.pi a).3.trans s
  exact ⟨U, fun i => (a i).of_sub ((univ_pi_subset_univ_pi_iff.1 (s.trans t.3)).resolve_right
    (fun ⟨j, e⟩ => by simpa [e] using b j) i), fun i _ => b i, s⟩

theorem IsDist.ext_pi {m m' : Set (ι → X) → M} (h : IsDist (univ.pi O) m) (h' : IsDist (univ.pi O) m') {W} (t : IsTest (univ.pi O) W)
    (e : ∀ U : ι → Set X, (∀ i, IsTest (O i) (U i)) → m (univ.pi U) = m' (univ.pi U)) : m W = m' W := by
  refine sub_eq_zero.1 ((h.sub h').mem_of_cover t (Q := ⊥) (𝓑 := univ.pi '' {U : ι → Set X | ∀ i, IsTest (O i) (U i)}) ?_ ?_ fun y hy => ?_)
  · rintro _ ⟨U, a, rfl⟩ _ ⟨V, b, rfl⟩
    exact ⟨fun i => U i ∩ V i, fun i => (a i).inter (b i).isClopen, pi_inter_distrib⟩
  · rintro _ ⟨U, a, rfl⟩
    exact ⟨.pi a, sub_eq_zero.2 (e U a)⟩
  · obtain ⟨U, a, k⟩ := t.exists_pi hy
    exact ⟨_, ⟨U, a, rfl⟩, k⟩

theorem IsDist.exists_pi {m : ι → Set X → R} (h : ∀ i, IsDist (O i) (m i)) :
    ∃ p, IsDist (univ.pi O) p ∧ ∀ U : ι → Set X, (∀ i, IsTest (O i) (U i)) → p (univ.pi U) = ∏ i, m i (U i) := by
  refine (exists_dist (fun a : {U : ι → Set X // ∀ i, IsTest (O i) (U i)} => univ.pi a.1) (fun a => ∏ i, m i (a.1 i)) (fun a => .pi a.2)
    (fun a b => ⟨⟨fun i => a.1 i ∩ b.1 i, fun i => (a.2 i).inter (b.2 i).isClopen⟩, pi_inter_distrib⟩) (fun W t y hy => ?_)
    fun s n rel => ?_).imp fun p k => ⟨k.1, fun U a => k.2 ⟨U, a⟩⟩
  · obtain ⟨U, a, k⟩ := t.exists_pi hy
    exact ⟨⟨U, a⟩, k⟩
  have key (T : Finset ι) : ∀ m : ι → Set X → R, (∀ i ∈ T, IsDist (O i) (m i)) → (∀ i ∉ T, ∃ y, m i = fun U => if y ∈ U then 1 else 0) →
      ∑ a ∈ s, n a • ∏ i, m i (a.1 i) = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      intro m _ e
      choose y e using fun i => e i (by simp)
      simpa [e, Finset.prod_boole] using congrArg (Int.cast (R := R)) (rel y)
    | insert j T hj ih =>
      intro m d e
      refine .trans (Finset.sum_congr rfl fun a _ => ?_)
        ((d j (by simp)).sum_eq_zero (s := s) (fun a _ => a.2 j) (fun a => n a • ∏ i ∈ {j}ᶜ, m i (a.1 i)) fun y => ?_)
      · rw [Fintype.prod_eq_prod_compl_mul j]; simp [mul_assoc]
      refine .trans (Finset.sum_congr rfl fun a _ => ?_) (ih (Function.update m j fun U => if y ∈ U then 1 else 0) (fun i hi => ?_) fun i hi => ?_)
      · rw [Fintype.prod_eq_prod_compl_mul j, Function.update_self, mul_boole, smul_ite, smul_zero]
        congr 2
        exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (by simpa using hi)]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]; exact d i (by simp [hi])
      · rcases eq_or_ne i j with rfl | ne
        · exact ⟨y, by simp⟩
        · rw [Function.update_of_ne ne]; exact e i (by simp [hi, ne])
  exact key .univ m (fun i _ => h i) (by simp)

end ArtinAllFields.Kron
