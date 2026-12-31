import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

section adic
variable {A B : Type} [CommRing A] [Ring B] [Algebra A B] (q : ℕ)

theorem mem_pow_smul_top {n : ℕ} {x : B} : x ∈ (Ideal.span {(q : A)}) ^ n • (⊤ : Submodule A B) ↔ (q : B) ^ n ∣ x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨b, -, rfl⟩; exact ⟨b, by rw [Algebra.smul_def, map_pow, map_natCast]⟩
  · rintro ⟨b, rfl⟩; exact ⟨b, trivial, by rw [Algebra.smul_def, map_pow, map_natCast]⟩

theorem exists_lim (hc : IsPrecomplete (Ideal.span {(q : A)}) B) (a : ℕ → B)
    (h : ∀ m n, m ≤ n → (q : B) ^ m ∣ a n - a m) : ∃ L, ∀ n, (q : B) ^ n ∣ L - a n := by
  obtain ⟨L, hL⟩ := hc.prec' a fun {m n} hmn => by
    rw [SModEq.sub_mem, mem_pow_smul_top]
    rw [← neg_sub]; exact (dvd_neg).2 (h m n hmn)
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rw [SModEq.sub_mem, mem_pow_smul_top] at this
  rw [← neg_sub]; exact (dvd_neg).2 this

theorem eq_zero_of_dvd (hc : IsHausdorff (Ideal.span {(q : A)}) B) {x : B} (h : ∀ n, (q : B) ^ n ∣ x) : x = 0 :=
  hc.haus' x fun n => by rw [SModEq.zero, mem_pow_smul_top]; exact h n

theorem psum_spec (hc : IsPrecomplete (Ideal.span {(q : A)}) B) {κ : Type} (x : κ → B)
    (h : ∀ e : ℕ, ∀ᶠ i in cofinite, (q : B) ^ e ∣ x i) :
    ∀ e : ℕ, ∀ᶠ s in atTop, (q : B) ^ e ∣ ArtinAllFields.EF.An.psum q x - ∑ i ∈ s, x i := by
  classical
  have hF (e : ℕ) : ∃ F : Finset κ, ∀ i ∉ F, (q : B) ^ e ∣ x i := by
    refine ⟨(Filter.eventually_cofinite.1 (h e)).toFinset, fun i hi => ?_⟩
    by_contra k
    exact hi ((Set.Finite.mem_toFinset _).2 k)
  choose F hF using hF
  let G (e : ℕ) : Finset κ := (Finset.range (e + 1)).biUnion F
  have hG {e : ℕ} {i : κ} (hi : i ∉ G e) : (q : B) ^ e ∣ x i :=
    hF e i fun k => hi (Finset.mem_biUnion.2 ⟨e, Finset.self_mem_range_succ e, k⟩)
  have mono {m n : ℕ} (hmn : m ≤ n) : G m ⊆ G n := Finset.biUnion_subset_biUnion_of_subset_left _
    (fun x hx => Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega))
  have tail {e : ℕ} {s : Finset κ} (hs : G e ⊆ s) : (q : B) ^ e ∣ ∑ i ∈ s, x i - ∑ i ∈ G e, x i := by
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
    exact Finset.dvd_sum fun i hi => hG (Finset.mem_sdiff.1 hi).2
  obtain ⟨L, hL⟩ := exists_lim q hc (fun n => ∑ i ∈ G n, x i) fun m n hmn => tail (mono hmn)
  have P : ∀ e : ℕ, ∀ᶠ s in atTop, (q : B) ^ e ∣ L - ∑ i ∈ s, x i := fun e =>
    (eventually_ge_atTop (G e)).mono fun s hs => by
      have := (hL e).sub (tail hs)
      rwa [sub_sub_sub_cancel_right] at this
  exact Classical.epsilon_spec (p := fun y => ∀ e : ℕ, ∀ᶠ s in atTop, (q : B) ^ e ∣ y - ∑ i ∈ s, x i) ⟨L, P⟩

end adic

section pint
variable {B κ : Type} [Ring B] [TopologicalSpace κ]

def S (m : Set κ → B) (g : κ → B) : B := ∑ᶠ r, m (g ⁻¹' {r}) * r

def IsAdd (m : Set κ → B) : Prop := ∀ U U' : Set κ, IsCompact U → IsOpen U → IsCompact U' → IsOpen U' → Disjoint U U' →
  m (U ∪ U') = m U + m U'

variable {m : Set κ → B}

theorem IsAdd.empty (hm : IsAdd m) : m ∅ = 0 := by
  have h := hm ∅ ∅ isCompact_empty isOpen_empty isCompact_empty isOpen_empty (Set.disjoint_empty _)
  rw [Set.empty_union] at h
  have h' : m ∅ + m ∅ = m ∅ + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

theorem IsAdd.biUnion (hm : IsAdd m) {ι : Type} (s : Finset ι) (V : ι → Set κ)
    (hV : ∀ i ∈ s, IsCompact (V i) ∧ IsOpen (V i)) (hd : (s : Set ι).PairwiseDisjoint V) :
    m (⋃ i ∈ s, V i) = ∑ i ∈ s, m (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hm.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hV' : ∀ i ∈ s, IsCompact (V i) ∧ IsOpen (V i) := fun i hi => hV i (Finset.mem_insert_of_mem hi)
    have ha' := hV a (Finset.mem_insert_self a s)
    rw [hm _ _ ha'.1 ha'.2 (s.isCompact_biUnion fun i hi => (hV' i hi).1) (isOpen_biUnion fun i hi => (hV' i hi).2) ?_,
      ih hV' (hd.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))]
    rw [Set.disjoint_iUnion₂_right]
    intro i hi
    exact hd (Finset.mem_coe.2 (Finset.mem_insert_self a s)) (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi))
      (fun h => ha (h ▸ hi))

theorem S_eq_sum (hm : IsAdd m) {ι : Type} (s : Finset ι) (V : ι → Set κ) (b : ι → B)
    (hV : ∀ i ∈ s, IsCompact (V i) ∧ IsOpen (V i)) (hd : (s : Set ι).PairwiseDisjoint V)
    {g : κ → B} (hg : ∀ x, g x = ∑ i ∈ s, (V i).indicator (fun _ => b i) x) :
    S m g = ∑ i ∈ s, m (V i) * b i := by
  classical
  have val (x : κ) (i : ι) (hi : i ∈ s) (hx : x ∈ V i) : g x = b i := by
    rw [hg, Finset.sum_eq_single_of_mem i hi fun j hj hji =>
      Set.indicator_of_notMem (fun hxj => Set.disjoint_left.1 (hd hj hi hji) hxj hx) _, Set.indicator_of_mem hx]
  have zero (x : κ) (hx : ∀ i ∈ s, x ∉ V i) : g x = 0 := by
    rw [hg]; exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hx i hi) _
  have fib (r : B) (hr : r ≠ 0) : g ⁻¹' {r} = ⋃ i ∈ s.filter (fun i => b i = r), V i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · intro hx
      by_contra k
      push Not at k
      refine hr ?_
      by_cases h : ∃ i ∈ s, x ∈ V i
      · obtain ⟨i, hi, hxi⟩ := h
        exact (k i ⟨hi, (val x i hi hxi).symm.trans hx⟩ hxi).elim
      · push Not at h; rw [← hx, zero x h]
    · rintro ⟨i, ⟨hi, rfl⟩, hxi⟩; exact val x i hi hxi
  have supp : (Function.support fun r => m (g ⁻¹' {r}) * r) ⊆ (s.image b : Set B) := by
    intro r hr
    by_contra k
    apply hr
    show m (g ⁻¹' {r}) * r = 0
    by_cases h0 : r = 0
    · simp [h0]
    · rw [fib r h0]
      have : s.filter (fun i => b i = r) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i hi hbi => k (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, hbi⟩))
      rw [this]; simp [hm.empty]
  rw [S, finsum_eq_sum_of_support_subset _ supp]
  calc ∑ r ∈ s.image b, m (g ⁻¹' {r}) * r = ∑ r ∈ s.image b, ∑ i ∈ s with b i = r, m (V i) * b i := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h0 : r = 0
        · rw [h0, mul_zero]
          exact (Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.1 hi).2, mul_zero]).symm
        · rw [fib r h0, hm.biUnion _ _ (fun i hi => hV i (Finset.mem_filter.1 hi).1)
            (hd.subset (Finset.coe_subset.2 (Finset.filter_subset _ s))), Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    _ = ∑ i ∈ s, m (V i) * b i := Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem b hi) _

theorem cc_finite_range {g : κ → B} (hg : IsCc g) : (Set.range g).Finite := by
  have hcs : IsCompact (tsupport g) := hg.compact
  have : CompactSpace (tsupport g) := isCompact_iff_compactSpace.1 hcs
  have hf : IsLocallyConstant (fun y : tsupport g => g y) := hg.smooth.comp_continuous continuous_subtype_val
  refine (hf.range_finite.insert 0).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport g
  · exact Set.mem_insert_of_mem _ ⟨⟨x, hx⟩, rfl⟩
  · exact Set.mem_insert_iff.2 (Or.inl (image_eq_zero_of_notMem_tsupport hx))

theorem cc_fiber {g : κ → B} (hg : IsCc g) {r : B} (hr : r ≠ 0) : IsCompact (g ⁻¹' {r}) ∧ IsOpen (g ⁻¹' {r}) :=
  ⟨hg.compact.of_isClosed_subset (hg.smooth.isClosed_fiber r) fun x hx =>
    subset_tsupport g (Function.mem_support.2 (by have e : g x = r := hx; rw [e]; exact hr)), hg.smooth.isOpen_fiber r⟩

theorem S_congr (hm : IsAdd m) (q e : ℕ) {g g' : κ → B} (hg : IsCc g) (hg' : IsCc g')
    (h : ∀ x, (q : B) ^ e ∣ g x - g' x) : (q : B) ^ e ∣ S m g - S m g' := by
  classical
  let s := ((cc_finite_range hg).toFinset ×ˢ (cc_finite_range hg').toFinset).filter (fun i => i ≠ (0, 0))
  let V (i : B × B) : Set κ := g ⁻¹' {i.1} ∩ g' ⁻¹' {i.2}
  have hV : ∀ i ∈ s, IsCompact (V i) ∧ IsOpen (V i) := by
    intro i hi
    have hi0 := (Finset.mem_filter.1 hi).2
    refine ⟨?_, (hg.smooth.isOpen_fiber _).inter (hg'.smooth.isOpen_fiber _)⟩
    have cl : IsClosed (V i) := (hg.smooth.isClosed_fiber _).inter (hg'.smooth.isClosed_fiber _)
    by_cases h1 : i.1 = 0
    · have h2 : i.2 ≠ 0 := fun h2 => hi0 (Prod.ext h1 h2)
      exact (cc_fiber hg' h2).1.of_isClosed_subset cl Set.inter_subset_right
    · exact (cc_fiber hg h1).1.of_isClosed_subset cl Set.inter_subset_left
  have hd : (s : Set (B × B)).PairwiseDisjoint V := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
    have a1 : g x = i.1 := hxi.1
    have a2 : g' x = i.2 := hxi.2
    have b1 : g x = j.1 := hxj.1
    have b2 : g' x = j.2 := hxj.2
    exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)
  have rep (f : B × B → B) (hf : f (0, 0) = 0) (x : κ) : f (g x, g' x) = ∑ i ∈ s, (V i).indicator (fun _ => f i) x := by
    have mem : x ∈ V (g x, g' x) := ⟨rfl, rfl⟩
    have eqj {j : B × B} (hx : x ∈ V j) : j = (g x, g' x) := by
      have a1 : g x = j.1 := hx.1
      have a2 : g' x = j.2 := hx.2
      exact Prod.ext a1.symm a2.symm
    by_cases hs : (g x, g' x) ∈ s
    · rw [Finset.sum_eq_single_of_mem _ hs fun j _ hj => Set.indicator_of_notMem (fun hx => hj (eqj hx)) _,
        Set.indicator_of_mem mem]
    · have h00 : (g x, g' x) = (0, 0) := by
        by_contra k
        exact hs (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(cc_finite_range hg).mem_toFinset.2 ⟨x, rfl⟩,
          (cc_finite_range hg').mem_toFinset.2 ⟨x, rfl⟩⟩, k⟩)
      rw [h00, hf]
      exact (Finset.sum_eq_zero fun (j : B × B) hj => Set.indicator_of_notMem
        (fun hx => (show j ≠ ((0 : B), (0 : B)) from (Finset.mem_filter.1 hj).2) ((eqj (j := j) hx).trans h00)) _).symm
  have eq1 : S m g = ∑ i ∈ s, m (V i) * i.1 := S_eq_sum hm s V Prod.fst hV hd fun x => rep Prod.fst rfl x
  have eq2 : S m g' = ∑ i ∈ s, m (V i) * i.2 := S_eq_sum hm s V Prod.snd hV hd fun x => rep Prod.snd rfl x
  rw [eq1, eq2, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← mul_sub]
  by_cases hne : (V i).Nonempty
  · obtain ⟨x, hx1, hx2⟩ := hne
    have a1 : g x = i.1 := hx1
    have a2 : g' x = i.2 := hx2
    obtain ⟨c, hc⟩ := h x
    rw [a1, a2] at hc
    rw [hc]
    exact ⟨m (V i) * c, by rw [← mul_assoc, ← mul_assoc, ((Nat.cast_commute q (m (V i))).pow_left e).eq]⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, hm.empty, zero_mul]; exact dvd_zero _

theorem pow_dvd_padicIntegral_sub {A : Type} [CommRing A] [Algebra A B] (q : ℕ) (hc : IsPrecomplete (Ideal.span {(q : A)}) B)
    (hm : IsAdd m) {f : κ → B} (happ : ∀ e : ℕ, ∃ g, IsCc g ∧ ∀ x, (q : B) ^ e ∣ f x - g x) :
    ∀ (e : ℕ) (g : κ → B), IsCc g → (∀ x, (q : B) ^ e ∣ f x - g x) → (q : B) ^ e ∣ ArtinAllFields.EF.An.padicIntegral q m f - S m g := by
  choose G hG hGf using happ
  have cong {e : ℕ} {g : κ → B} (hg : IsCc g) (hf : ∀ x, (q : B) ^ e ∣ f x - g x) {n : ℕ} (hn : e ≤ n) :
      (q : B) ^ e ∣ S m (G n) - S m g :=
    S_congr hm q e (hG n) hg fun x => by
      have := (hf x).sub ((pow_dvd_pow (q : B) hn).trans (hGf n x))
      rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨L, hL⟩ := exists_lim (A := A) q hc (fun n => S m (G n)) fun a n han => cong (hG a) (hGf a) han
  have P : ∀ (e : ℕ) (g : κ → B), IsCc g → (∀ x, (q : B) ^ e ∣ f x - g x) → (q : B) ^ e ∣ L - S m g :=
    fun e g hg hf => by
      have := (hL e).add (cong hg hf le_rfl)
      rwa [sub_add_sub_cancel] at this
  have key := Classical.epsilon_spec (p := fun y => ∀ (e : ℕ) (g : κ → B), IsCc g →
    (∀ x, (q : B) ^ e ∣ f x - g x) → (q : B) ^ e ∣ y - ∑ᶠ r, m (g ⁻¹' {r}) * r) ⟨L, P⟩
  exact key

theorem pow_dvd_padicIntegral_sub_sum_of_partition {A : Type} [CommRing A] [Algebra A B] [T2Space κ] (q : ℕ)
    (hc : IsPrecomplete (Ideal.span {(q : A)}) B)
    (hm : IsAdd m) {f : κ → B} (happ : ∀ e : ℕ, ∃ g, IsCc g ∧ ∀ x, (q : B) ^ e ∣ f x - g x)
    {ι : Type} (s : Finset ι) (V : ι → Set κ) (b : ι → B)
    (hV : ∀ i ∈ s, IsCompact (V i) ∧ IsOpen (V i)) (hd : (s : Set ι).PairwiseDisjoint V) (e : ℕ)
    (h : ∀ x, (q : B) ^ e ∣ f x - ∑ i ∈ s, (V i).indicator (fun _ => b i) x) :
    (q : B) ^ e ∣ ArtinAllFields.EF.An.padicIntegral q m f - ∑ i ∈ s, m (V i) * b i := by
  classical
  rw [← S_eq_sum hm s V b hV hd (g := fun x => ∑ i ∈ s, (V i).indicator (fun _ => b i) x) fun x => rfl]
  refine pow_dvd_padicIntegral_sub q hc hm happ e _ ⟨?_, ?_⟩ h
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, (y ∈ V i ↔ x ∈ V i) := fun i hi => by
      by_cases hx : x ∈ V i
      · exact Filter.eventually_of_mem ((hV i hi).2.mem_nhds hx) fun y hy => ⟨fun _ => hx, fun _ => hy⟩
      · exact Filter.eventually_of_mem (((hV i hi).1.isClosed.isOpen_compl).mem_nhds hx) fun y hy => ⟨fun k => absurd k hy, fun k => absurd k hx⟩
    refine ((Filter.eventually_all_finset s).2 this).mono fun y hy => Finset.sum_congr rfl fun i hi => ?_
    simp only [Set.indicator]
    exact if_congr (hy i hi) rfl rfl
  · exact HasCompactSupport.intro (s.isCompact_biUnion fun i hi => (hV i hi).1) fun x hx =>
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun k => hx (Set.mem_iUnion₂.2 ⟨i, hi, k⟩)) _

theorem S_eq_finset (hm : IsAdd m) {g : κ → B} (R : Finset B) (hR : ∀ r, r ≠ 0 → r ∈ Set.range g → r ∈ R) :
    S m g = ∑ r ∈ R, m (g ⁻¹' {r}) * r := by
  refine finsum_eq_sum_of_support_subset _ fun r hr => ?_
  by_contra k
  apply hr
  show m (g ⁻¹' {r}) * r = 0
  by_cases h0 : r = 0
  · rw [h0, mul_zero]
  · rw [show g ⁻¹' {r} = ∅ from Set.eq_empty_of_forall_notMem fun x hx =>
      k (Finset.mem_coe.2 (hR r h0 ⟨x, hx⟩)), hm.empty, zero_mul]

theorem dvd_sub_trans {n a b c : B} (h1 : n ∣ a - b) (h2 : n ∣ b - c) : n ∣ a - c := by
  have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this

end pint

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas
