import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
open Set Function Topology
open ArtinAllFields.Kron (IsDist IsTest)
open ArtinAllFields.Cx (integ)

namespace ArtinAllFieldsProofs.KappaDistributionProduct

section One
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Type} [CommRing A]

theorem isTest_iff {U : Set X} : IsTest .univ U ↔ IsClopen U :=
  ⟨fun h => ⟨h.compact.isClosed, h.isOpen⟩, fun h => ⟨h.1.isCompact, h.2, subset_univ _⟩⟩

theorem add_of_isClopen {m : Set X → A} (h : IsDist .univ m) {U U' : Set X} (hU : IsClopen U) (hU' : IsClopen U')
    (d : Disjoint U U') : m (U ∪ U') = m U + m U' :=
  h U U' (isTest_iff.2 hU) (isTest_iff.2 hU') d

theorem dist_empty {m : Set X → A} (h : IsDist .univ m) : m ∅ = 0 := by
  have e := add_of_isClopen h isClopen_empty isClopen_empty (disjoint_empty _)
  rwa [union_empty, left_eq_add] at e

omit [CompactSpace X] [T2Space X] in
theorem isClopen_preimage {C : Type} {q : X → C} (hq : IsLocallyConstant q) (S : Set C) : IsClopen (q ⁻¹' S) :=
  ⟨isOpen_compl_iff.1 (hq Sᶜ), hq S⟩

theorem dist_preimage {m : Set X → A} (h : IsDist .univ m) {C : Type} {q : X → C} (hq : IsLocallyConstant q) (S : Finset C) :
    m (q ⁻¹' (S : Set C)) = ∑ c ∈ S, m (q ⁻¹' {c}) := by
  induction S using Finset.induction_on with
  | empty => simpa using dist_empty h
  | @insert c S hc ih =>
    rw [Finset.sum_insert hc, ← ih, Finset.coe_insert, insert_eq, preimage_union,
      add_of_isClopen h (isClopen_preimage hq {c}) (isClopen_preimage hq (S : Set C))]
    exact Disjoint.preimage _ (disjoint_singleton_left.2 (by simpa using hc))

theorem dist_preimage_set {m : Set X → A} (h : IsDist .univ m) {C : Type} [Fintype C] {q : X → C} (hq : IsLocallyConstant q)
    (S : Set C) : m (q ⁻¹' S) = ∑ c, if c ∈ S then m (q ⁻¹' {c}) else 0 := by
  have e := dist_preimage h hq ({c | c ∈ S} : Finset C)
  rw [Finset.sum_filter] at e
  simpa using e

theorem integ_comp {m : Set X → A} (h : IsDist .univ m) {C : Type} [Fintype C] {q : X → C} (hq : IsLocallyConstant q)
    {W : Type} [AddCommGroup W] [Module A W] (g : C → W) : integ m (g ∘ q) = ∑ c, m (q ⁻¹' {c}) • g c := by
  rw [integ, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image g) ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ.image g)
      (fun c _ => Finset.mem_image_of_mem g (Finset.mem_univ c)) (fun c => m (q ⁻¹' {c}) • g c)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [preimage_comp, dist_preimage_set h hq, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : g c = w
    · simp [e]
    · simp [e]
  · intro w hw
    by_contra hn
    have : g ⁻¹' {w} = ∅ := by
      ext c
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl
      exact hn (by simp)
    rw [Function.mem_support, preimage_comp, this, preimage_empty, dist_empty h, zero_smul] at hw
    exact hw rfl

omit [T2Space X] in
theorem exists_factor {T : Type} {f : X → T} (hf : IsLocallyConstant f) :
    ∃ (C : Type) (_ : Fintype C) (q : X → C) (g : C → T), IsLocallyConstant q ∧ f = g ∘ q := by
  refine ⟨Set.range f, hf.range_finite.fintype, Set.rangeFactorization f, Subtype.val, ?_, rfl⟩
  exact IsLocallyConstant.desc (Set.rangeFactorization f) Subtype.val (by exact hf) Subtype.val_injective

theorem integ_add {m : Set X → A} (h : IsDist .univ m) {f f' : X → A} (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f') :
    integ m (fun x => f x + f' x) = integ m f + integ m f' := by
  obtain ⟨C, _, q, g, hq, e⟩ := exists_factor (hf.prodMk hf')
  have e1 : f = (Prod.fst ∘ g) ∘ q := funext fun x => congr_arg Prod.fst (congr_fun e x)
  have e2 : f' = (Prod.snd ∘ g) ∘ q := funext fun x => congr_arg Prod.snd (congr_fun e x)
  subst e1 e2
  rw [show (fun x => ((Prod.fst ∘ g) ∘ q) x + ((Prod.snd ∘ g) ∘ q) x) = (fun c => (g c).1 + (g c).2) ∘ q from rfl,
    integ_comp h hq, integ_comp h hq, integ_comp h hq, ← Finset.sum_add_distrib]
  simp [mul_add]

theorem integ_map {B : Type} [CommRing B] (φ : A →+* B) {m : Set X → A} (h : IsDist .univ m) {f : X → A} (hf : IsLocallyConstant f) :
    integ (φ ∘ m) (φ ∘ f) = φ (integ m f) := by
  obtain ⟨C, _, q, g, hq, rfl⟩ := exists_factor hf
  have h' : IsDist .univ (φ ∘ m) := fun U U' a b d => by simp [h U U' a b d]
  rw [← Function.comp_assoc, integ_comp h' hq, integ_comp h hq, map_sum]
  simp

omit [T2Space X] in
theorem isLocallyConstant_translate [Mul X] [ContinuousMul X] {U : Set X} (hU : IsClopen U) :
    IsLocallyConstant fun z : X => (z * ·) ⁻¹' U := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z₀ => ?_
  have key : ∀ x ∈ (univ : Set X), ∀ᶠ w : X × X in 𝓝 (z₀, x), (w.1 * w.2 ∈ U ↔ z₀ * w.2 ∈ U) := fun x _ => by
    have c1 : ContinuousAt (fun w : X × X => w.1 * w.2) (z₀, x) := continuous_mul.continuousAt
    have c2 : ContinuousAt (fun w : X × X => z₀ * w.2) (z₀, x) := (continuous_const.mul continuous_snd).continuousAt
    by_cases hx : z₀ * x ∈ U
    · filter_upwards [c1.preimage_mem_nhds (hU.2.mem_nhds hx), c2.preimage_mem_nhds (hU.2.mem_nhds hx)] with w a b
      exact iff_of_true a b
    · have o := hU.1.isOpen_compl
      filter_upwards [c1.preimage_mem_nhds (o.mem_nhds hx), c2.preimage_mem_nhds (o.mem_nhds hx)] with w a b
      exact iff_of_false a b
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (P := fun z x => z * x ∈ U ↔ z₀ * x ∈ U) key] with z hz
  ext x
  exact hz x (mem_univ x)

end One

section Prod
variable {P : Type} [Fintype P] {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {A : Type} [CommRing A]

omit [CompactSpace Z] [T2Space Z] in
theorem isLocallyConstant_pi {C : Type} {q : Z → C} (hq : IsLocallyConstant q) : IsLocallyConstant fun x : P → Z => q ∘ x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Filter.eventually_all.2 fun v => (continuous_apply (A := fun _ : P => Z) v).continuousAt.eventually (hq.eventually_eq (x v))]
    with y hy
  exact funext hy

omit [Fintype P] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] in
theorem fiber_pi {C : Type} (q : Z → C) (c : P → C) :
    (fun x : P → Z => q ∘ x) ⁻¹' {c} = univ.pi fun v => q ⁻¹' {c v} := by
  ext x
  simp [funext_iff]

variable [TotallyDisconnectedSpace Z]

theorem exists_rep {U : Set (P → Z)} (hU : IsClopen U) :
    ∃ (C : Type) (_ : Fintype C) (q : Z → C) (S : Set (P → C)), IsLocallyConstant q ∧ U = (fun x : P → Z => q ∘ x) ⁻¹' S := by
  have h (x : U) : ∃ B : P → Set Z, (∀ v, IsClopen (B v) ∧ x.1 v ∈ B v) ∧ univ.pi B ⊆ U := by
    obtain ⟨u, hu, hs⟩ := isOpen_pi_iff'.1 hU.2 x.1 x.2
    choose B hB using fun v => compact_exists_isClopen_in_isOpen (hu v).1 (hu v).2
    exact ⟨B, fun v => ⟨(hB v).1, (hB v).2.1⟩, (pi_mono fun v _ => (hB v).2.2).trans hs⟩
  choose B hB hs using h
  obtain ⟨t, ht⟩ := hU.1.isCompact.elim_finite_subcover (fun x : U => univ.pi (B x))
    (fun x => isOpen_set_pi finite_univ fun v _ => (hB x v).1.2)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, fun v _ => (hB _ v).2⟩
  let q : Z → (t × P → Bool) := fun z i => (B i.1.1 i.2).boolIndicator z
  have hq : IsLocallyConstant q :=
    (IsLocallyConstant.iff_continuous q).2 (continuous_pi fun i => (continuous_boolIndicator_iff_isClopen _).2 (hB i.1.1 i.2).1)
  refine ⟨_, inferInstance, q, (fun x : P → Z => q ∘ x) '' U, hq,
    Subset.antisymm (subset_preimage_image _ _) ?_⟩
  rintro y ⟨x, hx, e⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  refine hs i fun v _ => ?_
  have e' := congr_fun (congr_fun e v) (⟨i, hi⟩, v)
  exact (mem_iff_boolIndicator _ _).2 (e'.symm.trans ((mem_iff_boolIndicator _ _).1 (hxi v trivial)))

theorem ext_pi {m m' : Set (P → Z) → A} (h : IsDist .univ m) (h' : IsDist .univ m')
    (e : ∀ B : P → Set Z, (∀ v, IsClopen (B v)) → m (univ.pi B) = m' (univ.pi B)) {U : Set (P → Z)} (hU : IsClopen U) :
    m U = m' U := by
  obtain ⟨C, _, q, S, hq, rfl⟩ := exists_rep hU
  rw [dist_preimage_set h (isLocallyConstant_pi hq), dist_preimage_set h' (isLocallyConstant_pi hq)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fiber_pi, e _ fun v => isClopen_preimage hq {c v}]

variable (m : P → Set Z → A)

def mass {C : Type} [Fintype C] (q : Z → C) (S : Set (P → C)) : A :=
  ∑ c, if c ∈ S then ∏ v, m v (q ⁻¹' {c v}) else 0

def IsVal (U : Set (P → Z)) (y : A) : Prop :=
  ∀ (C : Type) [Fintype C] (q : Z → C) (S : Set (P → C)), IsLocallyConstant q → U = (fun x : P → Z => q ∘ x) ⁻¹' S → y = mass m q S

def prodDist (U : Set (P → Z)) : A := Classical.epsilon (IsVal m U)

variable {m} (hm : ∀ v, IsDist .univ (m v))
include hm

omit [TotallyDisconnectedSpace Z] in
theorem mass_congr {C : Type} [Fintype C] (q : Z → C) {S S' : Set (P → C)}
    (h : (fun x : P → Z => q ∘ x) ⁻¹' S = (fun x : P → Z => q ∘ x) ⁻¹' S') : mass m q S = mass m q S' := by
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : ∀ v, ∃ z, q z = c v
  · choose x hx using hc
    have e : c ∈ S ↔ c ∈ S' := by
      have := Set.ext_iff.1 h x
      rwa [mem_preimage, mem_preimage, show q ∘ x = c from funext hx] at this
    simp only [e]
  · push Not at hc
    obtain ⟨v, hv⟩ := hc
    have e : ∏ v, m v (q ⁻¹' {c v}) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (by
      rw [show q ⁻¹' {c v} = ∅ from eq_empty_of_forall_notMem hv, dist_empty (hm v)])
    simp [e]

omit [TotallyDisconnectedSpace Z] in
theorem mass_comp {C C' : Type} [Fintype C] [Fintype C'] {q : Z → C'} (hq : IsLocallyConstant q) (f : C' → C) (S : Set (P → C)) :
    mass m (f ∘ q) S = mass m q ((fun d : P → C' => f ∘ d) ⁻¹' S) := by
  have e (c : P → C) : ∏ v, m v ((f ∘ q) ⁻¹' {c v}) = ∑ d : P → C', if f ∘ d = c then ∏ v, m v (q ⁻¹' {d v}) else 0 := by
    rw [Finset.prod_congr rfl fun v _ => (congr_arg (m v) preimage_comp).trans (dist_preimage_set (hm v) hq (f ⁻¹' {c v})),
      Fintype.prod_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Fintype.prod_ite_zero]
    simp only [mem_preimage, mem_singleton_iff, funext_iff, comp_apply]
  simp only [mass, e, ← Finset.sum_filter (p := fun c => c ∈ S)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_ite_eq]
  simp

omit [TotallyDisconnectedSpace Z] in
theorem mass_pi {C : Type} [Fintype C] {q : Z → C} (hq : IsLocallyConstant q) (T : P → Set C) :
    mass m q (univ.pi T) = ∏ v, m v (q ⁻¹' T v) := by
  rw [mass, Finset.prod_congr rfl fun v _ => dist_preimage_set (hm v) hq (T v), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.prod_ite_zero]
  simp

omit [TotallyDisconnectedSpace Z] in
theorem isVal_mass {C : Type} [Fintype C] {q : Z → C} (hq : IsLocallyConstant q) (S : Set (P → C)) :
    IsVal m ((fun x : P → Z => q ∘ x) ⁻¹' S) (mass m q S) := fun C' _ q' S' hq' e => by
  have hr : IsLocallyConstant fun z => (q z, q' z) := hq.prodMk hq'
  rw [show mass m q S = mass m (Prod.fst ∘ fun z => (q z, q' z)) S from rfl,
    show mass m q' S' = mass m (Prod.snd ∘ fun z => (q z, q' z)) S' from rfl, mass_comp hm hr, mass_comp hm hr]
  exact mass_congr hm _ e

omit [TotallyDisconnectedSpace Z] in
theorem prodDist_eq {C : Type} [Fintype C] {q : Z → C} (hq : IsLocallyConstant q) (S : Set (P → C)) :
    prodDist m ((fun x : P → Z => q ∘ x) ⁻¹' S) = mass m q S :=
  Classical.epsilon_spec ⟨_, isVal_mass hm hq S⟩ C q S hq rfl

omit [TotallyDisconnectedSpace Z] in
theorem prodDist_pi {U : P → Set Z} (hU : ∀ v, IsClopen (U v)) : prodDist m (univ.pi U) = ∏ v, m v (U v) := by
  let q : Z → (P → Bool) := fun z v => (U v).boolIndicator z
  have hq : IsLocallyConstant q :=
    (IsLocallyConstant.iff_continuous q).2 (continuous_pi fun v => (continuous_boolIndicator_iff_isClopen _).2 (hU v))
  have e (v : P) : q ⁻¹' {c | c v = true} = U v := by
    ext z
    exact (mem_iff_boolIndicator _ _).symm
  have e' : univ.pi U = (fun x : P → Z => q ∘ x) ⁻¹' univ.pi fun v => {c | c v = true} := by
    ext x
    simp only [mem_univ_pi, mem_preimage]
    exact forall_congr' fun v => (Set.ext_iff.1 (e v) (x v)).symm
  rw [e', prodDist_eq hm hq, mass_pi hm hq]
  simp only [e]

theorem isDist_prodDist : IsDist .univ (prodDist m) := fun U U' hU hU' d => by
  obtain ⟨C, _, q, S, hq, rfl⟩ := exists_rep (isTest_iff.1 hU)
  obtain ⟨C', _, q', S', hq', rfl⟩ := exists_rep (isTest_iff.1 hU')
  let r : Z → C × C' := fun z => (q z, q' z)
  have hr : IsLocallyConstant r := hq.prodMk hq'
  let T : Set (P → C × C') := (fun d => Prod.fst ∘ d) ⁻¹' S
  let T' : Set (P → C × C') := (fun d => Prod.snd ∘ d) ⁻¹' S'
  have e1 : (fun x : P → Z => q ∘ x) ⁻¹' S = (fun x => r ∘ x) ⁻¹' T := rfl
  have e2 : (fun x : P → Z => q' ∘ x) ⁻¹' S' = (fun x => r ∘ x) ⁻¹' (T' \ T) := by
    rw [preimage_sdiff, ← e1]
    exact (sdiff_eq_left.2 d.symm).symm
  rw [e1, e2, ← preimage_union, prodDist_eq hm hr, prodDist_eq hm hr, prodDist_eq hm hr, mass, mass, mass,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ T
  · simp [hc]
  · simp [hc]

omit hm

omit [TotallyDisconnectedSpace Z] in
theorem integ_pi {κ : Set (P → Z) → A} (hκ : IsDist .univ κ) (hm : ∀ v, IsDist .univ (m v))
    (box : ∀ U : P → Set Z, (∀ v, IsClopen (U v)) → κ (univ.pi U) = ∏ v, m v (U v))
    {f : P → Z → A} (hf : ∀ v, IsLocallyConstant (f v)) :
    integ κ (fun x : P → Z => ∏ v, f v (x v)) = ∏ v, integ (m v) (f v) := by
  obtain ⟨C, _, q, g, hq, e⟩ := exists_factor (T := P → A) (f := fun z v => f v z)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun z => (Filter.eventually_all.2 fun v => (hf v).eventually_eq z).mono fun _ h => funext h)
  have e' (v : P) : f v = (fun c => g c v) ∘ q := funext fun z => congr_fun (congr_fun e z) v
  rw [show (fun x : P → Z => ∏ v, f v (x v)) = (fun c : P → C => ∏ v, g (c v) v) ∘ fun x => q ∘ x from
      funext fun x => Finset.prod_congr rfl fun v _ => congr_fun (e' v) (x v),
    integ_comp hκ (isLocallyConstant_pi hq)]
  rw [Finset.prod_congr rfl fun v _ => (congr_arg (integ (m v)) (e' v)).trans (integ_comp (hm v) hq fun c => g c v),
    Fintype.prod_sum]
  simp only [smul_eq_mul, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [fiber_pi, box _ fun v => isClopen_preimage hq {c v}]

theorem exists_inv [CommGroup Z] [ContinuousMul Z] {κ : Set (P → Z) → A} (hκ : IsDist .univ κ) (hm : ∀ v, IsDist .univ (m v))
    (box : ∀ U : P → Set Z, (∀ v, IsClopen (U v)) → κ (univ.pi U) = ∏ v, m v (U v))
    (inv : ∀ v, ∃ n : Set Z → A, IsDist .univ n ∧ ∀ U, IsClopen U →
      integ (m v) (fun z => n ((z * ·) ⁻¹' U)) = U.indicator 1 1) :
    ∃ κ' : Set (P → Z) → A, IsDist .univ κ' ∧ ∀ U, IsClopen U →
      integ κ (fun z => κ' ((z * ·) ⁻¹' U)) = U.indicator 1 1 := by
  choose n hn h using inv
  refine ⟨prodDist n, isDist_prodDist hn, fun U hU => ext_pi (m := fun U => integ κ fun z => prodDist n ((z * ·) ⁻¹' U))
    (m' := fun U => U.indicator 1 1) ?_ ?_ ?_ hU⟩
  · intro U U' hU hU' d
    have lc {V : Set (P → Z)} (hV : IsClopen V) : IsLocallyConstant fun z => prodDist n ((z * ·) ⁻¹' V) :=
      (isLocallyConstant_translate hV).comp (prodDist n)
    beta_reduce
    rw [← integ_add hκ (lc (isTest_iff.1 hU)) (lc (isTest_iff.1 hU'))]
    congr 1
    funext z
    rw [preimage_union]
    exact add_of_isClopen (isDist_prodDist hn) ((isTest_iff.1 hU).preimage (continuous_const_mul z))
      ((isTest_iff.1 hU').preimage (continuous_const_mul z)) (d.preimage _)
  · intro U U' _ _ d
    exact congr_fun (indicator_union_of_disjoint d _) _
  · intro B hB
    have e (z : P → Z) : prodDist n ((z * ·) ⁻¹' univ.pi B) = ∏ v, n v ((z v * ·) ⁻¹' B v) := by
      rw [show (z * ·) ⁻¹' univ.pi B = univ.pi fun v => (z v * ·) ⁻¹' B v by ext x; simp]
      exact prodDist_pi hn fun v => (hB v).preimage (continuous_const_mul _)
    simp only [e]
    rw [integ_pi hκ hm box (f := fun v z => n v ((z * ·) ⁻¹' B v)) fun v => (isLocallyConstant_translate (hB v)).comp (n v)]
    simp only [h _ _ (hB _), indicator_apply, Pi.one_apply, Fintype.prod_ite_zero, Finset.prod_const_one, mem_univ_pi]

end Prod

end ArtinAllFieldsProofs.KappaDistributionProduct
