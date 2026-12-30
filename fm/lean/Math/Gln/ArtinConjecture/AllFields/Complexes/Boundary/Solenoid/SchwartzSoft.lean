import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.TopHomology
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
open Function Set Filter Topology
namespace ArtinAllFields.Bd.Sol
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr cob_sub cob_map cob_zero cob_apply)
variable {R G I Y Q 𝒜 B : Type} [CommRing R] [Group G] [TopologicalSpace Y] [TopologicalSpace Q] [AddCommGroup B] [Module R B] {𝔉 : Fib G I}

def hm {M : Type} [AddCommGroup M] [DifferentialGrading M] : M →+ M ⧸ (d (M := M)).range := QuotientAddGroup.mk' _

theorem hm_eq {M : Type} [AddCommGroup M] [DifferentialGrading M] {x z : M} : hm x = hm z ↔ ∃ y, x = z + d y :=
  QuotientAddGroup.eq_iff_sub_mem.trans (exists_congr fun _ => eq_sub_iff_add_eq'.trans eq_comm)

theorem exists_add (v : 𝔉.Valid) {ρ : Representation R G B} {S : Submodule R B} (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (T : B →+ B) (mem : ∀ b ∈ S, T b ∈ S)
    (eqv : ∀ γ b, T (ρ γ b) = ρ γ (T b)) : ∃ F : (𝔉.sys (fun γ => ρ γ) S).Ch →+ (𝔉.sys (fun γ => ρ γ) S).Ch,
      (∀ s, ∀ a ∈ S, F (Sys.of _ s a) = Sys.of _ s (T a)) ∧ ∀ x, F (d x) = d (F x) := by
  have key (s : List I) (a : B) (m : a ∈ S) (t : List I) : Fn.co 𝔉 ρ S (Sys.of _ s (T a)) t = T (Fn.co 𝔉 ρ S (Sys.of _ s a) t) := by
    by_cases o : 𝔉.ok s
    · rw [Fn.co_of v (Fn.mem_sub.2 ⟨m, fun _ => o⟩), Fn.co_of v (Fn.mem_sub.2 ⟨mem a m, fun _ => o⟩)]
      by_cases e : ∃ γ, s.map (𝔉.act γ) = t
      · obtain ⟨γ, rfl⟩ := e
        simp only [Fn.gen_mv v, apply_ite T, eqv, map_zero]
      · simp only [Fn.gen_off e, map_zero]
    have (a : B) : (𝔉.sys (fun γ => ρ γ) S).of s a = 0 := by
      obtain rfl | n := eq_or_ne a 0
      exacts [Sys.of_zero, Sys.of_eq_zero (.inr (.inl fun m => o ((Fn.mem_sub.1 m).2 n)))]
    simp [this]
  have (x : (𝔉.sys (fun γ => ρ γ) S).Ch) : ∃ y, ∀ t, Fn.co 𝔉 ρ S y t = T (Fn.co 𝔉 ρ S x t) := by
    induction x using Sys.Ch.ind with
    | of s a m => exact ⟨_, key s a (Fn.mem_sub.1 m).1⟩
    | add x y a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x + y, by simp [a, b]⟩
  obtain ⟨F, e⟩ : ∃ F : (𝔉.sys (fun γ => ρ γ) S).Ch →+ (𝔉.sys (fun γ => ρ γ) S).Ch, ∀ s, ∀ a ∈ S, F (Sys.of _ s a) = Sys.of _ s (T a) := by
    choose F e using this
    exact ⟨.mk' F fun x y => Fn.co_inj v st (funext (by simp [e])), fun s a m => Fn.co_inj v st (funext fun t => (e _ t).trans (key s a m t).symm)⟩
  refine ⟨F, e, Sys.Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  have k := Fn.mem_sub.1 m
  rw [e s a k.1, (Fn.valid_sys v st).d_of m, (Fn.valid_sys v st).d_of (Fn.mem_sub.2 ⟨mem a k.1, fun n => k.2 (ne_zero_of_map n)⟩), map_cob]
  simp only [e _ a k.1]

variable (R Y) in
def SchwartzSpan : Submodule R (Y → R) := .span R ((Set.indicator · 1) '' {U | IsTest .univ U})

variable (R) in
def rep (mv : G →* Equiv.Perm Y) : Representation R G (Y → R) :=
  ⟨⟨fun γ => .funLeft R R (mv γ).symm, by rw [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩

def tot {G' : Type} [Group G'] (q : G →* G') (mv : G' →* Equiv.Perm Y) (aff : G →* Equiv.Perm Q) : G →* Equiv.Perm (Y × Q) :=
  .mk' (fun γ => (mv (q γ)).prodCongr (aff γ)) fun _ _ => by simp only [map_mul]; rfl

variable (R 𝔉) in
abbrev sy (mv : G →* Equiv.Perm Y) : Sys R G I (Y → R) := 𝔉.sys (fun γ => rep R mv γ) (SchwartzSpan R Y)

variable [T2Space Y] [T2Space Q] {h u : Y → R} {mv : G →* Equiv.Perm Y} {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {ℓ ℓ' : Y → 𝒜}

theorem mem_Sc : h ∈ SchwartzSpan R Y ↔ IsSch univ h := by
  refine ⟨fun m => ?_, fun s => s.induction (P := (· ∈ SchwartzSpan R Y)) (zero_mem _) (fun _ _ => add_mem) fun U x t => ?_⟩
  · induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨U, t, rfl⟩ := m; exact IsSch.ite t 1
    | zero => exact .zero
    | add _ _ _ _ a b => exact a.add b
    | smul r _ _ a => exact a.const_smul r
  · convert (SchwartzSpan R Y).smul_mem (h x) (Submodule.subset_span ⟨U, t, rfl⟩) using 1
    ext; simp [indicator]

theorem cut_mem (m : h ∈ SchwartzSpan R Y) {U : Set Y} (c : IsClopen U) : U.indicator h ∈ SchwartzSpan R Y :=
  mem_Sc.2 ((mem_Sc.1 m).of_le (LocallyConstant.indicator ⟨h, (mem_Sc.1 m).smooth⟩ c).2 (by simp +contextual))

theorem Sc_prod : SchwartzSpan R (Y × Q) = schwartzTensor Q (SchwartzSpan R Y) := by
  refine le_antisymm (fun h m => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨s, c, -⟩ := mem_Sc.1 m
    have z {y : Y} (n : y ∉ Prod.fst '' tsupport h) (x : Q) : h (y, x) = 0 := image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, rfl⟩
    refine mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, .intro (c.image continuous_snd) fun x n =>
      funext fun y => image_eq_zero_of_notMem_tsupport (f := h) fun m => n ⟨_, m, rfl⟩, subset_univ _⟩,
      fun x => mem_Sc.2 ⟨s.comp_continuous (.prodMk_left x), .intro (c.image continuous_fst) fun y n => z n x, subset_univ _⟩⟩
    refine ((c.image continuous_fst).eventually_forall_of_forall_eventually (P := fun w y => h (y, w) = h (y, x)) fun y _ => ?_).mono fun w k =>
      funext fun y => (em _).elim (k y) fun n => (z n w).trans (z n x).symm
    filter_upwards [(s.comp_continuous continuous_swap).eventually_eq (x, y),
      (s.comp_continuous (continuous_snd.prodMk (continuous_const (y := x)))).eventually_eq (x, y)] with _ a b using a.trans b.symm
  · rintro _ ⟨f, m, U, t, rfl⟩
    obtain ⟨s, c, -⟩ := mem_Sc.1 m
    refine mem_Sc.2 ⟨(LocallyConstant.indicator ⟨_, s.comp_continuous continuous_fst⟩ (t.isClopen.preimage continuous_snd)).2,
      .intro (IsCompact.prod c t.1) fun z n => ite_eq_right_iff.2 fun i => image_eq_zero_of_notMem_tsupport fun j => n ⟨j, i⟩, subset_univ _⟩

theorem projective [SecondCountableTopology Y] : Module.Projective R (SchwartzSpan R Y) := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Set Y, {U | IsTest univ U} = range U := by
    refine (((countable_setOf_finite_subset (TopologicalSpace.countable_countableBasis Y)).image sUnion).mono fun U t => ?_).exists_eq_range ⟨∅, .empty⟩
    obtain ⟨s, e⟩ := eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open _ (TopologicalSpace.isBasis_countableBasis Y) U t.1 t.2
    exact ⟨_, ⟨s.finite_toSet.image Subtype.val, Subtype.coe_image_subset _ _⟩, e.symm⟩
  obtain ⟨ty, sc, hty⟩ : ∃ ty : ℕ → Y → ℕ → ℤ, (∀ n, IsSch univ (ty n)) ∧ ∀ n y i, ty n y i = if i < n ∧ y ∈ U i then 1 else 0 :=
    ⟨fun n y => ∑ i ∈ .range n, if y ∈ U i then Pi.single i 1 else 0, fun n => .sum fun i _ => .ite (hU.ge ⟨i, rfl⟩) _,
      fun n y i => by dsimp only; rw [← Finset.sum_filter, Finset.sum_apply]; simp⟩
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → (ℕ → ℤ) → (Y → R) →ₗ[R] R, (∀ n, e n 0 = 0) ∧ ∀ n y, ty n y ≠ 0 → ∃ x, ty n x = ty n y ∧ e n (ty n y) = .proj x :=
    ⟨fun n A => if h : A ≠ 0 ∧ ∃ y, ty n y = A then .proj h.2.choose else 0, by simp,
      fun n y k => ⟨_, Exists.choose_spec (p := (ty n · = ty n y)) ⟨y, rfl⟩, dif_pos ⟨k, y, rfl⟩⟩⟩
  have lim {h} (m : h ∈ SchwartzSpan R Y) : ∀ᶠ n in atTop, ∀ y, e n (ty n y) h = h y := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hU ▸ m
      filter_upwards [eventually_gt_atTop i] with n l y
      have (x : Y) : (U i).indicator (1 : Y → R) x = ty n x i := by simp [hty, l, indicator]
      by_cases z : ty n y = 0
      · simp [this, z, e0]
      · obtain ⟨x, a, b⟩ := e1 n y z; simp [b, this, a]
    | zero => simp
    | add _ _ _ _ a b => filter_upwards [a, b] with n a b; simp [a, b]
    | smul r _ _ a => filter_upwards [a] with n a; simp [a]
  have low (n : ℕ) (y : Y) : (Iio n).indicator (ty (n + 1) y) = ty n y := by ext i; simp only [indicator, hty, mem_Iio]; grind
  let φ (i : ℕ × (ℕ → ℤ)) : (Y → R) →ₗ[R] R := if i.2 ∈ range (ty (i.1 + 1)) then e (i.1 + 1) i.2 - e i.1 ((Iio i.1).indicator i.2) else 0
  let b (i : ℕ × (ℕ → ℤ)) : SchwartzSpan R Y := ⟨_, mem_Sc.2 ((sc (i.1 + 1)).comp (fun A => if A = i.2 then if A = 0 then 0 else (1 : R) else 0) (by simp))⟩
  choose n hn using fun h : SchwartzSpan R Y => eventually_atTop.1 (lim h.2)
  have su (h : SchwartzSpan R Y) (i : ℕ × (ℕ → ℤ)) (k : φ i h ≠ 0) :
      i ∈ ((Finset.range (n h)).sigma fun j => (sc (j + 1)).finite.toFinset).map (Equiv.sigmaEquivProd _ _).toEmbedding := by
    obtain ⟨j, A⟩ := i
    obtain ⟨y, rfl⟩ : A ∈ range (ty (j + 1)) := by_contra fun m => k (by simp only [φ, if_neg m]; rfl)
    suffices j < n h by simpa
    by_contra! l; exact k (by simp [φ, low, hn h j l, hn h (j + 1) (by omega)])
  refine .of_split (M := ℕ × (ℕ → ℤ) →₀ R) ⟨⟨fun h => .onFinset _ _ (su h), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ (Finsupp.linearCombination R b) ?_
  ext h y
  refine (congrArg (fun x : SchwartzSpan R Y => x.1 y) (Finsupp.linearCombination_onFinset R b (su h))).trans ?_
  have := Finset.sum_range_sub (fun j => e j (ty j y) h) (n h)
  rw [hn h _ le_rfl, show ty 0 y = 0 by ext; simp [hty], e0, LinearMap.zero_apply, sub_zero] at this
  simp only [Submodule.coe_sum, Finset.sum_apply, Finset.sum_map, Finset.sum_sigma]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans this
  rw [Finset.sum_eq_single_of_mem (ty (j + 1) y) (by simp) fun A _ k => by simp [b, k.symm]]
  by_cases z : ty (j + 1) y = 0
  · simp [b, ← low j y, z, e0]
  · simp [b, φ, z, low]

theorem rep_mem (c : ∀ γ, Continuous (mv γ)) (γ : G) (h) (m : h ∈ SchwartzSpan R Y) : rep R mv γ h ∈ SchwartzSpan R Y :=
  mem_Sc.2 ((mem_Sc.1 m).precomp (Homeomorph.isClosedEmbedding ⟨(mv γ).symm, by have := c γ⁻¹; rwa [map_inv] at this, c γ⟩))

variable (α good mv ℓ) in
structure IsProperLabelling : Prop where
  cont : ∀ γ, Continuous (mv γ)
  mem : ∀ y, ℓ y ∈ good
  eqv : ∀ γ y, ℓ (mv γ y) = α γ (ℓ y)
  test : ∀ y, IsTest univ {x | ℓ x = ℓ y}
  cocpt : ∃ C, IsCompact C ∧ ∀ y, ∃ γ, mv γ y ∈ C

namespace IsProperLabelling
variable (L : IsProperLabelling mv α good ℓ) {D : ℕ} {f : List 𝒜 → List I → ℤ}
include L

theorem fibre (a) : IsTest univ {x | ℓ x = a} := by
  obtain e | ⟨y, rfl : ℓ y = a⟩ := eq_empty_or_nonempty {x | ℓ x = a}
  exacts [e ▸ .empty, L.test y]

theorem finite {C} (c : IsCompact C) : (ℓ '' C).Finite := by
  let : TopologicalSpace 𝒜 := ⊥
  have : DiscreteTopology 𝒜 := ⟨rfl⟩
  exact (c.image (continuous_discrete_rng.2 fun a => (L.fibre a).2)).finite_of_discrete

theorem soft : IsSoft α good (rep R mv) mv (SchwartzSpan R Y) ℓ :=
  ⟨fun γ y => ⟨.refl _ _, fun h => congrArg h ((mv γ).symm_apply_apply y)⟩, rep_mem L.cont, fun _ _ y _ => ⟨L.mem y, (L.eqv · y)⟩,
    fun _ m a => cut_mem m (L.fibre a).isClopen, fun _ m => (L.finite (mem_Sc.1 m).compact).subset (image_mono (subset_tsupport _))⟩

theorem section_iff : IsSection α (rep R mv) (SchwartzSpan R Y) ℓ u ↔ IsLocallyConstant u ∧ ∀ γ, rep R mv γ u = u := by
  refine ⟨fun s => ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, s.inv⟩, fun s => ⟨s.2, fun a => mem_Sc.2 ?_, ?_⟩⟩
  · filter_upwards [(mem_Sc.1 (s.cut (ℓ y))).smooth.eventually_eq y, (L.test y).2.mem_nhds rfl] with x a b
    simpa [indicator, b] using a
  · convert (IsSch.ite (L.fibre a) (1 : R)).smul s.1 using 1
    ext y; by_cases e : ℓ y = a <;> simp [e]
  · obtain ⟨C, c, k⟩ := L.cocpt
    exact ⟨(L.finite c).toFinset, fun y _ => (k y).imp fun γ m => (Finite.mem_toFinset _).2 ⟨_, m, L.eqv γ y⟩⟩

theorem const (a : R) : IsSection α (rep R mv) (SchwartzSpan R Y) ℓ fun _ => a := L.section_iff.2 ⟨.const a, fun _ => rfl⟩

theorem comp (e : Y ≃ₜ Y) (k : ∀ γ y, e (mv γ y) = mv γ (e y)) : IsProperLabelling mv α good fun y => ℓ (e y) :=
  ⟨L.cont, fun _ => L.mem _, fun γ y => by rw [k, L.eqv],
    fun y => ⟨e.isCompact_preimage.2 (L.test (e y)).1, e.isOpen_preimage.2 (L.test (e y)).2, subset_univ _⟩, L.cocpt⟩

theorem smul_cls (F : 𝔉.IsFam D α good f) (a : R) : a • 𝔉.cls f ℓ (sy R 𝔉 mv).of (fun _ => 1) = 𝔉.cls f ℓ (sy R 𝔉 mv).of fun _ => a := by
  have m := (Fn.isCh_topCycle_and_del_eq_zero L.soft F (L.const (1 : R))).1.mixed
  exact (m.map_chainOfFun F.valid (DistribSMul.toAddMonoidHom _ a)).trans (congrArg 𝔉.sum (funext fun t =>
    (((sy R 𝔉 mv).isCo_of.lin t).smul a _ (m.sub t)).symm.trans (congrArg _ (by ext; simp [Fn.topCycle, mul_comm]))))

theorem cls_inj (F : 𝔉.IsFund D α good f) (a : IsSection α (rep R mv) (SchwartzSpan R Y) ℓ u) (b : IsSection α (rep R mv) (SchwartzSpan R Y) ℓ h)
    (e : hm (𝔉.cls f ℓ (sy R 𝔉 mv).of u) = hm (𝔉.cls f ℓ (sy R 𝔉 mv).of h)) : u = h :=
  (F.top L.soft (F.d_cls L.soft a).1 (F.d_cls L.soft a).2).unique ⟨a, hm_eq.1 rfl⟩ ⟨b, hm_eq.1 e⟩

theorem transport (F : 𝔉.IsFund D α good f) (s : IsSection α (rep R mv) (SchwartzSpan R Y) ℓ u) (φ : R →+ R) (e : Y ≃ₜ Y) (k : ∀ γ y, e (mv γ y) = mv γ (e y)) :
    ∃ T : (sy R 𝔉 mv).Ch →+ (sy R 𝔉 mv).Ch, (∀ s, ∀ h ∈ SchwartzSpan R Y, T (Sys.of _ s h) = Sys.of _ s fun y => φ (h (e y))) ∧
      ∀ x, hm x = hm (𝔉.cls f ℓ (sy R 𝔉 mv).of u) → hm (T x) = hm x → ∀ y, φ (u (e y)) = u y := by
  let t : (Y → R) →+ Y → R := .mk' (fun h y => φ (h (e y))) fun _ _ => funext fun _ => map_add _ _ _
  have te (γ : G) (h : Y → R) : t (rep R mv γ h) = rep R mv γ (t h) := funext fun y => by
    have := k γ⁻¹ y; rw [map_inv] at this; exact congrArg (φ <| h ·) this.symm
  obtain ⟨T, a, b⟩ := exists_add F.valid (rep_mem L.cont) t (fun h m => mem_Sc.2 (((mem_Sc.1 m).precomp e.isClosedEmbedding).comp φ φ.map_zero)) te
  obtain ⟨s', c⟩ := F.cls_congr (u := t u) (L.comp e k).soft L.soft
    ((L.comp e k).section_iff.2 ⟨((L.section_iff.1 s).1.comp_continuous e.continuous).comp φ, fun γ => by rw [← te, s.inv]⟩)
  refine ⟨T, a, fun x i j => congrFun (L.cls_inj (u := t u) F s' s ?_)⟩
  rw [hm_eq.2 c, ← i, ← j, eq_comm, hm_eq]
  obtain ⟨y, rfl⟩ := hm_eq.1 i
  have m := (Fn.isCh_topCycle_and_del_eq_zero L.soft F.toIsFam s).1.mixed
  refine ⟨T y, (map_add _ _ _).trans (congrArg₂ _ ((m.map_chainOfFun F.valid T).trans (congrArg 𝔉.sum (funext fun r => ?_))) (b y))⟩
  exact (a r _ (m.mem r)).trans (congrArg _ (funext fun y => map_zsmul φ _ _))

end ArtinAllFields.Bd.Sol.IsProperLabelling
