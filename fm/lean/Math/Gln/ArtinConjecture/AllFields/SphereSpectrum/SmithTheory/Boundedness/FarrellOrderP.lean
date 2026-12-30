import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.EquivariantPartitions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Farrell
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch Multiplicative
open ArtinSoluble.Z.K hiding cob
variable {p : ℕ} [hp : Fact p.Prime] {Γ I L Z : Type} [Group Γ] [MulAction Γ I] [AddCommGroup L] [DistribMulAction Γ L]
  {δ : Γ →* Multiplicative (ZMod p)} {γ g g' : Γ} {s t : List I}

def Fixes (γ : Γ) (s : List I) : Prop := ∀ i ∈ s, γ • i = i

theorem Fixes.zpow (h : Fixes γ s) (k : ℤ) : Fixes (γ ^ k) s := fun i m => (MulAction.stabilizer Γ i).zpow_mem (h i m) k

theorem fixes_map : Fixes g (s.map (γ • ·)) ↔ Fixes (γ⁻¹ * g * γ) s := by simp [Fixes, mul_smul, inv_smul_eq_iff]

variable (δ) in
def Gen (g : Γ) (s : List I) : Prop := s ≠ [] ∧ δ g = ofAdd 1 ∧ Fixes g s

theorem gen_map : Gen δ g (s.map (γ • ·)) ↔ Gen δ (γ⁻¹ * g * γ) s := by simp [Gen, fixes_map]

theorem gen_conj : Gen δ (γ * g * γ⁻¹) (s.map (γ • ·)) ↔ Gen δ g s := by simp [gen_map, mul_assoc]

theorem exists_zpow {a : Multiplicative (ZMod p)} (h : a ≠ 1) (b) : ∃ k : ℤ, a ^ k = b :=
  mem_zpowers_of_prime_card (p := p) (by simp) h

theorem Gen.exists_zpow (h : Gen δ g s) (γ : Γ) : ∃ k : ℤ, δ (g ^ k) = δ γ := by
  simpa using Bd.exists_zpow (a := δ g) (by simp [h.2.1]) (δ γ)

theorem cyc_pow (a : Multiplicative (ZMod p)) : a ^ p = 1 := toAdd.injective (by simp)

variable [TopologicalSpace Z] [MulAction Γ Z]

variable (I δ) in
structure Core (W : Set Z) : Prop where
  free : ∀ γ (i : I), δ γ = 1 → γ • i = i → γ = 1
  compact : IsCompact W
  clopen : IsClopen W
  stable : ∀ γ : Γ, ∀ z ∈ W, γ • z ∈ W
  neat : ∀ γ : Γ, γ ^ p = 1 → ∀ z ∈ W, γ • z = z → ∃ i : I, γ • i = i

variable (C : Cut Γ L Z) (W : Set Z)

def fr (s : List I) : AddSubgroup L := C.SupportedInSet {z ∈ W | ∀ γ : Γ, Fixes γ s → γ • z = z → γ = 1}

def iv (q : Prop) (s : List I) : AddSubgroup L where
  carrier := {x | x ∈ C.SupportedInSet W ∧ (q → ∀ γ : Γ, Fixes γ s → γ • x = x)}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun k γ f => by rw [smul_add, a.2 k γ f, b.2 k γ f]⟩

namespace Core
variable {W} (h : Core I δ W)
include h

theorem ext (ne : s ≠ []) (a : Fixes g s) (b : Fixes g' s) (e : δ g = δ g') : g = g' := by
  obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil _ ne
  exact inv_mul_eq_one.1 (h.free _ i (by simp [e]) (by rw [mul_smul, inv_smul_eq_iff, a i m, b i m]))

theorem zpow (a : Gen δ g s) (b : Fixes γ s) : ∃ k : ℤ, g ^ k = γ := (a.exists_zpow γ).imp fun k => h.ext a.1 (a.2.2.zpow k) b

theorem card (i : I) : Nat.card (MulAction.stabilizer Γ i) ∣ p := by
  simpa using Subgroup.card_dvd_of_injective (δ.comp (MulAction.stabilizer Γ i).subtype)
    ((injective_iff_map_eq_one _).2 fun γ e => Subtype.ext (h.free _ i e γ.2))

theorem le_fr (ne : s ≠ []) (n : ¬ ∃ g, Gen δ g s) : C.SupportedInSet W ≤ fr C W s := C.on_mono fun z m => ⟨m, fun γ f _ => by
  refine h.ext ne f (by simp [Fixes]) (by_contra fun k => n ?_)
  obtain ⟨k, e⟩ := exists_zpow (map_one δ ▸ k) (ofAdd 1)
  exact ⟨γ ^ k, ne, by simpa, f.zpow k⟩⟩

theorem vertex {H : Subgroup Γ} (pg : IsPGroup p H) {z} (m : z ∈ W) : ∃ i : I, ∀ γ : H, γ.1 • z = z → γ • i = i := by
  let K := H ⊓ MulAction.stabilizer Γ z
  have inj (γ) (k : γ ∈ K) (e : δ γ = 1) : γ = 1 := by
    obtain ⟨n, o⟩ := pg ⟨γ, k.1⟩
    replace o : γ ^ p ^ n = 1 := congrArg Subtype.val o
    induction n with
    | zero => simpa using o
    | succ n ih =>
      obtain ⟨i, f⟩ := h.neat (γ ^ p ^ n) (by rwa [← pow_mul]) z m (pow_mem k _).2
      exact ih (h.free _ i (by simp [e]) f)
  have := isCyclic_of_injective (δ.comp K.subtype) ((injective_iff_map_eq_one _).2 fun γ e => Subtype.ext (inj _ γ.2 e))
  obtain ⟨g, hg⟩ := this.exists_generator
  obtain ⟨i, f⟩ := h.neat g (inj _ (pow_mem g.2 _) (by simp [cyc_pow])) z m g.2.2
  refine ⟨i, fun γ e => ?_⟩
  obtain ⟨k, e⟩ := hg ⟨γ, γ.2, e⟩
  exact show γ.1 • i = i from (show g.1 ^ k = γ from congrArg Subtype.val e) ▸ (MulAction.stabilizer Γ i).zpow_mem f k

theorem glue {H : Subgroup Γ} {q n} {c : List I → L} (hc : ∀ s, s ≠ [] → c s ∈ C.SupportedInSet W) (e : Γ → List I → L)
    (eqv : ∀ γ ∈ H, ∀ g s, Gen δ g s → e (γ * g * γ⁻¹) (s.map (γ • ·)) = γ • e g s) (mem : ∀ g s, Gen δ g s → e g s ∈ iv C W q s)
    (sol : ∀ g s, s.length = n + 2 → Gen δ g s → c s - cob (e g) s ∈ fr C W s) :
    ∃ e, IsCochain H (iv C W q) e ∧ ∀ s, s.length = n + 2 → c s - cob e s ∈ fr C W s := by
  obtain ⟨E, pos, neg⟩ : ∃ E : List I → L, (∀ {g s}, Gen δ g s → E s = e g s) ∧ ∀ {s}, (¬ ∃ g, Gen δ g s) → E s = 0 := by
    refine ⟨fun s => if k : ∃ g, Gen δ g s then e k.choose s else 0, fun {g s} a => ?_, fun k => dif_neg k⟩
    have k : ∃ g, Gen δ g s := ⟨g, a⟩
    exact (dif_pos k).trans (congrArg (e · s) (h.ext a.1 k.choose_spec.2.2 a.2.2 (k.choose_spec.2.1.trans a.2.1.symm)))
  have m (s) : E s ∈ iv C W q s := (em (∃ g, Gen δ g s)).elim (fun ⟨g, a⟩ => pos a ▸ mem g s a) fun k => neg k ▸ zero_mem _
  refine ⟨E, ⟨fun s _ => m s, fun γ k s _ => ?_⟩, fun s l => ?_⟩ <;> obtain ⟨g, a⟩ | a := em (∃ g, Gen δ g s)
  · rw [pos a, pos (gen_conj.2 a), eqv γ k g s a]
  · rw [neg a, neg fun ⟨_, b⟩ => a ⟨_, gen_map.1 b⟩, smul_zero]
  · rw [cob_congr (c' := e g) fun t le k => pos ⟨by rintro rfl; simp [l] at k, a.2.1, fun i m => a.2.2 i (le m)⟩]
    exact sol g s l a
  · have ne := List.ne_nil_of_length_eq_add_one l
    exact h.le_fr C ne a (sub_mem (hc s ne) (cob_mem fun t _ _ => (m t).1))

variable [ContinuousConstSMul Γ Z]

theorem fr_smul {x} : x ∈ fr C W s → γ • x ∈ fr C W (s.map (γ • ·)) := C.smul_mem fun z m => ⟨h.stable γ z m.1, fun g f e => by
  simpa [mul_assoc, inv_mul_eq_one] using m.2 _ (fixes_map.1 f) (by simp [mul_smul, e])⟩

theorem smul_mem_iv_map {q x} (m : x ∈ iv C W q s) : γ • x ∈ iv C W q (s.map (γ • ·)) :=
  ⟨C.smul_mem (h.stable γ) m.1, fun k g f => by simpa [mul_smul, inv_smul_eq_iff] using m.2 k _ (fixes_map.1 f)⟩

variable [TotallySeparatedSpace Z]

theorem exists_mean (H : Subgroup Γ) [Finite H] (pg : IsPGroup p H) (m : g ∈ H) : ∃ μ : (I → L) →+ L, (∀ f, μ f ∈ C.SupportedInSet W) ∧
    (∀ O f, (∀ i, g • i = i → f i ∈ C.SupportedInSet O) → μ f ∈ C.SupportedInSet O) ∧ (∀ x ∈ C.SupportedInSet W, x - μ (fun _ => x) ∈ C.SupportedInSet {z ∈ W | g • z ≠ z}) ∧
    ∀ γ ∈ H, Commute γ g → ∀ f f', (∀ i, g • i = i → f' (γ • i) = γ • f i) → μ f' = γ • μ f := by
  obtain ⟨F, P, k⟩ := C.exists_part H (J := I) h.compact h.clopen (fun γ _ => h.stable γ) fun z => h.vertex pg
  refine ⟨.mk' (fun f => ∑ i ∈ F with g • i = i, C.cut (P i) (f i)) (by simp [Finset.sum_add_distrib]), ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  refine ⟨fun f => sum_mem fun i _ => C.cut_mem (k.clopen i) (k.le i),
    fun O f a => sum_mem fun i m => C.cut_mem' (k.clopen i) (a i (Finset.mem_filter.1 m).2), fun x a => ?_, fun γ a c f f' e => ?_⟩
  · nth_rw 1 [← C.cut_eq h.clopen a]
    rw [← k.sum, ← F.sum_filter_add_sum_filter_not fun i => g • i = i, add_sub_cancel_left]
    refine sum_mem fun i n => C.cut_mem (k.clopen i) fun z b => ⟨k.le i b, fun e => (Finset.mem_filter.1 n).2 (k.disj ?_ b)⟩
    exact (k.eqv ⟨g, m⟩ i).ge ⟨z, b, e⟩
  · have eq (i) : P (γ • i) = γ • P i := k.eqv ⟨γ, a⟩ i
    rw [Finset.smul_sum]
    refine (Finset.sum_equiv (MulAction.toPerm γ) (fun i => ?_) fun i m => ?_).symm
    · simp [k.mem, eq, show g • γ • i = γ • g • i by rw [← mul_smul, ← c.eq, mul_smul]]
    · simp [C.smul (k.clopen i), eq, e i (Finset.mem_filter.1 m).2]

omit h hp [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z] [TotallySeparatedSpace Z] in
theorem cone (μ : (I → L) →+ L) (c : List I → L) (s) :
    c s - cob (fun t => μ fun i => c (i :: t)) s = c s - μ (fun _ => c s) + μ fun i => cob c (i :: s) := by
  rw [← map_cob, sub_add, ← map_sub]
  congr 2; ext i; simp [cob_apply, cob_cons]

theorem ex_finite (H : Subgroup Γ) [Finite H] (pg : IsPGroup p H) (n) : EquivariantCochainsExactAt (I := I) H (fun _ => C.SupportedInSet W) (fun _ => ⊥) n := by
  intro c hc cl
  obtain ⟨μ, a, b, one, eqv⟩ := h.exists_mean C H pg H.one_mem
  refine ⟨fun t => μ fun i => c (i :: t), ⟨fun _ _ => a _, fun γ m s _ => eqv γ m (.one_right _) _ _ fun i _ => hc.eqv γ m (i :: s) (by simp)⟩, fun s l => ?_⟩
  have := C.cut_eq isClopen_empty (C.on_mono (by simp) (one _ (hc.mem s (List.ne_nil_of_length_eq_add_one l))))
  rw [cone, ← this, show (fun i => cob c (i :: s)) = 0 from funext fun i => cl _ (by simpa)]
  simp

theorem ex_sing (H : Subgroup Γ) [Finite H] (pg : IsPGroup p H) (q n) : EquivariantCochainsExactAt (I := I) H (iv C W q) (fr C W) n := by
  intro c hc cl
  obtain ⟨e, eqv, mem, sol⟩ := @shapiro Γ I L _ _ _ _ Γ (.compHom Γ MulAut.conj) H c n hc.eqv (fun g s x => Gen δ g s → x ∈ iv C W q s)
    (fun g s x => Gen δ g s → x ∈ fr C W s) (fun γ g s x a b => h.smul_mem_iv_map C (a (gen_conj.1 b))) (fun γ g s x a b => h.fr_smul C (a (gen_conj.1 b))) (by
    intro g
    obtain ⟨t, gt⟩ | k := em (∃ t : List I, Gen δ g t); swap
    · exact ⟨0, by simp, fun s a => (k ⟨s, a⟩).elim, fun s _ a => (k ⟨s, a⟩).elim⟩
    have o : g ^ p = 1 := h.ext gt.1 (by simpa using gt.2.2.zpow p) (by simp [Fixes]) (by simp [cyc_pow])
    have : Finite (Subgroup.zpowers g) := (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.1.pos, o⟩).finite_zpowers
    let φ := (H.subtype.comp ((Subgroup.centralizer {g}).subgroupOf H).subtype).noncommCoprod (Subgroup.zpowers g).subtype
      (by rintro a ⟨_, k, rfl⟩; exact Commute.zpow_right (a.2 g rfl).symm k)
    have : Finite φ.range := .of_surjective _ φ.rangeRestrict_surjective
    have mg : g ∈ φ.range := ⟨(1, ⟨g, Subgroup.mem_zpowers g⟩), one_mul g⟩
    obtain ⟨μ, a, b, one, eqv⟩ := h.exists_mean C φ.range (by
      obtain ⟨a, ha⟩ := (pg.to_subgroup ((Subgroup.centralizer {g}).subgroupOf H)).exists_card_eq
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp.1 (m := 1)).1 (by simpa using orderOf_dvd_of_pow_eq_one o)
      exact (IsPGroup.of_card (n := a + b) (by rw [Nat.card_prod, ha, Nat.card_zpowers, hb, pow_add])).of_surjective _ φ.rangeRestrict_surjective) mg
    have cons {s i γ} (k : Gen δ g s) (e : g • i = i) (f : Fixes γ s) : Fixes (γ : Γ) ((i : I) :: s) := by
      obtain ⟨j, rfl⟩ := h.zpow k f
      exact Fixes.zpow (List.forall_mem_cons.2 ⟨e, k.2.2⟩) j
    refine ⟨fun t => μ fun i => c (i :: t), fun γ m f s _ => ?_, fun s k => ⟨a _, fun hq γ f => ?_⟩, fun s l k => ?_⟩
    · have cm : Commute γ g := mul_inv_eq_iff_eq_mul.1 f
      exact eqv γ ⟨(⟨⟨γ, m⟩, Subgroup.mem_centralizer_singleton_iff.2 cm⟩, 1), mul_one γ⟩ cm _ _ fun i _ => hc.eqv γ m (i :: s) (by simp)
    · obtain ⟨j, rfl⟩ := h.zpow k f
      refine (eqv _ (zpow_mem mg j) (.zpow_self g j) _ _ fun i e => ?_).symm
      rw [cons k e f i (by simp), (hc.mem _ (by simp)).2 hq _ (cons k e f)]
    · rw [cone]
      refine add_mem (C.on_mono ?_ (one _ (hc.mem s k.1).1))
        (b _ _ fun i e => C.on_mono (by exact fun z m => ⟨m.1, fun γ f => m.2 γ (cons k e f)⟩) (cl (i :: s) (by simpa)))
      refine fun z m => ⟨m.1, fun γ f e => ?_⟩
      refine h.ext k.1 f (by simp [Fixes]) (by_contra fun ne => m.2 ?_)
      obtain ⟨j, hj⟩ := exists_zpow (map_one δ ▸ ne) (δ g)
      rw [← h.ext k.1 (f.zpow j) k.2.2 (by simpa)]
      exact (MulAction.stabilizer Γ z).zpow_mem e j)
  exact h.glue C (fun s n => (hc.mem s n).1) e (fun γ m g s k => eqv γ m g s k.1) mem sol

omit h hp [ContinuousConstSMul Γ Z] [TotallySeparatedSpace Z] in
theorem fr_mono (le : t ⊆ s) : fr C W t ≤ fr C W s := C.on_mono fun _ m => ⟨m.1, fun γ f => m.2 γ fun i k => f i (le k)⟩

omit h hp [TopologicalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z] [TotallySeparatedSpace Z] in
theorem rest {H : Subgroup Γ} {S S' N : List I → AddSubgroup L} {c e n} (hc : IsCochain H S c) (he : IsCochain H S' e)
    (sol : ∀ s, s.length = n + 2 → c s - cob e s ∈ N s) : ∃ r, IsCochain H N r ∧ (∀ s, s.length = n + 2 → r s = c s - cob e s) ∧
      ∀ s, s.length = n + 3 → cob r s = cob c s := by
  refine ⟨fun s => if s.length = n + 2 then c s - cob e s else 0, ⟨fun s _ => ?_, fun γ m s ne => ?_⟩, fun s l => if_pos l, fun s l => ?_⟩
  · split_ifs with l; exacts [sol s l, zero_mem _]
  · simp only [List.length_map]
    split_ifs with l
    · rw [hc.eqv γ m s ne, cob_mv (he.eqv γ m) (by omega), smul_sub]
    · simp
  · rw [cob_congr (c' := fun s => c s - cob e s) fun _ _ _ => if_pos (by omega), cob_sub, cob_cob, sub_zero]

variable [Countable Γ] {b : ℕ} (dim : HasHomologicalDimensionLE Γ b) (char : ∀ x : L, p • x = 0)
include dim char

theorem ex_free : ∀ n ≥ 1 + b + 2, EquivariantCochainsExactAt (I := I) (⊤ : Subgroup Γ) (fr C W) (fun _ => ⊥) n := by
  refine farrell_exact_top dim char h.card ⟨fun t s _ => fr_mono C, fun γ s _ x => h.fr_smul C, fun s ne K f x m inv => ?_⟩ ⟨by simp, by simp, by simp⟩ (by simp) ?_
  · have : Finite K := .of_injective (fun γ : K => δ γ) fun a b e => Subtype.ext (h.ext ne (f _ a.2) (f _ b.2) e)
    exact C.exists_norm K h.compact (fun _ m => m.1) (fun γ k z m => m.2 γ (f γ k)) m inv
  rintro H _ pg (_ | n) le c hc cl
  · omega
  obtain ⟨e, he, sol⟩ := h.ex_finite C H pg (n + 1) c ⟨fun s n => C.on_mono (fun _ m => m.1) (hc.mem s n), hc.eqv⟩ cl
  obtain ⟨f, hf, sol'⟩ := h.ex_sing C H pg False n e ⟨fun s n => ⟨he.mem s n, nofun⟩, he.eqv⟩
    fun s l => sub_eq_zero.1 (sol s l) ▸ hc.mem s (List.ne_nil_of_length_eq_add_one l)
  obtain ⟨r, hr, -, k⟩ := rest he hf sol'
  exact ⟨r, hr, fun s l => k s l ▸ sol s l⟩

theorem ex_ker : ∀ n ≥ 0 + b + 2, EquivariantCochainsExactAt (I := I) (⊤ : Subgroup δ.ker) (iv C W True) (fun s => iv C W True s ⊓ fr C W s) n := by
  have mono {t s : List I} (le : t ⊆ s) : iv C W True t ≤ iv C W True s := fun x m => ⟨m.1, fun k γ f => m.2 k γ fun i k => f i (le k)⟩
  have free (S : List I → AddSubgroup L) : ∀ s, s ≠ [] → ∀ K : Subgroup δ.ker, (∀ γ ∈ K, ∀ i ∈ s, γ • i = i) → ∀ x ∈ S s, (∀ γ ∈ K, γ • x = x) →
      ∃ y ∈ S s, ∑ᶠ γ : K, γ.1 • y = x := fun s ne K f x m _ => ⟨x, m, by
    obtain ⟨i, m⟩ := List.exists_mem_of_ne_nil _ ne
    exact (finsum_eq_single _ 1 fun γ n => (n (Subtype.ext (Subtype.ext (h.free _ i γ.1.2 (f _ γ.2 i m))))).elim).trans (one_smul _ _)⟩
  refine farrell_exact_top (dim.of_injective δ.ker.subtype Subtype.val_injective) char (fun i => ?_) ⟨fun _ _ _ => mono, fun γ s _ x => h.smul_mem_iv_map C, free _⟩
    ⟨fun _ _ _ l => inf_le_inf (mono l) (fr_mono C l), fun γ s _ x m => ⟨h.smul_mem_iv_map C m.1, h.fr_smul C m.2⟩, free _⟩ (by simp) fun H _ pg n _ c hc cl => ?_
  · rw [(Subgroup.eq_bot_iff_forall (MulAction.stabilizer δ.ker i)).2 fun γ m => Subtype.ext (h.free _ i γ.2 m)]; simp
  have : Finite (H.map δ.ker.subtype) := .of_surjective _ (MonoidHom.subgroupMap_surjective _ H)
  obtain ⟨e, he, sol⟩ := h.ex_sing C _ (pg.map δ.ker.subtype) True n c ⟨hc.mem, by rintro _ ⟨γ, m, rfl⟩; exact hc.eqv γ m⟩ fun s l => (cl s l).2
  exact ⟨e, ⟨he.mem, fun γ m => he.eqv γ ⟨γ, m, rfl⟩⟩, fun s l => AddSubgroup.mem_inf.2 ⟨sub_mem (hc.mem s (List.ne_nil_of_length_eq_add_one l))
    (cob_mem fun t le k => mono le (he.mem t (by rintro rfl; simp [l] at k))), sol s l⟩⟩

theorem ex {n} (le : b + 3 ≤ n) : EquivariantCochainsExactAt (I := I) (⊤ : Subgroup Γ) (fun _ => C.SupportedInSet W) (fun _ => ⊥) n := by
  intro c hc cl
  have fix {γ : Γ} {s : List I} (f : Fixes γ s) : s.map (γ • ·) = s := (List.map_congr_left f).trans s.map_id
  obtain ⟨e, he, sol⟩ := h.ex_ker C dim char n (by omega) c
    ⟨fun s n => ⟨hc.mem s n, fun _ γ f => by rw [← hc.eqv γ trivial s n, fix f]⟩, fun γ _ => hc.eqv γ trivial⟩ fun s l => bot_le (α := AddSubgroup L) (cl s l)
  obtain ⟨e, he, sol⟩ := h.glue C (H := ⊤) (q := True) hc.mem (fun _ => e) (fun γ _ g s k => by
    obtain ⟨j, hj⟩ := k.exists_zpow γ⁻¹
    have : e (s.map ((γ * g ^ j) • ·)) = (γ * g ^ j) • e s := he.eqv ⟨γ * g ^ j, by rw [δ.mem_ker, map_mul, hj]; simp⟩ trivial s k.1
    rwa [mul_smul, (he.mem s k.1).2 trivial _ (k.2.2.zpow j), List.map_congr_left (g := (γ • ·)) fun i m => by rw [mul_smul, k.2.2.zpow j i m]] at this)
    (fun g s k => he.mem s k.1) fun g s l _ => (sol s l).2
  obtain ⟨r, hr, eq, k⟩ := rest hc he sol
  obtain ⟨f, hf, sol⟩ := h.ex_free C dim char n (by omega) r hr fun s l => k s l ▸ cl s l
  refine ⟨fun s => e s + f s, ⟨fun s n => add_mem (he.mem s n).1 (C.on_mono (fun _ m => m.1) (hf.mem s n)), fun γ m s n => ?_⟩, fun s l => ?_⟩
  · rw [he.eqv γ m s n, hf.eqv γ m s n, smul_add]
  · rw [cob_add, ← sub_sub, ← eq s l]; exact sol s l

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd.Core
