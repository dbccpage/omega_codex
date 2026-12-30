import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.FreeDiagram
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.SchwartzFunctions
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
variable {p : ℕ} [Fact p.Prime] {k G H W W' M N Y U : Type} [Field k] [Group G] [Group H] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

def tws (ω : G →* k) (ρ : Representation k G M) : Representation k G M :=
  ⟨⟨fun γ => ω γ • ρ γ, by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul_comm]⟩

@[simp] theorem twistedRepresentation_apply (ω : G →* k) (ρ : Representation k G M) (γ m) : tws ω ρ γ m = ω γ • ρ γ m := rfl

abbrev plain (ρ : Representation k G M) (σ : Representation k G N) : CarrierData k G Unit M N := ⟨1, ρ, σ, fun _ => ⊤, fun _ _ _ _ _ => id⟩

theorem plain_means [Mean p M] [Mean p N] {ρ : Representation k G M} {σ : Representation k G N} (a : ∀ γ, IsMean p (ρ γ)) (b : ∀ γ, IsMean p (σ γ)) :
    (plain ρ σ).Means p := ⟨a, b, fun _ => ⟨fun _ _ => trivial⟩⟩

abbrev CarrierData.res (X : CarrierData k G W M N) (π : W' → W) (h : ∀ γ w, X.act γ (π w) = π w) : CarrierData k G W' M N :=
  ⟨1, X.ρ, X.σ, fun S => X.car (π '' S), fun γ _ _ l => X.map_mem γ (by rintro _ ⟨w, m, rfl⟩; exact ⟨w, l m, (h γ w).symm⟩)⟩

def optAct (a : G →* Equiv.Perm W) : G →* Equiv.Perm (Option W) :=
  .mk' (fun γ => (a γ).optionCongr) fun _ _ => by rw [map_mul]; exact Equiv.optionCongr_trans _ _

def Sends (a : G →* Equiv.Perm W) (σ : Representation k G N) (A B : Set W → Submodule k N) : Prop :=
  ∀ γ {S T}, Set.MapsTo (a γ) S T → ∀ y ∈ A S, σ γ y ∈ B T

section
variable {a : G →* Equiv.Perm W} {σ : Representation k G N} {A B A' B' : Set W → Submodule k N}

theorem Sends.bot : Sends a σ ⊥ B := by simp [Sends]
theorem Sends.of_le (h : Sends a σ A B) (l : ∀ S, A' S ≤ A S) : Sends a σ A' B := fun γ _ _ m y k => h γ m y (l _ k)

theorem Sends.opt (h₁ : Sends a σ A A') (h₂ : Sends a σ A B') (h₃ : Sends a σ B B') : Sends (optAct a) σ (opt A B) (opt A' B') := fun γ S T l => by
  have m : Set.MapsTo (a γ) (some ⁻¹' S) (some ⁻¹' T) := fun _ m => l m
  unfold EisensteinKronecker₂.opt; split_ifs with x y
  exacts [h₃ γ m, (y (l x)).elim, h₂ γ m, h₁ γ m]

theorem opt_ind (P : Submodule k N → Prop) (S) (a : P (A (some ⁻¹' S))) (b : P (B (some ⁻¹' S))) : P (opt A B S) := by unfold opt; split_ifs <;> assumption

theorem opt_closed [Mean p N] (a : ∀ S, MeanClosed p (A S : Set N)) (b : ∀ S, MeanClosed p (B S : Set N)) (S) : MeanClosed p ((opt A B S : Submodule k N) : Set N) :=
  opt_ind (fun T : Submodule k N => MeanClosed p (T : Set N)) S (a _) (b _)

theorem bot_closed [Mean p N] (S) : MeanClosed p ((⊥ : Set W → Submodule k N) S : Set N) := inferInstanceAs (MeanClosed p ((⊥ : Submodule k N) : Set N))
end

theorem smul_mean₂ [CharP k p] [PerfectRing k p] {A : Type} [CommRing A] [Algebra k A] [CharP A p] [PerfectRing A p] : IsMean₂ p fun (c : k) (a : A) => c • a :=
  fun v w => by simp only [Algebra.smul_def]; rw [IsMean.hom (algebraMap k A) v]; exact IsMean₂.mul _ _

variable [TopologicalSpace Y] [TopologicalSpace U] {O : Set Y}

def mulRep (a : G →* Y ≃ₜ Y) (m : G → Y → k) (lc : ∀ γ, IsLocallyConstant (m γ)) (one : ∀ y, m 1 y = 1) (mul : ∀ γ δ y, m (γ * δ) y = m γ (a δ y) * m δ y)
    (O : Set Y) (h : ∀ γ, Set.MapsTo (a γ) O O) : Representation k G (SchwartzSubmodule₂ k k O) where
  toFun γ := scRep a (.trivial k G k) O h γ ∘ₗ ⟨⟨fun f => ⟨fun y => m γ y * f.1 y,
    (lc γ).mul f.2.1, f.2.2.1.mul_left, fun y n => mul_eq_zero_of_right _ (f.2.2.2 y n)⟩,
    fun _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)⟩, fun _ _ => Subtype.ext (funext fun _ => mul_left_comm _ _ _)⟩
  map_one' := by ext; simp [one]
  map_mul' _ _ := by ext; simp [mul, mul_assoc]

theorem mulRep_apply (a : G →* Y ≃ₜ Y) (m : G → Y → k) (lc one mul h γ f y) :
    (mulRep a m lc one mul O h γ f).1 y = m γ ((a γ).symm y) * f.1 ((a γ).symm y) := rfl

theorem mulRep_mean [CharP k p] [PerfectRing k p] {a : G →* Y ≃ₜ Y} {m : G → Y → k} {lc one mul h} (γ) : IsMean p (mulRep a m lc one mul O h γ) :=
  fun v => Subtype.ext (funext fun y => IsMean₂.mul.right (m γ ((a γ).symm y)) fun i => (v i).1 ((a γ).symm y))

def SchwartzSubmodule₂.incl {O' : Set Y} (l : O ⊆ O') : SchwartzSubmodule₂ k M O →+ SchwartzSubmodule₂ k M O' := .mk' (fun f => ⟨f.1, f.2.1, f.2.2.1, fun y n => f.2.2.2 y (mt (@l y) n)⟩) fun _ _ => rfl

variable (k O) in
def within (T : Set Y) : AddSubgroup (SchwartzSubmodule₂ k k O) := ⟨⟨⟨{f | ∀ y ∉ T, f.1 y = 0}, by simp +contextual⟩, by simp⟩, by simp⟩

theorem within_mono : Monotone (within k O) := fun _ _ l _ h y n => h y (mt (@l y) n)

theorem within_le {T : Set Y} {B : AddSubgroup (SchwartzSubmodule₂ k k O)} (h : ∀ y ∈ T, ∃ V, IsClopen V ∧ y ∈ V ∧ within k O (V ∩ T) ≤ B) : within k O T ≤ B := fun f m => by
  have cl : tsupport f.1 = support f.1 := (f.2.1.isOpen_fiber 0).isClosed_compl.closure_eq
  obtain ⟨V, -, l, h⟩ : ∃ V, IsClopen V ∧ tsupport f.1 ⊆ V ∧ within k O (V ∩ T) ≤ B := by
    refine f.2.2.1.induction_on ⟨∅, isClopen_empty, subset_rfl, fun g z => ?_⟩ (fun _ _ l ⟨V, a, b, c⟩ => ⟨V, a, l.trans b, c⟩) ?_ fun y k => ?_
    · rw [show g = 0 from Subtype.ext (funext fun y => z y (·.1))]; exact zero_mem _
    · rintro _ _ ⟨V, a, b, c⟩ ⟨V', a', b', c'⟩
      refine ⟨_, a.union a', Set.union_subset_union b b', fun g z => ?_⟩
      let u : SchwartzSubmodule₂ k k O := ⟨V.indicator g.1, (LocallyConstant.indicator ⟨g.1, g.2.1⟩ a).2, g.2.2.1.mono (by simp), by simp +contextual [g.2.2.2]⟩
      rw [← add_sub_cancel u g]
      refine add_mem (c fun y n => ?_) (c' fun y n => ?_) <;> by_cases v : y ∈ V <;> simp [u, v] <;> refine z y ?_
      exacts [(n ⟨v, ·.2⟩), fun h => n ⟨h.1.resolve_left v, h.2⟩]
    · obtain ⟨V, a, b, c⟩ := h y (by_contra fun n => cl.le k (m y n))
      exact ⟨V, nhdsWithin_le_nhds (a.2.mem_nhds b), V, a, subset_rfl, c⟩
  exact h fun y n => (not_and_or.1 n).elim (fun n => image_eq_zero_of_notMem_tsupport (mt (@l y) n)) (m y)

variable (p) in
theorem CarrierData.Central.ex_char [CharP k p] [Algebra (ZMod p) k] [Module (ZMod p) N] {X : CarrierData k G W (SchwartzSubmodule₂ k k O) N} {A : Subgroup G} [A.Normal] (ce : X.Central A)
    {T : Set W → Set Y} (st : X.Stab ⊤ fun S => within k O (T S)) (h : ∀ S, ∀ y ∈ T S, ∃ a ∈ A, (∀ x ∈ X.car S, X.σ a x = x) ∧
      ∃ m : Y → k, IsLocallyConstant m ∧ IsOfFinOrder (m y) ∧ m y ≠ 1 ∧ ∀ f y, (X.ρ a f).1 y = m y * f.1 y) : X.IsRelativelyExact ⊤ ⊥ fun S => within k O (T S) := by
  refine (ce.ex_of_good p .bot ⟨st.1, fun γ _ => st.2 γ trivial⟩ bot_le fun S => le_sup_of_le_right (within_le fun y t => ?_)).top p .bot st
  obtain ⟨a, ha, fix, m, lc, fin, ne, eq⟩ := h S y t
  have : NeZero (orderOf (m y)) := ⟨fin.orderOf_pos.ne'⟩
  have n0 := (IsPrimitiveRoot.orderOf (m y)).neZero'.1
  refine ⟨_, lc.isClopen_fiber (m y), rfl, fun g z => AddSubgroup.subset_closure ⟨within_mono Set.inter_subset_right z, orderOf (m y),
    fun i => (⟨a, ha⟩ ^ i.1)⁻¹, fun _ => DistribSMul.toAddMonoidHom N (-(orderOf (m y) : k)⁻¹),
    fun _ x h => ⟨Submodule.smul_mem _ _ h, fun _ _ => (map_smul _ _ _).symm⟩, fun f mem => ?_⟩⟩
  have e1 : X.ρ a g = m y • g := by
    ext x; by_cases e : m x = m y
    exacts [by simp [eq, e], by simp [eq, z x (e ·.1)]]
  have e2 (i : ℕ) : X.ρ (a ^ i) g = m y ^ i • g := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, e1, smul_smul, pow_succ]
  have e3 (i : ℕ) (x) : X.σ (a ^ i)⁻¹ (f x) = f x := by
    refine (congrArg _ ?_).trans (X.σ.inv_self_apply _ _)
    rw [map_pow, Module.End.pow_apply, iterate_fixed (fix _ (mem x))]
  simp only [Subgroup.coe_inv, Subgroup.coe_pow, inv_inv, e2, e3]
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_const, ← map_sum, ← Finset.sum_smul]
  rw [← Finset.sum_range (m y ^ ·), geom_sum_eq ne, pow_orderOf_eq_one]
  simp [← Nat.cast_smul_eq_nsmul k, n0]

variable (k U O) in
def SchwartzSubmodule₂.curry [T2Space Y] [T2Space U] : SchwartzSubmodule₂ k k {y : Y × U | y.1 ∈ O} ≃+ SchwartzSubmodule₂ k (SchwartzSubmodule₂ k k (.univ : Set U)) O where
  toFun f :=
    have m : f.1 ∈ OrientedSphereDiagram.schwartzFunctions₃ k _ := ⟨f.2.1, f.2.2.1⟩
    ⟨fun x => ⟨fun l => f.1 (x, l), (OrientedSphereDiagram.slice_mem_schwartz m x).1, (OrientedSphereDiagram.slice_mem_schwartz m x).2, by simp⟩, .desc _ Subtype.val (OrientedSphereDiagram.curry_schwartz_locallyConstant_compactSupport m).1 Subtype.val_injective,
      (OrientedSphereDiagram.curry_schwartz_locallyConstant_compactSupport m).2.mono fun _ => mt fun e => Subtype.ext e, fun x n => Subtype.ext (funext fun l => f.2.2.2 (x, l) n)⟩
  invFun f := ⟨fun y => (f.1 y.1).1 y.2, (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
    ((f.2.1.eventually_eq y.1).prod_nhds ((f.1 y.1).2.1.eventually_eq y.2)).mono fun z h => by rw [h.1, h.2],
    .of_support_subset_isCompact (IsCompact.prod f.2.2.1 ((OrientedSphereDiagram.finite_range f.2.1 f.2.2.1).isCompact_biUnion fun g _ => g.2.2.1))
      fun y n => ⟨subset_tsupport _ fun e => n (by simp [e]), Set.mem_biUnion ⟨y.1, rfl⟩ (subset_tsupport _ n)⟩, fun y n => by simp [f.2.2.2 y.1 n]⟩
  map_add' _ _ := rfl

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
