import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.Foundations.Classes.LinearRelations
import Gln.GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Equiv Function

section Filter
variable {A A' : Type*} {S T : Set Site} {g : A → Perm Site}

structure IsFresh (S : Set Site) (g : A → Perm Site) : Prop where
  off (a) {s} : s ∈ S → g a s ∉ S
  inj {a b s t} : s ∈ S → t ∈ S → g a s = g b t → a = b

theorem IsFresh.mono (h : IsFresh S g) (l : T ⊆ S) : IsFresh T g := ⟨fun a _ m n => h.off a (l m) (l n), fun m n => h.inj (l m) (l n)⟩

theorem IsFresh.disjoint (h : IsFresh S g) (a) : Disjoint S (g a '' S) :=
  Set.disjoint_right.2 <| Set.forall_mem_image.2 fun _ => h.off a

theorem IsFresh.pairwise (h : IsFresh S g) : Pairwise fun a b => Disjoint (g a '' S) (g b '' S) :=
  fun _ _ n => Set.disjoint_image_image fun _ m _ m' e => n (h.inj m m' e)

variable (A) in
def fresh : Filter (A → Perm Site) := .ofCountableInter {p | ∀ᶠ S in Site.large, ∀ g, IsFresh S g → g ∈ p}
  (fun _ c h => ((eventually_countable_ball c).2 fun _ m => (h m).out).mono fun _ h g a p m => h p m g a)
  fun _ _ h l => h.out.mono fun _ h g a => l (h g a)

instance : CountableInterFilter (fresh A) := countableInter_ofCountableInter ..

theorem eventually_fresh {P : (A → Perm Site) → Prop} : (∀ᶠ g in fresh A, P g) ↔ ∃ S : Set Site, S.Countable ∧ ∀ g, IsFresh S g → P g :=
  ⟨Site.exists_large, fun ⟨_, c, h⟩ => (Site.eventually_subset c).mono fun _ l g f => h g (f.mono l)⟩

theorem eventually_isFresh (c : S.Countable) : ∀ᶠ g in fresh A, IsFresh S g := eventually_fresh.2 ⟨S, c, fun _ => id⟩

instance [Countable A] : (fresh A).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => by
  obtain ⟨S, c, h⟩ := eventually_fresh.1 m
  obtain ⟨g, k, d⟩ := exists_copies A Set.countable_empty c c (by simp)
  exact ⟨g, h g ⟨fun a _ m => (d a).notMem_of_mem_right ⟨_, m, rfl⟩, fun m m' e => by_contra fun n => (k.pairwise n).ne_of_mem ⟨_, m, rfl⟩ ⟨_, m', rfl⟩ e⟩⟩

theorem tendsto_fresh {I : Type*} {l : Filter I} {f : I → A → Perm Site} (h : ∀ S : Set Site, S.Countable → ∀ᶠ i in l, IsFresh S (f i)) :
    Tendsto f l (fresh A) := fun _ m => let ⟨S, c, k⟩ := eventually_fresh.1 m; (h S c).mono fun _ => k _

theorem tendsto_fresh_comp {e : A' → A} (i : Injective e) : Tendsto (fun g a => g (e a)) (fresh A) (fresh A') :=
  tendsto_fresh fun _ c => (eventually_isFresh c).mono fun _ h => ⟨fun _ => h.off _, fun m n e => i (h.inj m n e)⟩

theorem tendsto_fresh_mul [Countable A] (π : Perm Site) (h : A → Perm Site) : Tendsto (fun g a => π * g a * h a) (fresh A) (fresh A) :=
  tendsto_fresh fun S c => (eventually_isFresh ((c.preimage π.injective).union (Set.countable_iUnion fun a => c.image (h a)))).mono fun _ f =>
    have k (a) {s} (m : s ∈ S) : h a s ∈ π ⁻¹' S ∪ ⋃ a, h a '' S := .inr (Set.mem_iUnion.2 ⟨a, s, m, rfl⟩)
    ⟨fun a _ m n => f.off a (k a m) (.inl n), fun m n e => f.inj (k _ m) (k _ n) (π.injective e)⟩

theorem _root_.Filter.Eventually.fresh_inl {P : (A → Perm Site) → Prop} (h : ∀ᶠ g in fresh A, P g) :
    ∀ᶠ g in fresh (A ⊕ A'), P fun a => g (.inl a) := (tendsto_fresh_comp Sum.inl_injective).eventually h

theorem _root_.Filter.Eventually.fresh_inr {P : (A' → Perm Site) → Prop} (h : ∀ᶠ g in fresh A', P g) :
    ∀ᶠ g in fresh (A ⊕ A'), P fun a => g (.inr a) := (tendsto_fresh_comp Sum.inr_injective).eventually h

theorem _root_.Filter.Eventually.fresh_curry [Countable A] {P : (A ⊕ A' → Perm Site) → Prop} (h : ∀ᶠ g in fresh (A ⊕ A'), P g) :
    ∀ᶠ g in fresh A, ∀ᶠ g' in fresh A', P (Sum.elim g g') := by
  obtain ⟨S, c, h⟩ := eventually_fresh.1 h
  filter_upwards [eventually_isFresh c] with g f
  filter_upwards [eventually_isFresh (c.union (Set.countable_iUnion fun a => c.image (g a)))] with g' f'
  have k {a b s t} (m : s ∈ S) (n : t ∈ S) : g a s ≠ g' b t := fun e => f'.off b (.inl n) (.inr (Set.mem_iUnion.2 ⟨a, s, m, e⟩))
  refine h _ ⟨Sum.rec f.off (f'.mono Set.subset_union_left).off, ?_⟩
  rintro (a | a) (b | b) s t m n e
  exacts [congrArg _ (f.inj m n e), (k m n e).elim, (k n m e.symm).elim, congrArg _ (f'.inj (.inl m) (.inl n) e)]

end Filter

variable {Ω Ω' : Lin} {σ σ' ι : Type} [Finite σ] [Finite σ'] [Finite ι] {A : Type*} {K K' : σ → Ω.Sub Unit} {C : Ω.Sub σ} {S : Set Site}

def directSumSub₂ (K : σ → Ω.Sub Unit) : Ω.Sub σ := (Lin.Sub.pi K).reindex (prodPUnit σ)

def slotOf (C : Ω.Sub σ) (s : σ) : Ω.Sub Unit := C.map (.pull fun _ => s)

@[simp] theorem mem_directSumSub₂ {x} : x ∈ directSumSub₂ K ↔ ∀ s, (fun _ => x s) ∈ K s := by simp [directSumSub₂]
@[simp] theorem map_directSumSub (φ : Lax Ω Ω') (K : σ → Ω.Sub Unit) : φ (directSumSub₂ K) = directSumSub₂ fun s => φ (K s) := by simp [directSumSub₂]
protected theorem _root_.GaussianFoundations.Class.directSumSub_mem (P : Class Ω) (h : ∀ s, P (K s)) : P (directSumSub₂ K) := P.reindex (P.pi h)
theorem directSumSub_inf₂ (K K' : σ → Ω.Sub Unit) : (directSumSub₂ fun s => K s ⊓ K' s) = directSumSub₂ K ⊓ directSumSub₂ K' := by ext; simp [forall_and]
@[gcongr] theorem directSumSub_mono₂ (h : ∀ s, K s ≤ K' s) : directSumSub₂ K ≤ directSumSub₂ K' := fun _ m => mem_directSumSub₂.2 fun s => h s (mem_directSumSub₂.1 m s)
theorem directSum_sum_eq_prod (K : σ ⊕ σ' → Ω.Sub Unit) : directSumSub₂ K = (directSumSub₂ fun s => K (.inl s)).prod (directSumSub₂ fun s => K (.inr s)) := by ext; simp
theorem le_directSum_components (C : Ω.Sub σ) : C ≤ directSumSub₂ (slotOf C) := fun x m => mem_directSumSub₂.2 fun _ => Lin.Sub.mem_map.2 ⟨x, m, by simp⟩

section Ranked
variable [Ranked Ω] [Ranked Ω'] {σ : Type} [Fintype σ] (K K' : σ → Ω.Sub Unit)

@[simp] theorem rk_directSumSub : rk (directSumSub₂ K) = ∑ s, rk (K s) := by simp [directSumSub₂]
@[simp] theorem excess_directSumSub : exc (directSumSub₂ K) (directSumSub₂ K') = ∑ s, exc (K s) (K' s) := by simp [directSumSub₂]
@[simp] theorem dist_directSum₂ : dist (directSumSub₂ K) (directSumSub₂ K') = ∑ s, dist (K s) (K' s) := by simp [directSumSub₂]

def weightOf (C : Ω.Sub σ) : ℝ := ∑ s, rk (slotOf C s)

theorem weightOf_nonneg (C : Ω.Sub σ) : 0 ≤ weightOf C := Finset.sum_nonneg fun _ _ => rk_nonneg _
@[gcongr] theorem weightOf_mono {C C' : Ω.Sub σ} (h : C ≤ C') : weightOf C ≤ weightOf C' := by unfold weightOf slotOf; gcongr
@[simp] theorem weightOf_map (φ : Emb Ω Ω') (C : Ω.Sub σ) : weightOf (φ C) = weightOf C := by simp only [weightOf, slotOf, ← Hom.map_map, Emb.rk_eq]

end Ranked

variable [Sited Ω] [Sited Ω'] {p : σ → A}

def spread (p : σ → A) (K : σ → Ω.Sub Unit) (g : A → Perm Site) : Ω.Sub σ := directSumSub₂ fun s => perm (g (p s)) (K s)

structure Placed (S : Set Site) (p : σ → A) (K : σ → Ω.Sub Unit) : Prop where
  off (s) : On Sᶜ (K s)
  indep {s t} : p s ≠ p t → Indep (K s) (K t)

omit [Finite σ] in
theorem IsFresh.placed {T : Set Site} {g : A → Perm Site} (f : IsFresh (S ∪ T) g) (p : σ → A) (o : ∀ s, On T (K s)) : Placed S p fun s => perm (g (p s)) (K s) :=
  have (s : σ) := On.image (On.inr (S := S) (o s)) (g (p s))
  ⟨fun s => On.compl (this s) ((f.disjoint _).mono_left Set.subset_union_left), fun n => On.indep (this _) (this _) (f.pairwise n)⟩

theorem eventually_placed (c : S.Countable) (p : σ → A) (K : σ → Ω.Sub Unit) : ∀ᶠ g in fresh A, Placed S p fun s => perm (g (p s)) (K s) :=
  let ⟨_, t, o⟩ := exists_on_family K
  (eventually_isFresh (c.union t)).mono fun _ f => f.placed p o

theorem Placed.exists_sites (h : Placed S p K) : ∃ U : A → Set Site,
    (∀ a, (U a).Countable) ∧ (∀ s, On (U (p s)) (K s)) ∧ (∀ a, Disjoint S (U a)) ∧ Pairwise fun a b => Disjoint (U a) (U b) := by
  choose! D d e using fun s t (n : p s ≠ p t) => h.indep n
  choose V l c o using fun s => On.exists_countable
    (On.inter (h.off s) (On.iInter fun t : {t // p s ≠ p t} => On.inter (d s t t.2) (e t s t.2.symm)))
  refine ⟨fun a => ⋃ s : {s // p s = a}, V s, fun _ => Set.countable_iUnion fun _ => c _,
    fun s => On.mono (o s) (Set.subset_iUnion_of_subset ⟨s, rfl⟩ le_rfl),
    fun _ => Set.disjoint_iUnion_right.2 fun s => Set.disjoint_right.2 fun _ m => (l s m).1, fun a b n => ?_⟩
  simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  rintro ⟨t, rfl⟩ ⟨s, rfl⟩
  exact Set.disjoint_left.2 fun _ m m' => (Set.mem_iInter.1 (l t m').2 ⟨s, n.symm⟩).2 (Set.mem_iInter.1 (l s m).2 ⟨t, n⟩).1

variable [Countable A]

theorem Placed.conj (h : Placed S p K) (c : S.Countable) :
    ∀ᶠ g in fresh A, ∃ π : Perm Site, (∀ s ∈ S, π s = s) ∧ ∀ s, perm (g (p s)) (K s) = perm π (K s) := by
  obtain ⟨U, u, o, d, e⟩ := h.exists_sites
  filter_upwards [eventually_isFresh (c.union (Set.countable_iUnion u))] with g f
  have l (a) : g a '' U a ⊆ g a '' (S ∪ ⋃ a, U a) := Set.image_mono ((Set.subset_iUnion U a).trans Set.subset_union_right)
  have d' (a) := (f.disjoint a).mono Set.subset_union_left (l a)
  obtain ⟨π, k⟩ := Site.exists_glue (T := fun a : Option A => a.elim S U) (Option.rec c u) (fun a => a.elim 1 g)
    (by rintro (_ | a) (_ | b) n; exacts [(n rfl).elim, d b, (d a).symm, e (by simpa using n)])
    (by rintro (_ | a) (_ | b) n
        exacts [(n rfl).elim, by simpa using d' b, by simpa using (d' a).symm, (f.pairwise (by simpa using n)).mono (l a) (l b)])
  exact ⟨π, k none, fun s => (On.congr (o s) (k (some (p s)))).symm⟩

def atFresh (p : σ → A) (K : σ → Ω.Sub Unit) (Φ : Ω.Sub σ → ℝ) : ℝ := limUnder (fresh A) fun g => Φ (spread p K g)

variable {Φ : Ω.Sub σ → ℝ}

theorem atFresh_eq {c : ℝ} (h : ∀ᶠ g in fresh A, Φ (spread p K g) = c) : atFresh p K Φ = c := (tendsto_nhds_of_eventually_eq h).limUnder_eq

attribute [irreducible] atFresh

theorem Placed.eventually_eq (h : Placed S p K) (c : S.Countable) (i : ∀ π : Perm Site, (∀ s ∈ S, π s = s) → ∀ Z, Φ (perm π Z) = Φ Z) :
    ∀ᶠ g in fresh A, Φ (spread p K g) = Φ (directSumSub₂ K) :=
  (h.conj c).mono fun g ⟨π, f, e⟩ => by simp only [spread, e, ← i π f (directSumSub₂ K), map_directSumSub]

theorem eventually_atFresh (p : σ → A) (K : σ → Ω.Sub Unit) (c : S.Countable) (i : ∀ π : Perm Site, (∀ s ∈ S, π s = s) → ∀ Z, Φ (perm π Z) = Φ Z) :
    ∀ᶠ g in fresh A, Φ (spread p K g) = atFresh p K Φ := by
  obtain ⟨g₀, h⟩ := (eventually_placed c p K).exists
  have : ∀ᶠ g in fresh A, Φ (spread p K g) = Φ (spread p K g₀) := by
    simpa [spread, perm_mul] using (tendsto_fresh_mul 1 g₀⁻¹).eventually (h.eventually_eq c i)
  rwa [atFresh_eq this]

def solCount (p : σ → A) (C : Ω.Sub σ) (K : σ → Ω.Sub Unit) : ℝ := atFresh p K fun Z => rk (Z ⊓ C)

theorem rk_perm_inf (o : On S C) (π : Perm Site) (f : ∀ s ∈ S, π s = s) (Z : Ω.Sub σ) : rk (perm π Z ⊓ C) = rk (Z ⊓ C) := by
  rw [← (perm π).rk_eq (Z ⊓ C), Hom.map_inf, On.fixed o f]

theorem eventually_solCount (p : σ → A) (C : Ω.Sub σ) (K : σ → Ω.Sub Unit) : ∀ᶠ g in fresh A, rk (spread p K g ⊓ C) = solCount p C K :=
  let ⟨_, c, o⟩ := exists_on C
  eventually_atFresh (Φ := fun Z => rk (Z ⊓ C)) p K c (rk_perm_inf o)

omit [Finite σ] [Countable A] in
theorem Placed.mono {T : Set Site} (h : Placed S p K) (l : T ⊆ S) : Placed T p K := ⟨fun s => On.mono (h.off s) (Set.compl_subset_compl.2 l), h.indep⟩

theorem Placed.solCount_eq (h : Placed S p K) (o : On S C) : solCount p C K = rk (directSumSub₂ K ⊓ C) :=
  let ⟨_, l, c, o⟩ := On.exists_countable o
  atFresh_eq ((h.mono l).eventually_eq (Φ := fun Z => rk (Z ⊓ C)) c (rk_perm_inf o))

variable (p C K)

theorem solCount_nonneg : 0 ≤ solCount p C K := let ⟨_, h⟩ := (eventually_solCount p C K).exists; h ▸ rk_nonneg _
theorem solCount_le_rk : solCount p C K ≤ rk C := let ⟨_, h⟩ := (eventually_solCount p C K).exists; h ▸ rk_mono inf_le_right

theorem solCount_map (j : SitedFieldEmbedding Ω Ω') : solCount p (j C) (fun s => j (K s)) = solCount p C K :=
  atFresh_eq <| (eventually_solCount p C K).mono fun g h => by rw [← h, ← j.rk_eq]; simp [spread]

theorem solCount_perm (h : A → Perm Site) : solCount p C (fun s => perm (h (p s)) (K s)) = solCount p C K :=
  atFresh_eq <| by simpa [spread, perm_mul] using (tendsto_fresh_mul 1 h).eventually (eventually_solCount p C K)

theorem solCount_perm_coeff (π : Perm Site) : solCount p (perm π C) K = solCount p C K :=
  atFresh_eq <| ((tendsto_fresh_mul π⁻¹ 1).eventually (eventually_solCount p C K)).mono fun g h => by
    rw [← h, ← (perm π).rk_eq (_ ⊓ C)]; simp [spread, perm_mul]

end Grand
