import Gln.GaussianModel.AllRanks.ModeratePlaces.Moderate

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {I : Type*} {J : Type} {𝒰 : Ultrafilter J} {l : Filter I}

variable (𝒰 l) in
def late : Filter (J → I) := .countableGenerate {s | ∃ p : J → I → Prop, (∀ j, ∀ᶠ i in l, p j i) ∧ {f | ∀ᶠ j in 𝒰, p j (f j)} = s}

instance : CountableInterFilter (late 𝒰 l) := by unfold late; infer_instance

theorem eventually_diagonal_of_eventually_eventually {p : J → I → Prop} (h : ∀ᶠ j in 𝒰, ∀ᶠ i in l, p j i) : ∀ᶠ f in late 𝒰 l, ∀ᶠ j in 𝒰, p j (f j) :=
  mem_of_superset (CountableGenerateSets.basic ⟨fun j i => (∀ᶠ i in l, p j i) → p j i, fun _ => eventually_imp_distrib_left.2 id, rfl⟩) fun _ => h.mp

theorem eventually_eventually_comp_of_eventually {p : I → Prop} (h : ∀ᶠ i in l, p i) : ∀ᶠ f in late 𝒰 l, ∀ᶠ j in 𝒰, p (f j) :=
  eventually_diagonal_of_eventually_eventually (p := fun _ => p) (.of_forall fun _ => h)

theorem tendsto_comp_sequenceFilter {I' : Type*} {l' : Filter I'} {T : I → I'} (t : Tendsto T l l') : Tendsto (fun f j => T (f j)) (late 𝒰 l) (late 𝒰 l') :=
  le_countableGenerate_iff_of_countableInterFilter.2 fun _ ⟨p, a, e⟩ => e ▸ eventually_diagonal_of_eventually_eventually (p := fun j i => p j (T i)) (.of_forall fun j => t.eventually (a j))

theorem frequently_forall_comp_of_eventually [l.NeBot] [u : Unbounded (𝒰 : Filter J)] {q : I → Prop} (h : ∀ᶠ i in l, q i) : ∃ᶠ f in late 𝒰 l, ∀ j, q (f j) := fun m => by
  obtain ⟨S, s, c, k⟩ := mem_countableGenerate_iff.1 m
  obtain ⟨N, t⟩ := u.out
  obtain ⟨e, i⟩ := Set.countable_iff_exists_injective.1 c
  choose p a b using fun x : S => s x.2
  choose f x y using fun j => (h.and (((Set.finite_Iic (N j)).preimage i.injOn).eventually_all.2 fun x _ => a x j)).exists
  exact k (fun s m => (b ⟨s, m⟩).subset ((t.eventually_ge_atTop (e ⟨s, m⟩)).mono fun j => y j _)) x

theorem eventually_forall_of_locally {U : Type*} [TopologicalSpace U] [SecondCountableTopology U] [CountableInterFilter l] {A : Set U} {p : U → I → Prop}
    (h : ∀ u ∈ A, ∃ V ∈ 𝓝 u, ∀ᶠ i in l, ∀ u ∈ V, u ∈ A → p u i) : ∀ᶠ i in l, ∀ u ∈ A, p u i := by
  choose! V n k using h
  obtain ⟨s, le, c, e⟩ := TopologicalSpace.countable_cover_nhdsWithin fun u m => mem_nhdsWithin_of_mem_nhds (t := A) (n u m)
  filter_upwards [(eventually_countable_ball c).2 fun u m => k u (le m)] with i k u m
  obtain ⟨x, a, b⟩ := Set.mem_iUnion₂.1 (e m)
  exact k x a u b m

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {β ι : Type} [Finite ι] (h : β → Height k F) {s t δ ε : ℝ}

def Sized (X : Ω.Sub ι) (s δ : ℝ) : Prop := F X ∧ ∀ b, HasSize ((h b).emb X) s δ

variable (l) in
def Fine (X : I → Ω.Sub ι) : Prop := ∃ s : ℕ, ∀ δ > 0, ∀ᶠ i in l, Sized h (X i) s δ

variable {h}

theorem Sized.mono {X : Ω.Sub ι} (x : Sized h X s δ) (a : s ≤ t) (b : δ ≤ ε) : Sized h X t ε := ⟨x.1, fun c => (x.2 c).mono a b⟩

theorem Sized.move {X Y : Ω.Sub ι} (x : Sized h X s δ) (y : F Y) (d : dist X Y ≤ ε) : Sized h Y s (δ + ε) :=
  ⟨y, fun b => (x.2 b).move (((h b).emb.dist_eq x.1 y).trans_le d)⟩

theorem fine_of_forall [Finite β] {X : I → Ω.Sub ι} (m : ∀ᶠ i in l, F (X i)) (a : ∀ b, ∃ s, ∀ δ > 0, ∀ᶠ i in l, HasSize ((h b).emb (X i)) s δ) : Fine l h X := by
  choose s a using a
  obtain ⟨t, le⟩ := Finite.exists_le s
  exact ⟨⌈t⌉₊, fun δ p => m.and (eventually_all.2 fun b => (a b δ p).mono fun _ z => z.mono ((le b).trans (Nat.le_ceil t)) le_rfl)⟩

variable [Countable J]

variable (h 𝒰) in
def sized : Class (FieldUltrapower 𝒰 Ω) where
  Mem X := ∃ s, USize h 𝒰 X s 0
  top := ⟨0, .top⟩
  inf := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.inf b).mono le_rfl (by simp)⟩
  map x := x.imp fun _ a => a.map _
  comap x := x.imp fun _ a => a.comap _

theorem sized_le : sized 𝒰 h ≤ (bounded h 𝒰).toClass := fun _ _ _ ⟨_, a⟩ => a.bounded

theorem le_sized (l : k ≤ F) : (k.upow 𝒰).toClass ≤ sized 𝒰 h := fun _ _ _ a => ⟨0, .const l a⟩

theorem usize_ultralimit {X : J → Ω.Sub ι} (a : ∀ ε > 0, ∀ᶠ j in 𝒰, Sized h (X j) s (δ + ε)) : USize h 𝒰 (ulim 𝒰 X) s δ := by
  classical
  refine ⟨fun j => if F (X j) then X j else ⊤, ultralimit_congr₄ ((a 1 one_pos).mono fun _ m => by simp [m.1]), fun j => ?_, fun b ε p => (a ε p).mono fun j m => ?_⟩
  · dsimp only; split; exacts [‹_›, F.top]
  · simpa [m.1] using (m.2 b).mono (by linarith) le_rfl

theorem sized_ultralimit {X : J → Ω.Sub ι} (a : ∀ m : ℕ, ∀ᶠ j in 𝒰, Sized h (X j) s (1 / (m + 1))) : sized 𝒰 h (ulim 𝒰 X) :=
  ⟨s, usize_ultralimit fun ε p => have ⟨m, l⟩ := exists_nat_one_div_lt p; (a m).mono fun _ z => z.mono le_rfl (by linarith)⟩

theorem Fine.late {X : I → Ω.Sub ι} (x : Fine l h X) : ∀ᶠ f in late 𝒰 l, sized 𝒰 h (ulim 𝒰 fun j => X (f j)) :=
  have ⟨_, a⟩ := x
  (eventually_countable_forall.2 fun m : ℕ => eventually_eventually_comp_of_eventually (a (1 / (m + 1)) (by positivity))).mono fun _ => sized_ultralimit

theorem eventually_sized_ulim {U : Type*} [TopologicalSpace U] [SecondCountableTopology U] {X : U → I → Ω.Sub ι} (x : ∀ u, Fine l h (X u))
    (c : ∀ u, ∀ ε > 0, ∃ V ∈ 𝓝 u, ∀ᶠ i in l, ∀ u' ∈ V, F (X u' i) ∧ dist (X u i) (X u' i) ≤ ε) :
    ∀ᶠ f in late 𝒰 l, ∀ u, sized 𝒰 h (ulim 𝒰 fun j => X u (f j)) := by
  choose s x using x
  have (t m : ℕ) : ∀ᶠ f in late 𝒰 l, ∀ u ∈ {u | s u = t}, ∀ᶠ j in 𝒰, Sized h (X u (f j)) t (1 / (m + 1)) := eventually_forall_of_locally fun u e => by
    have p : (0 : ℝ) < 1 / (m + 1) / 2 := by positivity
    obtain ⟨V, n, c⟩ := c u _ p
    exact ⟨V, n, (eventually_eventually_comp_of_eventually ((x u _ p).and c)).mono fun f a u' m _ => a.mono fun j a =>
      (a.1.move (a.2 u' m).1 (a.2 u' m).2).mono (Nat.cast_le.2 (le_of_eq e)) (add_halves _).le⟩
  exact (eventually_countable_forall.2 fun t => eventually_countable_forall.2 (this t)).mono fun f a u => sized_ultralimit fun m => a _ m u rfl

end Grand.Value
