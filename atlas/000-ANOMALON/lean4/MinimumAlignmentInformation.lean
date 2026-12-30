import Mathlib

universe u v w t t'

namespace MinimumAlignmentInformation

/-!
## 1. Set-Hypergraphs, Proper Colorings, and Chromatic Number
-/

@[ext]
structure Hypergraph (V : Type u) where
  edges : Set (Set V)

namespace Hypergraph

def NoEmptyEdge {V : Type u} (H : Hypergraph V) : Prop :=
  ∀ e ∈ H.edges, e.Nonempty

def Monochromatic {V : Type u} {T : Type t} (c : V → T) (e : Set V) : Prop :=
  ∃ t : T, ∀ v ∈ e, c v = t

def IsProperColoring {V : Type u} {T : Type t} (H : Hypergraph V) (c : V → T) : Prop :=
  ∀ e ∈ H.edges, ¬ Monochromatic c e

theorem monochromatic_iff_of_nonempty {V : Type u} {T : Type t}
    {c : V → T} {e : Set V} (he : e.Nonempty) :
    Monochromatic c e ↔ ∀ u ∈ e, ∀ v ∈ e, c u = c v := by
  constructor
  · rintro ⟨col, hcol⟩ u hu v hv
    rw [hcol u hu, hcol v hv]
  · intro h
    rcases he with ⟨u₀, hu₀⟩
    exact ⟨c u₀, fun v hv => h v hv u₀ hu₀⟩

theorem not_isProperColoring_of_singleton_mem {V : Type u} {T : Type t}
    {H : Hypergraph V} {v : V} (hv : ({v} : Set V) ∈ H.edges) (c : V → T) :
    ¬ H.IsProperColoring c := by
  intro hc
  refine hc {v} hv ⟨c v, fun u hu => ?_⟩
  rw [Set.mem_singleton_iff.mp hu]

-- Reflection of proper colorings along arbitrary color post-composition (constructive).
theorem isProperColoring_of_comp {V : Type u} {T : Type t} {T' : Type t'}
    {H : Hypergraph V} {c : V → T} {g : T → T'}
    (hg : H.IsProperColoring (g ∘ c)) : H.IsProperColoring c := by
  intro e he hmono
  rcases hmono with ⟨col, hcol⟩
  exact hg e he ⟨g col, fun v hv => congrArg g (hcol v hv)⟩

-- Preservation along injective post-composition requires no empty hyperedges.
theorem isProperColoring_comp_of_injective {V : Type u} {T : Type t} {T' : Type t'}
    {H : Hypergraph V} (hne : H.NoEmptyEdge) {c : V → T} {g : T → T'}
    (hg : Function.Injective g) (hc : H.IsProperColoring c) :
    H.IsProperColoring (g ∘ c) := by
  intro e he hmono
  rcases hne e he with ⟨v₀, hv₀⟩
  rcases hmono with ⟨col', hcol'⟩
  refine hc e he ⟨c v₀, fun v hv => hg ?_⟩
  rw [hcol' v hv, hcol' v₀ hv₀]

theorem isProperColoring_of_edges_subset {V : Type u} {T : Type t}
    {H₁ H₂ : Hypergraph V} (hsub : H₁.edges ⊆ H₂.edges) {c : V → T}
    (hc : H₂.IsProperColoring c) : H₁.IsProperColoring c :=
  fun e he => hc e (hsub he)

def iUnion {V : Type u} {ι : Type v} (H : ι → Hypergraph V) : Hypergraph V where
  edges := ⋃ i, (H i).edges

theorem isProperColoring_iUnion_iff {V : Type u} {ι : Type v} {T : Type t}
    (H : ι → Hypergraph V) (c : V → T) :
    (Hypergraph.iUnion H).IsProperColoring c ↔ ∀ i, (H i).IsProperColoring c := by
  constructor
  · intro hc i e he
    exact hc e (Set.mem_iUnion.mpr ⟨i, he⟩)
  · intro hc e he
    rcases Set.mem_iUnion.mp he with ⟨i, hei⟩
    exact hc i e hei

-- Constructive quotient compression into the vertex universe.
theorem isProperColoring_quotient_ker {V : Type u} {T : Type t}
    {H : Hypergraph V} {c : V → T} (hc : H.IsProperColoring c) :
    H.IsProperColoring (Quotient.mk (Setoid.ker c)) := by
  let g : Quotient (Setoid.ker c) → T := Quotient.lift c (fun _ _ h => h)
  exact isProperColoring_of_comp (g := g) hc

def Colorable {V : Type u} (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperColoring c

noncomputable def chromaticNumber {V : Type u} (H : Hypergraph V) : ENat :=
  sInf { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ H.Colorable k }

theorem Colorable.chromaticNumber_le {V : Type u} {H : Hypergraph V} {k : ℕ}
    (hc : H.Colorable k) : H.chromaticNumber ≤ (k : ENat) :=
  sInf_le ⟨k, rfl, hc⟩

theorem Colorable.mono_of_noEmptyEdge {V : Type u} {H : Hypergraph V}
    (hne : H.NoEmptyEdge) {m k : ℕ} (hm : H.Colorable m) (hmk : m ≤ k) :
    H.Colorable k := by
  rcases hm with ⟨c, hc⟩
  refine ⟨Fin.castLE hmk ∘ c, isProperColoring_comp_of_injective hne ?_ hc⟩
  intro a b hab
  exact Fin.ext (congrArg Fin.val hab)

theorem chromaticNumber_eq_top_iff {V : Type u} (H : Hypergraph V) :
    H.chromaticNumber = ⊤ ↔ ∀ k : ℕ, ¬ H.Colorable k := by
  constructor
  · intro htop k hk
    have hle : (⊤ : ENat) ≤ (k : ENat) := htop ▸ hk.chromaticNumber_le
    have hne : (k : ENat) ≠ ⊤ := by simp
    exact hne (top_le_iff.mp hle)
  · intro hnone
    have hempty : { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ H.Colorable k } = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, -, hk⟩
      exact hnone k hk
    rw [chromaticNumber, hempty, sInf_empty]

theorem chromaticNumber_ne_top_iff {V : Type u} (H : Hypergraph V) :
    H.chromaticNumber ≠ ⊤ ↔ ∃ k : ℕ, H.Colorable k := by
  rw [ne_eq, chromaticNumber_eq_top_iff]
  exact Classical.not_forall_not

theorem exists_isLeast_colorable {V : Type u} {H : Hypergraph V}
    (h : ∃ k : ℕ, H.Colorable k) :
    ∃ k : ℕ, H.chromaticNumber = (k : ENat) ∧ IsLeast { m : ℕ | H.Colorable m } k := by
  classical
  let k₀ := Nat.find h
  have hk₀ : H.Colorable k₀ := Nat.find_spec h
  have hmin : ∀ m : ℕ, H.Colorable m → k₀ ≤ m := fun m hm => Nat.find_min' h hm
  refine ⟨k₀, ?_, hk₀, fun m hm => hmin m hm⟩
  apply le_antisymm
  · exact hk₀.chromaticNumber_le
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (hmin m hm)

theorem chromaticNumber_eq_of_isLeast {V : Type u} {H : Hypergraph V} {k : ℕ}
    (hk : H.Colorable k) (hmin : ∀ m : ℕ, H.Colorable m → k ≤ m) :
    H.chromaticNumber = (k : ENat) := by
  apply le_antisymm
  · exact hk.chromaticNumber_le
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (hmin m hm)

theorem chromaticNumber_le_natCast_iff {V : Type u} (H : Hypergraph V) (k : ℕ) :
    H.chromaticNumber ≤ (k : ENat) ↔ ∃ m ≤ k, H.Colorable m := by
  constructor
  · intro hle
    have hne : H.chromaticNumber ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      have hk : (k : ENat) ≠ ⊤ := by simp
      exact hk (top_le_iff.mp hle)
    rcases exists_isLeast_colorable ((chromaticNumber_ne_top_iff H).mp hne) with ⟨m, hm, hleast⟩
    rw [hm] at hle
    exact ⟨m, Nat.cast_le.mp hle, hleast.1⟩
  · rintro ⟨m, hmk, hm⟩
    exact le_trans hm.chromaticNumber_le (Nat.cast_le.mpr hmk)

theorem chromaticNumber_le_natCast_iff_of_noEmptyEdge {V : Type u} {H : Hypergraph V}
    (hne : H.NoEmptyEdge) (k : ℕ) :
    H.chromaticNumber ≤ (k : ENat) ↔ H.Colorable k := by
  rw [chromaticNumber_le_natCast_iff]
  constructor
  · rintro ⟨m, hmk, hm⟩
    exact hm.mono_of_noEmptyEdge hne hmk
  · intro hk
    exact ⟨k, le_rfl, hk⟩

theorem chromaticNumber_eq_zero_of_isEmpty {V : Type u} [IsEmpty V] (H : Hypergraph V) :
    H.chromaticNumber = 0 := by
  have h0 : H.Colorable 0 := ⟨fun v => isEmptyElim v, fun e _ ⟨col, _⟩ => Fin.elim0 col⟩
  exact le_antisymm (by simpa using h0.chromaticNumber_le) (zero_le _)

theorem chromaticNumber_mono {V : Type u} {H₁ H₂ : Hypergraph V}
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.chromaticNumber ≤ H₂.chromaticNumber := by
  refine le_sInf ?_
  rintro n ⟨k, rfl, c, hc⟩
  exact sInf_le ⟨k, rfl, c, isProperColoring_of_edges_subset hsub hc⟩

theorem iSup_chromaticNumber_le_iUnion {V : Type u} {ι : Type v} (H : ι → Hypergraph V) :
    ⨆ i, (H i).chromaticNumber ≤ (Hypergraph.iUnion H).chromaticNumber := by
  refine iSup_le (fun i => chromaticNumber_mono ?_)
  intro e he
  exact Set.mem_iUnion.mpr ⟨i, he⟩

theorem chromaticNumber_eq_top_of_singleton_mem {V : Type u} {H : Hypergraph V}
    {v : V} (hv : ({v} : Set V) ∈ H.edges) : H.chromaticNumber = ⊤ :=
  (chromaticNumber_eq_top_iff H).mpr (fun _ ⟨c, hc⟩ =>
    not_isProperColoring_of_singleton_mem hv c hc)

-- Cardinal-valued colorability and chromatic number.
def ColorableCard {V : Type u} (H : Hypergraph V) (κ : Cardinal.{u}) : Prop :=
  ∃ (T : Type u), Cardinal.mk T = κ ∧ ∃ c : V → T, H.IsProperColoring c

def IsColorable {V : Type u} (H : Hypergraph V) : Prop :=
  ∃ (T : Type u) (c : V → T), H.IsProperColoring c

theorem exists_colorableCard_le_of_properColoring {V : Type u} {T : Type t}
    {H : Hypergraph V} {c : V → T} (hc : H.IsProperColoring c) :
    ∃ κ : Cardinal.{u}, H.ColorableCard κ ∧
      Cardinal.lift.{t, u} κ ≤ Cardinal.lift.{u, t} (Cardinal.mk T) := by
  let Q : Type u := Quotient (Setoid.ker c)
  let q : V → Q := Quotient.mk (Setoid.ker c)
  let g : Q → T := Quotient.lift c (fun _ _ h => h)
  have hg : Function.Injective g := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_)
    exact Quotient.sound hab
  have hq : H.IsProperColoring q := isProperColoring_quotient_ker hc
  refine ⟨Cardinal.mk Q, ⟨Q, rfl, q, hq⟩, ?_⟩
  let g' : ULift.{t} Q → ULift.{u} T := fun x => ULift.up (g x.down)
  have hg' : Function.Injective g' := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact congrArg ULift.up (hg (congrArg ULift.down hxy))
  have hle := Cardinal.mk_le_of_injective hg'
  simpa only [Cardinal.mk_uLift] using hle

noncomputable def cardChromaticNumber {V : Type u} (H : Hypergraph V) : Cardinal.{u} :=
  sInf { κ : Cardinal.{u} | H.ColorableCard κ }

theorem isLeast_cardChromaticNumber {V : Type u} {H : Hypergraph V} (h : H.IsColorable) :
    IsLeast { κ : Cardinal.{u} | H.ColorableCard κ } H.cardChromaticNumber := by
  rcases h with ⟨T, c, hc⟩
  have hne : ({ κ : Cardinal.{u} | H.ColorableCard κ }).Nonempty :=
    ⟨Cardinal.mk T, T, rfl, c, hc⟩
  refine ⟨csInf_mem hne, fun κ hκ => csInf_le ⟨0, fun _ _ => zero_le _⟩ hκ⟩

end Hypergraph

/-!
## 2. Relational Acceptable Answers and Generalized `tagged_iff`
-/

def CompatibleAt {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (x : X) (S : Set M) : Prop :=
  ∃ y : Y, ∀ m ∈ S, Acc m x y

def Compatible {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (S : Set M) : Prop :=
  ∀ x : X, CompatibleAt Acc x S

def IncompatibleAt {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (x : X) (S : Set M) : Prop :=
  ¬ CompatibleAt Acc x S

def Incompatible {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (S : Set M) : Prop :=
  ¬ Compatible Acc S

theorem CompatibleAt.anti {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {x : X} {S₁ S₂ : Set M}
    (hsub : S₁ ⊆ S₂) (h : CompatibleAt Acc x S₂) : CompatibleAt Acc x S₁ := by
  rcases h with ⟨y, hy⟩
  exact ⟨y, fun m hm => hy m (hsub hm)⟩

theorem Compatible.anti {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {S₁ S₂ : Set M}
    (hsub : S₁ ⊆ S₂) (h : Compatible Acc S₂) : Compatible Acc S₁ :=
  fun x => (h x).anti hsub

theorem Incompatible.mono {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {S₁ S₂ : Set M}
    (hsub : S₁ ⊆ S₂) (h : Incompatible Acc S₁) : Incompatible Acc S₂ :=
  fun h₂ => h (h₂.anti hsub)

def sliceIncompatHypergraph {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (x : X) : Hypergraph M where
  edges := { S : Set M | S.Nonempty ∧ IncompatibleAt Acc x S }

def sliceIncompatHypergraphAll {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (x : X) : Hypergraph M where
  edges := { S : Set M | IncompatibleAt Acc x S }

def incompatHypergraph {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Hypergraph M where
  edges := { S : Set M | S.Nonempty ∧ Incompatible Acc S }

def incompatHypergraphAll {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Hypergraph M where
  edges := { S : Set M | Incompatible Acc S }

theorem sliceIncompatHypergraph_noEmptyEdge {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (x : X) : (sliceIncompatHypergraph Acc x).NoEmptyEdge :=
  fun _ h => h.1

theorem incompatHypergraph_noEmptyEdge {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : (incompatHypergraph Acc).NoEmptyEdge :=
  fun _ h => h.1

theorem incompatHypergraph_eq_iUnion {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    incompatHypergraph Acc = Hypergraph.iUnion (sliceIncompatHypergraph Acc) := by
  ext S
  simp only [incompatHypergraph, Hypergraph.iUnion, sliceIncompatHypergraph,
    Set.mem_setOf_eq, Set.mem_iUnion, Incompatible, Compatible, IncompatibleAt]
  constructor
  · rintro ⟨hS, hinc⟩
    rw [not_forall] at hinc
    rcases hinc with ⟨x, hx⟩
    exact ⟨x, hS, hx⟩
  · rintro ⟨x, hS, hx⟩
    exact ⟨hS, fun h => hx (h x)⟩

theorem incompatHypergraphAll_eq_iUnion {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    incompatHypergraphAll Acc = Hypergraph.iUnion (sliceIncompatHypergraphAll Acc) := by
  ext S
  simp only [incompatHypergraphAll, Hypergraph.iUnion, sliceIncompatHypergraphAll,
    Set.mem_setOf_eq, Set.mem_iUnion, Incompatible, Compatible, IncompatibleAt]
  exact not_forall

-- Mode-only decoders: total vs range-restricted (to handle non-surjective tag maps).
def IsModeDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) (d : T → X → Y) : Prop :=
  ∀ m : M, ∀ x : X, Acc m x (d (τ m) x)

def ModeTaggedSolvable {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) : Prop :=
  ∃ d : T → X → Y, IsModeDecoder Acc τ d

def IsRangeModeDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) (d : Set.range τ → X → Y) : Prop :=
  ∀ m : M, ∀ x : X, Acc m x (d ⟨τ m, m, rfl⟩ x)

def ModeRangeTaggedSolvable {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) : Prop :=
  ∃ d : Set.range τ → X → Y, IsRangeModeDecoder Acc τ d

-- Soundness (fully constructive, no choice).
theorem modeTaggedSolvable_sound {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeTaggedSolvable Acc τ) :
    ∀ t : T, Compatible Acc (τ ⁻¹' {t}) := by
  rcases h with ⟨d, hd⟩
  intro col x
  refine ⟨d col x, fun m hm => ?_⟩
  have hEq : τ m = col := hm
  rw [← hEq]
  exact hd m x

theorem modeTaggedSolvable_sound_coloring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeTaggedSolvable Acc τ) :
    (incompatHypergraphAll Acc).IsProperColoring τ := by
  have hcomp := modeTaggedSolvable_sound h
  intro e he hmono
  rcases hmono with ⟨col, hcol⟩
  have hsub : e ⊆ τ ⁻¹' {col} := fun m hm => hcol m hm
  exact he ((hcomp col).anti hsub)

theorem modeRangeTaggedSolvable_sound {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeRangeTaggedSolvable Acc τ) :
    ∀ t ∈ Set.range τ, Compatible Acc (τ ⁻¹' {t}) := by
  rcases h with ⟨d, hd⟩
  intro col hcol x
  refine ⟨d ⟨col, hcol⟩ x, fun m hm => ?_⟩
  have hEq : τ m = col := hm
  have hsubEq : (⟨τ m, m, rfl⟩ : Set.range τ) = ⟨col, hcol⟩ := Subtype.ext hEq
  rw [← hsubEq]
  exact hd m x

theorem modeRangeTaggedSolvable_sound_coloring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeRangeTaggedSolvable Acc τ) :
    (incompatHypergraph Acc).IsProperColoring τ := by
  have hcomp := modeRangeTaggedSolvable_sound h
  intro e he hmono
  rcases he with ⟨⟨m₀, hm₀⟩, hinc⟩
  rcases hmono with ⟨col, hcol⟩
  have hmem : col ∈ Set.range τ := ⟨m₀, hcol m₀ hm₀⟩
  have hsub : e ⊆ τ ⁻¹' {col} := fun m hm => hcol m hm
  exact hinc ((hcomp col hmem).anti hsub)

-- Effective constructive decoder extraction (zero classical axioms).
def modeDecoderOfFiberWitness {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T)
    (w : ∀ col : T, ∀ x : X, { y : Y // ∀ m : M, τ m = col → Acc m x y }) :
    T → X → Y :=
  fun col x => (w col x).1

theorem modeDecoderOfFiberWitness_isModeDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T)
    (w : ∀ col : T, ∀ x : X, { y : Y // ∀ m : M, τ m = col → Acc m x y }) :
    IsModeDecoder Acc τ (modeDecoderOfFiberWitness Acc τ w) :=
  fun m x => (w (τ m) x).2 m rfl

def findWitnessInList {α : Type w} (P : α → Prop) [DecidablePred P] :
    (l : List α) → (∃ a ∈ l, P a) → { a : α // a ∈ l ∧ P a }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
  | a :: l, h =>
    if ha : P a then
      ⟨a, List.Mem.head l, ha⟩
    else
      let r := findWitnessInList P l (by
        rcases h with ⟨b, hb, hPb⟩
        cases hb with
        | head => exact False.elim (ha hPb)
        | tail _ hbl => exact ⟨b, hbl, hPb⟩)
      ⟨r.1, List.Mem.tail a r.2.1, r.2.2⟩

def effectiveModeDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T)
    (modes : List M) (menu : List Y)
    [DecidableEq T] [∀ m x y, Decidable (Acc m x y)]
    (hmenu : ∀ col : T, ∀ x : X, ∃ y ∈ menu, ∀ m ∈ modes, τ m = col → Acc m x y) :
    T → X → Y :=
  fun col x =>
    (findWitnessInList (fun y => ∀ m ∈ modes, τ m = col → Acc m x y) menu (hmenu col x)).1

theorem effectiveModeDecoder_isModeDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T)
    (modes : List M) (menu : List Y)
    [DecidableEq T] [∀ m x y, Decidable (Acc m x y)]
    (hmodes : ∀ m : M, m ∈ modes)
    (hmenu : ∀ col : T, ∀ x : X, ∃ y ∈ menu, ∀ m ∈ modes, τ m = col → Acc m x y) :
    IsModeDecoder Acc τ (effectiveModeDecoder Acc τ modes menu hmenu) :=
  fun m x => (findWitnessInList _ menu (hmenu (τ m) x)).2.2 m (hmodes m) rfl

-- Classical completeness and generalized relational `tagged_iff`.
theorem modeTaggedSolvable_complete {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T}
    (h : ∀ col : T, Compatible Acc (τ ⁻¹' {col})) :
    ModeTaggedSolvable Acc τ := by
  refine ⟨fun col x => Classical.choose (h col x), fun m x => ?_⟩
  exact Classical.choose_spec (h (τ m) x) m rfl

theorem modeRangeTaggedSolvable_complete {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T}
    (h : ∀ col ∈ Set.range τ, Compatible Acc (τ ⁻¹' {col})) :
    ModeRangeTaggedSolvable Acc τ := by
  refine ⟨fun col x => Classical.choose (h col.1 col.2 x), fun m x => ?_⟩
  exact Classical.choose_spec (h (τ m) ⟨m, rfl⟩ x) m rfl

theorem modeTagged_iff {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) :
    ModeTaggedSolvable Acc τ ↔ ∀ col : T, Compatible Acc (τ ⁻¹' {col}) :=
  ⟨modeTaggedSolvable_sound, modeTaggedSolvable_complete⟩

theorem modeRangeTagged_iff {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) :
    ModeRangeTaggedSolvable Acc τ ↔ ∀ col ∈ Set.range τ, Compatible Acc (τ ⁻¹' {col}) :=
  ⟨modeRangeTaggedSolvable_sound, modeRangeTaggedSolvable_complete⟩

theorem modeTagged_iff_isProperColoring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) :
    ModeTaggedSolvable Acc τ ↔ (incompatHypergraphAll Acc).IsProperColoring τ := by
  constructor
  · exact modeTaggedSolvable_sound_coloring
  · intro hc
    apply modeTaggedSolvable_complete
    intro col
    by_contra hinc
    exact hc (τ ⁻¹' {col}) hinc ⟨col, fun _ hm => hm⟩

theorem modeRangeTagged_iff_isProperColoring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (τ : M → T) :
    ModeRangeTaggedSolvable Acc τ ↔ (incompatHypergraph Acc).IsProperColoring τ := by
  constructor
  · exact modeRangeTaggedSolvable_sound_coloring
  · intro hc
    apply modeRangeTaggedSolvable_complete
    intro col hmem
    rcases hmem with ⟨m₀, hm₀⟩
    by_contra hinc
    exact hc (τ ⁻¹' {col}) ⟨⟨m₀, hm₀⟩, hinc⟩ ⟨col, fun _ hm => hm⟩

-- Total vs range-restricted decoders and non-surjective degenerate edge case.
theorem modeRangeTaggedSolvable_of_total {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeTaggedSolvable Acc τ) :
    ModeRangeTaggedSolvable Acc τ := by
  rcases h with ⟨d, hd⟩
  exact ⟨fun col x => d col.1 x, fun m x => hd m x⟩

theorem modeTaggedSolvable_of_range {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T}
    (h : ModeRangeTaggedSolvable Acc τ)
    (hside : Function.Surjective τ ∨ IsEmpty X ∨ Nonempty Y ∨ Nonempty M) :
    ModeTaggedSolvable Acc τ := by
  have hr := modeRangeTaggedSolvable_sound h
  apply modeTaggedSolvable_complete
  intro col x
  by_cases hmem : col ∈ Set.range τ
  · exact hr col hmem x
  · rcases hside with hsurj | hemptyX | ⟨y₀⟩ | ⟨m₀⟩
    · exact False.elim (hmem (hsurj col))
    · exact isEmptyElim x
    · exact ⟨y₀, fun m hm => False.elim (hmem ⟨m, hm⟩)⟩
    · rcases hr (τ m₀) ⟨m₀, rfl⟩ x with ⟨y₀, _⟩
      exact ⟨y₀, fun m hm => False.elim (hmem ⟨m, hm⟩)⟩

theorem modeTaggedSolvable_iff_range_of_surjective
    {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (hsurj : Function.Surjective τ) :
    ModeTaggedSolvable Acc τ ↔ ModeRangeTaggedSolvable Acc τ :=
  ⟨modeRangeTaggedSolvable_of_total, fun h => modeTaggedSolvable_of_range h (Or.inl hsurj)⟩

-- Countermodel: non-surjective tag map on empty modes with empty answer carrier.
theorem emptyModes_nonSurjective_counterexample :
    let Acc : Empty → Unit → Empty → Prop := fun m _ _ => Empty.elim m
    let τ : Empty → Unit := Empty.elim
    ModeRangeTaggedSolvable Acc τ ∧ ¬ ModeTaggedSolvable Acc τ := by
  refine ⟨⟨fun col => False.elim (by rcases col with ⟨_, m, _⟩; exact Empty.elim m),
    fun m => Empty.elim m⟩, ?_⟩
  rintro ⟨d, _⟩
  exact Empty.elim (d () ())

-- Functional specialization recovering `AnomalonTransfer.tagged_iff`.
def functionalAcc {M : Type u} {X : Type v} {Y : Type w} (f : M → X → Y) :
    M → X → Y → Prop :=
  fun m x y => y = f m x

theorem functional_modeRangeTagged_iff {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (f : M → X → Y) (τ : M → T) :
    ModeRangeTaggedSolvable (functionalAcc f) τ ↔
      ∀ m₁ m₂ : M, τ m₁ = τ m₂ → ∀ x : X, f m₁ x = f m₂ x := by
  rw [modeRangeTagged_iff]
  constructor
  · intro h m₁ m₂ hEq x
    rcases h (τ m₁) ⟨m₁, rfl⟩ x with ⟨y, hy⟩
    have h1 : y = f m₁ x := hy m₁ rfl
    have h2 : y = f m₂ x := hy m₂ hEq.symm
    exact h1.symm.trans h2
  · intro h col hmem x
    rcases hmem with ⟨m₀, hm₀⟩
    refine ⟨f m₀ x, fun m hm => ?_⟩
    exact h m₀ m (hm₀.trans hm.symm) x

theorem functional_modeTagged_iff {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (f : M → X → Y) (τ : M → T) :
    ModeTaggedSolvable (functionalAcc f) τ ↔
      (∀ m₁ m₂ : M, τ m₁ = τ m₂ → ∀ x : X, f m₁ x = f m₂ x) ∧
      (Nonempty T → Nonempty X → Nonempty Y) := by
  rw [modeTagged_iff]
  constructor
  · intro h
    refine ⟨fun m₁ m₂ hEq x => ?_, fun ⟨col⟩ ⟨x⟩ => ?_⟩
    · rcases h (τ m₁) x with ⟨y, hy⟩
      exact (hy m₁ rfl).symm.trans (hy m₂ hEq.symm)
    · rcases h col x with ⟨y, _⟩
      exact ⟨y⟩
  · rintro ⟨hfac, hne⟩ col x
    by_cases hmem : ∃ m₀ : M, τ m₀ = col
    · rcases hmem with ⟨m₀, hm₀⟩
      exact ⟨f m₀ x, fun m hm => hfac m₀ m (hm₀.trans hm.symm) x⟩
    · rcases hne ⟨col⟩ ⟨x⟩ with ⟨y₀⟩
      exact ⟨y₀, fun m hm => False.elim (hmem ⟨m, hm⟩)⟩

theorem functional_modeTagged_iff_of_nonempty {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    [Nonempty M] (f : M → X → Y) (τ : M → T) :
    ModeTaggedSolvable (functionalAcc f) τ ↔
      ∀ m₁ m₂ : M, τ m₁ = τ m₂ → ∀ x : X, f m₁ x = f m₂ x := by
  rw [functional_modeTagged_iff]
  refine ⟨And.left, fun h => ⟨h, fun _ ⟨x⟩ => ?_⟩⟩
  rcases ‹Nonempty M› with ⟨m₀⟩
  exact ⟨f m₀ x⟩

-- Constructive quotient compression (eliminates unused tags and lands in `Type u`).
theorem modeTaggedSolvable_quotient_ker {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeRangeTaggedSolvable Acc τ) :
    ModeTaggedSolvable Acc (Quotient.mk (Setoid.ker τ)) := by
  rcases h with ⟨d, hd⟩
  let g : Quotient (Setoid.ker τ) → Set.range τ :=
    Quotient.lift (fun m => ⟨τ m, m, rfl⟩) (fun _ _ hEq => Subtype.ext hEq)
  exact ⟨fun q x => d (g q) x, fun m x => hd m x⟩

-- Preservation vs reflection for tag maps, mode pullbacks, and relation weakening.
theorem modeTaggedSolvable_reflect_comp {M : Type u} {X : Type v} {Y : Type w}
    {T : Type t} {T' : Type t'} {Acc : M → X → Y → Prop} {τ : M → T} {g : T → T'}
    (h : ModeTaggedSolvable Acc (g ∘ τ)) : ModeTaggedSolvable Acc τ := by
  rcases h with ⟨d, hd⟩
  exact ⟨fun col x => d (g col) x, fun m x => hd m x⟩

theorem modeRangeTaggedSolvable_reflect_comp {M : Type u} {X : Type v} {Y : Type w}
    {T : Type t} {T' : Type t'} {Acc : M → X → Y → Prop} {τ : M → T} {g : T → T'}
    (h : ModeRangeTaggedSolvable Acc (g ∘ τ)) : ModeRangeTaggedSolvable Acc τ := by
  rcases h with ⟨d, hd⟩
  refine ⟨fun col x => d ⟨g col.1, ?_⟩ x, fun m x => hd m x⟩
  rcases col.2 with ⟨m, rfl⟩
  exact ⟨m, rfl⟩

theorem modeRangeTaggedSolvable_preserve_comp_injective {M : Type u} {X : Type v} {Y : Type w}
    {T : Type t} {T' : Type t'} {Acc : M → X → Y → Prop} {τ : M → T} {g : T → T'}
    (hg : Function.Injective g) (h : ModeRangeTaggedSolvable Acc τ) :
    ModeRangeTaggedSolvable Acc (g ∘ τ) := by
  rw [modeRangeTagged_iff_isProperColoring] at h ⊢
  exact Hypergraph.isProperColoring_comp_of_injective (incompatHypergraph_noEmptyEdge Acc) hg h

theorem modeTaggedSolvable_nonInjective_not_preserved :
    let Acc : Bool → Unit → Bool → Prop := fun m _ y => y = m
    let τ : Bool → Bool := id
    let g : Bool → Unit := fun _ => ()
    ModeTaggedSolvable Acc τ ∧ ¬ ModeTaggedSolvable Acc (g ∘ τ) := by
  refine ⟨⟨fun b _ => b, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨d, hd⟩
  have h1 : d () () = false := hd false ()
  have h2 : d () () = true := hd true ()
  have hft : false = true := h1.symm.trans h2
  cases hft

theorem modeTaggedSolvable_pullback_preserve {M : Type u} {M' : Type t'} {X : Type v}
    {Y : Type w} {T : Type t} {Acc : M → X → Y → Prop} (φ : M' → M) {τ : M → T}
    (h : ModeTaggedSolvable Acc τ) :
    ModeTaggedSolvable (fun m' => Acc (φ m')) (τ ∘ φ) := by
  rcases h with ⟨d, hd⟩
  exact ⟨d, fun m' x => hd (φ m') x⟩

theorem modeTaggedSolvable_pullback_reflect_surjective {M : Type u} {M' : Type t'} {X : Type v}
    {Y : Type w} {T : Type t} {Acc : M → X → Y → Prop} {φ : M' → M}
    (hφ : Function.Surjective φ)
    (h : ∃ τ' : M' → T, ModeTaggedSolvable (fun m' => Acc (φ m')) τ') :
    ∃ τ : M → T, ModeTaggedSolvable Acc τ := by
  rcases h with ⟨τ', d, hd⟩
  let s : M → M' := fun m => Classical.choose (hφ m)
  refine ⟨fun m => τ' (s m), d, fun m x => ?_⟩
  have hsm : φ (s m) = m := Classical.choose_spec (hφ m)
  have hacc := hd (s m) x
  rwa [hsm] at hacc

theorem modeTaggedSolvable_pullback_nonSurjective_not_reflected :
    let Acc : Unit → Unit → Empty → Prop := fun _ _ _ => False
    let φ : Empty → Unit := Empty.elim
    (∃ τ' : Empty → Empty, ModeTaggedSolvable (fun m' => Acc (φ m')) τ') ∧
      ¬ (∃ τ : Unit → Empty, ModeTaggedSolvable Acc τ) := by
  refine ⟨⟨id, fun e => Empty.elim e, fun m' => Empty.elim m'⟩, ?_⟩
  rintro ⟨τ, _⟩
  exact Empty.elim (τ ())

theorem isModeDecoder_weaken {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc₁ Acc₂ : M → X → Y → Prop} (hle : ∀ m x y, Acc₁ m x y → Acc₂ m x y)
    {τ : M → T} {d : T → X → Y} (hd : IsModeDecoder Acc₁ τ d) :
    IsModeDecoder Acc₂ τ d :=
  fun m x => hle m x (d (τ m) x) (hd m x)

/-!
## 3. Feasibility vs Minimality and the Exact Chromatic Number Theorem
-/

def Serial {M : Type u} {X : Type v} {Y : Type w} (Acc : M → X → Y → Prop) : Prop :=
  ∀ m : M, ∀ x : X, ∃ y : Y, Acc m x y

def ModeFeasible {M : Type u} {X : Type v} {Y : Type w} (Acc : M → X → Y → Prop) : Prop :=
  ∃ (T : Type u) (τ : M → T), ModeTaggedSolvable Acc τ

theorem modeFeasible_iff_serial {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    ModeFeasible Acc ↔ Serial Acc := by
  constructor
  · rintro ⟨T, τ, d, hd⟩ m x
    exact ⟨d (τ m) x, hd m x⟩
  · intro hser
    refine ⟨M, id, fun m x => Classical.choose (hser m x), fun m x => ?_⟩
    exact Classical.choose_spec (hser m x)

theorem modeFeasible_iff_no_singleton_edge {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    ModeFeasible Acc ↔ ∀ m : M, ({m} : Set M) ∉ (incompatHypergraph Acc).edges := by
  rw [modeFeasible_iff_serial]
  constructor
  · intro hser m hm
    refine hm.2 (fun x => ?_)
    rcases hser m x with ⟨y, hy⟩
    exact ⟨y, fun m' hm' => by rw [Set.mem_singleton_iff.mp hm']; exact hy⟩
  · intro hno m x
    have hcomp : Compatible Acc ({m} : Set M) := by
      by_contra hinc
      exact hno m ⟨Set.singleton_nonempty m, hinc⟩
    rcases hcomp x with ⟨y, hy⟩
    exact ⟨y, hy m rfl⟩

theorem modeFeasible_iff_isColorable {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    ModeFeasible Acc ↔ (incompatHypergraph Acc).IsColorable := by
  constructor
  · rintro ⟨T, τ, h⟩
    exact ⟨T, τ, (modeRangeTagged_iff_isProperColoring Acc τ).mp (modeRangeTaggedSolvable_of_total h)⟩
  · rintro ⟨T, c, hc⟩
    have hr : ModeRangeTaggedSolvable Acc c :=
      (modeRangeTagged_iff_isProperColoring Acc c).mpr hc
    exact ⟨Quotient (Setoid.ker c), Quotient.mk (Setoid.ker c), modeTaggedSolvable_quotient_ker hr⟩

def HasModeTagging {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) : Prop :=
  ∃ τ : M → Fin k, ModeTaggedSolvable Acc τ

def HasRangeModeTagging {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) : Prop :=
  ∃ τ : M → Fin k, ModeRangeTaggedSolvable Acc τ

noncomputable def minModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : ENat :=
  sInf { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ HasModeTagging Acc k }

noncomputable def minRangeModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : ENat :=
  sInf { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ HasRangeModeTagging Acc k }

theorem hasModeTagging_iff_colorable_all {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) :
    HasModeTagging Acc k ↔ (incompatHypergraphAll Acc).Colorable k := by
  constructor <;> rintro ⟨τ, h⟩ <;> exact ⟨τ, (modeTagged_iff_isProperColoring Acc τ).mp h⟩
  <|> exact ⟨τ, (modeTagged_iff_isProperColoring Acc τ).mpr h⟩

theorem hasRangeModeTagging_iff_colorable {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) :
    HasRangeModeTagging Acc k ↔ (incompatHypergraph Acc).Colorable k := by
  constructor
  · rintro ⟨τ, h⟩
    exact ⟨τ, (modeRangeTagged_iff_isProperColoring Acc τ).mp h⟩
  · rintro ⟨τ, h⟩
    exact ⟨τ, (modeRangeTagged_iff_isProperColoring Acc τ).mpr h⟩

theorem exists_totalModeTagging_le_of_range {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {k : ℕ} (h : HasRangeModeTagging Acc k) :
    ∃ m ≤ k, HasModeTagging Acc m := by
  rcases h with ⟨τ, hr⟩
  let Q := Quotient (Setoid.ker τ)
  let q : M → Q := Quotient.mk (Setoid.ker τ)
  let g : Q → Fin k := Quotient.lift τ (fun _ _ hEq => hEq)
  have hg : Function.Injective g := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_)
    exact Quotient.sound hab
  letI : Fintype Q := Fintype.ofInjective g hg
  have hcard : Fintype.card Q ≤ k := by
    simpa using Fintype.card_le_of_injective g hg
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  rcases modeTaggedSolvable_quotient_ker hr with ⟨d, hd⟩
  refine ⟨Fintype.card Q, hcard, e ∘ q, fun t x => d (e.symm t) x, fun m x => ?_⟩
  simpa using hd m x

theorem minModeTags_eq_chromaticNumberAll {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minModeTags Acc = (incompatHypergraphAll Acc).chromaticNumber := by
  unfold minModeTags Hypergraph.chromaticNumber
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, hasModeTagging_iff_colorable_all]

theorem minRangeModeTags_eq_chromaticNumber {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minRangeModeTags Acc = (incompatHypergraph Acc).chromaticNumber := by
  unfold minRangeModeTags Hypergraph.chromaticNumber
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, hasRangeModeTagging_iff_colorable]

theorem minModeTags_eq_minRangeModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minModeTags Acc = minRangeModeTags Acc := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro n ⟨k, rfl, hk⟩
    rcases exists_totalModeTagging_le_of_range hk with ⟨m, hmk, hm⟩
    exact le_trans (sInf_le ⟨m, rfl, hm⟩) (Nat.cast_le.mpr hmk)
  · refine sInf_le_sInf ?_
    rintro n ⟨k, rfl, τ, hτ⟩
    exact ⟨k, rfl, τ, modeRangeTaggedSolvable_of_total hτ⟩

-- Principal theorem: minimum number of mode-only tags equals the hypergraph chromatic number.
theorem minModeTags_eq_chromaticNumber {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minModeTags Acc = (incompatHypergraph Acc).chromaticNumber :=
  (minModeTags_eq_minRangeModeTags Acc).trans (minRangeModeTags_eq_chromaticNumber Acc)

theorem minModeTags_eq_of_isLeast {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {k : ℕ}
    (hk : HasModeTagging Acc k) (hmin : ∀ m : ℕ, HasModeTagging Acc m → k ≤ m) :
    minModeTags Acc = (k : ENat) := by
  apply le_antisymm
  · exact sInf_le ⟨k, rfl, hk⟩
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (hmin m hm)

theorem minModeTags_eq_top_iff {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minModeTags Acc = ⊤ ↔ ∀ k : ℕ, ¬ HasModeTagging Acc k := by
  rw [minModeTags_eq_chromaticNumberAll, Hypergraph.chromaticNumber_eq_top_iff]
  simp only [hasModeTagging_iff_colorable_all]

theorem exists_isLeast_modeTagging {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (h : ∃ k : ℕ, HasModeTagging Acc k) :
    ∃ k : ℕ, minModeTags Acc = (k : ENat) ∧ IsLeast { m : ℕ | HasModeTagging Acc m } k := by
  have hc : ∃ k : ℕ, (incompatHypergraphAll Acc).Colorable k := by
    rcases h with ⟨k, hk⟩
    exact ⟨k, (hasModeTagging_iff_colorable_all Acc k).mp hk⟩
  rcases Hypergraph.exists_isLeast_colorable hc with ⟨k, hEq, hleast⟩
  refine ⟨k, (minModeTags_eq_chromaticNumberAll Acc).trans hEq, ?_, ?_⟩
  · exact (hasModeTagging_iff_colorable_all Acc k).mpr hleast.1
  · intro m hm
    exact hleast.2 ((hasModeTagging_iff_colorable_all Acc m).mp hm)

theorem minModeTags_le_natCast_iff_range {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) :
    minModeTags Acc ≤ (k : ENat) ↔ HasRangeModeTagging Acc k := by
  rw [minModeTags_eq_chromaticNumber,
    Hypergraph.chromaticNumber_le_natCast_iff_of_noEmptyEdge (incompatHypergraph_noEmptyEdge Acc),
    hasRangeModeTagging_iff_colorable]

-- Bit-budget alignment information (`b` bits = `2^b` tags; `0` bits = mode-blind alignment).
def HasRangeModeBitTagging {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (b : ℕ) : Prop :=
  ∃ τ : M → (Fin b → Bool), ModeRangeTaggedSolvable Acc τ

theorem hasRangeModeBitTagging_iff {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (b : ℕ) :
    HasRangeModeBitTagging Acc b ↔ (incompatHypergraph Acc).chromaticNumber ≤ ((2 ^ b : ℕ) : ENat) := by
  rw [Hypergraph.chromaticNumber_le_natCast_iff_of_noEmptyEdge (incompatHypergraph_noEmptyEdge Acc),
    ← hasRangeModeTagging_iff_colorable]
  let e : (Fin b → Bool) ≃ Fin (2 ^ b) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨e ∘ τ, modeRangeTaggedSolvable_preserve_comp_injective e.injective hτ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨e.symm ∘ τ, modeRangeTaggedSolvable_preserve_comp_injective e.symm.injective hτ⟩

theorem zero_bit_modeTagging_iff_untagged {M : Type u} {X : Type v} {Y : Type w} [Nonempty M]
    (Acc : M → X → Y → Prop) :
    HasRangeModeBitTagging Acc 0 ↔ ∃ g : X → Y, ∀ m : M, ∀ x : X, Acc m x (g x) := by
  constructor
  · rintro ⟨τ, d, hd⟩
    rcases ‹Nonempty M› with ⟨m₀⟩
    refine ⟨fun x => d ⟨τ m₀, m₀, rfl⟩ x, fun m x => ?_⟩
    have hEq : (⟨τ m, m, rfl⟩ : Set.range τ) = ⟨τ m₀, m₀, rfl⟩ :=
      Subtype.ext (Subsingleton.elim (τ m) (τ m₀))
    rw [← hEq]
    exact hd m x
  · rintro ⟨g, hg⟩
    exact ⟨fun _ => fun i => Fin.elim0 i, fun _ x => g x, fun m x => hg m x⟩

-- Cardinal-valued minimum mode-only tags (distinguishing infinite cardinalities from infeasibility).
def HasModeTaggingCard {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (κ : Cardinal.{u}) : Prop :=
  ∃ (T : Type u), Cardinal.mk T = κ ∧ ∃ τ : M → T, ModeTaggedSolvable Acc τ

def HasRangeModeTaggingCard {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (κ : Cardinal.{u}) : Prop :=
  ∃ (T : Type u), Cardinal.mk T = κ ∧ ∃ τ : M → T, ModeRangeTaggedSolvable Acc τ

noncomputable def minModeTagsCard {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Cardinal.{u} :=
  sInf { κ : Cardinal.{u} | HasModeTaggingCard Acc κ }

theorem isLeast_minModeTagsCard {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfeas : ModeFeasible Acc) :
    IsLeast { κ : Cardinal.{u} | HasModeTaggingCard Acc κ } (minModeTagsCard Acc) := by
  rcases hfeas with ⟨T, τ, hτ⟩
  have hne : ({ κ : Cardinal.{u} | HasModeTaggingCard Acc κ }).Nonempty :=
    ⟨Cardinal.mk T, T, rfl, τ, hτ⟩
  exact ⟨csInf_mem hne, fun κ hκ => csInf_le ⟨0, fun _ _ => zero_le _⟩ hκ⟩

theorem minModeTagsCard_le_of_range {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeRangeTaggedSolvable Acc τ) :
    Cardinal.lift.{t, u} (minModeTagsCard Acc) ≤ Cardinal.lift.{u, t} (Cardinal.mk T) := by
  let Q : Type u := Quotient (Setoid.ker τ)
  let q : M → Q := Quotient.mk (Setoid.ker τ)
  let g : Q → T := Quotient.lift τ (fun _ _ hEq => hEq)
  have hg : Function.Injective g := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_)
    exact Quotient.sound hab
  have hq : ModeTaggedSolvable Acc q := modeTaggedSolvable_quotient_ker h
  have hleQ : minModeTagsCard Acc ≤ Cardinal.mk Q :=
    csInf_le ⟨0, fun _ _ => zero_le _⟩ ⟨Q, rfl, q, hq⟩
  let g' : ULift.{t} Q → ULift.{u} T := fun x => ULift.up (g x.down)
  have hg' : Function.Injective g' := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    exact congrArg ULift.up (hg (congrArg ULift.down hxy))
  have hcard : Cardinal.lift.{t, u} (Cardinal.mk Q) ≤ Cardinal.lift.{u, t} (Cardinal.mk T) := by
    simpa only [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hg'
  exact le_trans (Cardinal.lift_le.mpr hleQ) hcard

theorem minModeTagsCard_eq_cardChromaticNumber {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minModeTagsCard Acc = (incompatHypergraph Acc).cardChromaticNumber := by
  by_cases hfeas : ModeFeasible Acc
  · have hcol : (incompatHypergraph Acc).IsColorable :=
      (modeFeasible_iff_isColorable Acc).mp hfeas
    have hL := isLeast_minModeTagsCard hfeas
    have hR := Hypergraph.isLeast_cardChromaticNumber hcol
    apply le_antisymm
    · rcases hR.1 with ⟨T, hT, c, hc⟩
      have hr : ModeRangeTaggedSolvable Acc c :=
        (modeRangeTagged_iff_isProperColoring Acc c).mpr hc
      have hle := minModeTagsCard_le_of_range hr
      rw [hT] at hle
      exact Cardinal.lift_le.mp hle
    · rcases hL.1 with ⟨T, hT, τ, hτ⟩
      have hc : (incompatHypergraph Acc).IsProperColoring τ :=
        (modeRangeTagged_iff_isProperColoring Acc τ).mp (modeRangeTaggedSolvable_of_total hτ)
      exact hR.2 ⟨T, hT, τ, hc⟩
  · have hLempty : { κ : Cardinal.{u} | HasModeTaggingCard Acc κ } = ∅ := by
      ext κ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, -, τ, hτ⟩
      exact hfeas ⟨T, τ, hτ⟩
    have hRempty : { κ : Cardinal.{u} | (incompatHypergraph Acc).ColorableCard κ } = ∅ := by
      ext κ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨T, -, c, hc⟩
      exact hfeas ((modeFeasible_iff_isColorable Acc).mpr ⟨T, c, hc⟩)
    rw [minModeTagsCard, Hypergraph.cardChromaticNumber, hLempty, hRempty]

/-!
## 4. Pairwise Graph, Equivalence Closure, Finitary vs Full Hypergraphs
-/

def PairwiseCompatible {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (m₁ m₂ : M) : Prop :=
  Compatible Acc ({m₁, m₂} : Set M)

def pairwiseIncompatGraph {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : SimpleGraph M where
  Adj m₁ m₂ := m₁ ≠ m₂ ∧ Incompatible Acc ({m₁, m₂} : Set M)
  symm := by
    intro m₁ m₂ ⟨hne, hinc⟩
    refine ⟨hne.symm, ?_⟩
    rwa [Set.pair_comm]
  loopless := fun _ h => h.1 rfl

theorem pairwiseIncompatGraph_colorable_of_rangeModeTagging
    {M : Type u} {X : Type v} {Y : Type w} {Acc : M → X → Y → Prop} {k : ℕ}
    (h : HasRangeModeTagging Acc k) :
    (pairwiseIncompatGraph Acc).Colorable k := by
  rcases h with ⟨τ, hτ⟩
  have hc := (modeRangeTagged_iff_isProperColoring Acc τ).mp hτ
  refine ⟨SimpleGraph.Coloring.mk τ (fun {m₁ m₂} hadj hEq => ?_)⟩
  refine hc {m₁, m₂} ⟨Set.insert_nonempty m₁ {m₂}, hadj.2⟩ ⟨τ m₁, fun m hm => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl
  · rfl
  · exact hEq.symm

theorem pairwiseIncompatGraph_chromaticNumber_le_minModeTags
    {M : Type u} {X : Type v} {Y : Type w} (Acc : M → X → Y → Prop) :
    (pairwiseIncompatGraph Acc).chromaticNumber ≤ minModeTags Acc := by
  rw [minModeTags_eq_minRangeModeTags]
  refine le_sInf ?_
  rintro n ⟨k, rfl, hk⟩
  exact (pairwiseIncompatGraph_colorable_of_rangeModeTagging hk).chromaticNumber_le

-- In the functional setting, the pairwise incompatibility graph is exact.
theorem functional_pairwiseGraph_chromaticNumber_eq_minModeTags
    {M : Type u} {X : Type v} {Y : Type w} (f : M → X → Y) :
    (pairwiseIncompatGraph (functionalAcc f)).chromaticNumber = minModeTags (functionalAcc f) := by
  apply le_antisymm
  · exact pairwiseIncompatGraph_chromaticNumber_le_minModeTags (functionalAcc f)
  · by_cases htop : (pairwiseIncompatGraph (functionalAcc f)).chromaticNumber = ⊤
    · rw [htop]
      exact le_top
    · rcases ENat.ne_top_iff_exists.mp htop with ⟨k, hk⟩
      have hcol : (pairwiseIncompatGraph (functionalAcc f)).Colorable k :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mp (hk ▸ le_rfl)
      rcases hcol with ⟨c⟩
      have hr : ModeRangeTaggedSolvable (functionalAcc f) c := by
        rw [functional_modeRangeTagged_iff]
        intro m₁ m₂ hEq x
        by_cases hm : m₁ = m₂
        · rw [hm]
        · have hnotadj : ¬ (pairwiseIncompatGraph (functionalAcc f)).Adj m₁ m₂ :=
            fun hadj => c.map_rel hadj hEq
          have hcomp : Compatible (functionalAcc f) ({m₁, m₂} : Set M) := by
            by_contra hinc
            exact hnotadj ⟨hm, hinc⟩
          rcases hcomp x with ⟨y, hy⟩
          have h1 : y = f m₁ x := hy m₁ (by simp)
          have h2 : y = f m₂ x := hy m₂ (by simp)
          exact h1.symm.trans h2
      rw [minModeTags_eq_minRangeModeTags, ← hk]
      exact sInf_le ⟨k, rfl, c, hr⟩

-- Countermodel 1: pairwise graph strictly underestimates `minModeTags` (1 < 2).
private lemma exists_ne_two_fin3 (u v : Fin 3) : ∃ y : Fin 3, y ≠ u ∧ y ≠ v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  by_cases h0 : u ≠ 0 ∧ v ≠ 0
  · exact ⟨0, fun h => h0.1 (congrArg Fin.val h).symm, fun h => h0.2 (congrArg Fin.val h).symm⟩
  · by_cases h1 : u ≠ 1 ∧ v ≠ 1
    · exact ⟨1, fun h => h1.1 (congrArg Fin.val h).symm, fun h => h1.2 (congrArg Fin.val h).symm⟩
    · refine ⟨2, fun h => ?_, fun h => ?_⟩
      · have h2 : u = 2 := (congrArg Fin.val h).symm
        omega
      · have h2 : v = 2 := (congrArg Fin.val h).symm
        omega

def forbiddenSelfAcc : Fin 3 → Unit → Fin 3 → Prop :=
  fun m _ y => y ≠ m

theorem pairwiseGraph_strictly_less_counterexample :
    (pairwiseIncompatGraph forbiddenSelfAcc).chromaticNumber = 1 ∧
      minModeTags forbiddenSelfAcc = 2 := by
  constructor
  · have hbot : pairwiseIncompatGraph forbiddenSelfAcc = ⊥ := by
      ext u v
      simp only [pairwiseIncompatGraph, SimpleGraph.bot_adj, iff_false]
      rintro ⟨-, hinc⟩
      apply hinc
      intro _
      rcases exists_ne_two_fin3 u v with ⟨y, hyu, hyv⟩
      refine ⟨y, fun m hm => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · exact hyu
      · exact hyv
    exact SimpleGraph.chromaticNumber_eq_one_iff.mpr ⟨hbot, ⟨0⟩⟩
  · refine minModeTags_eq_of_isLeast ?_ ?_
    · refine ⟨fun m => if m = 0 then (0 : Fin 2) else 1,
        fun col _ => if col = 0 then (1 : Fin 3) else 0, fun m _ => ?_⟩
      by_cases hm : m = 0
      · subst hm
        simp [forbiddenSelfAcc]
      · simp [forbiddenSelfAcc, hm, Ne.symm hm]
    · intro k hk
      rcases hk with ⟨τ, d, hd⟩
      by_contra hlt
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · exact Fin.elim0 (τ 0)
      · let y₀ : Fin 3 := d 0 ()
        have hτ : τ y₀ = 0 := Subsingleton.elim _ _
        have hne : d (τ y₀) () ≠ y₀ := hd y₀ ()
        rw [hτ] at hne
        exact hne rfl

-- Countermodel 2: equivalence closure of pairwise compatibility is unsound in the relational case.
def nonTransAcc (m : Fin 3) (_ : Unit) (y : Fin 2) : Prop :=
  match m.val with
  | 0 => y = 0
  | 1 => True
  | _ => y = 1

theorem equivClosure_unsound_counterexample :
    Relation.EqvGen (PairwiseCompatible nonTransAcc) 0 2 ∧
      ¬ PairwiseCompatible nonTransAcc 0 2 ∧
      ¬ ModeRangeTaggedSolvable nonTransAcc (Quot.mk (PairwiseCompatible nonTransAcc)) ∧
      minModeTags nonTransAcc = 2 := by
  have h01 : PairwiseCompatible nonTransAcc 0 1 := by
    intro _
    refine ⟨0, fun m hm => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> simp [nonTransAcc]
  have h12 : PairwiseCompatible nonTransAcc 1 2 := by
    intro _
    refine ⟨1, fun m hm => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl <;> simp [nonTransAcc]
  have heqv : Relation.EqvGen (PairwiseCompatible nonTransAcc) 0 2 :=
    Relation.EqvGen.trans 0 1 2 (Relation.EqvGen.rel 0 1 h01) (Relation.EqvGen.rel 1 2 h12)
  have hnot02 : ¬ PairwiseCompatible nonTransAcc 0 2 := by
    intro h
    rcases h () with ⟨y, hy⟩
    have hy0 : y = 0 := hy 0 (by simp)
    have hy1 : y = 1 := hy 2 (by simp)
    have h01' : (0 : Fin 2) = 1 := hy0.symm.trans hy1
    exact absurd (congrArg Fin.val h01') (by decide)
  have hnotquot : ¬ ModeRangeTaggedSolvable nonTransAcc
      (Quot.mk (PairwiseCompatible nonTransAcc)) := by
    intro h
    have hcomp := modeRangeTaggedSolvable_sound h
    have hqeq : Quot.mk (PairwiseCompatible nonTransAcc) 0 =
        Quot.mk (PairwiseCompatible nonTransAcc) 2 := Quot.eq.mpr heqv
    have hsub : ({0, 2} : Set (Fin 3)) ⊆
        (Quot.mk (PairwiseCompatible nonTransAcc)) ⁻¹'
          {Quot.mk (PairwiseCompatible nonTransAcc) 0} := by
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with rfl | rfl
      · rfl
      · exact hqeq.symm
    exact hnot02 ((hcomp _ ⟨0, rfl⟩).anti hsub)
  refine ⟨heqv, hnot02, hnotquot, ?_⟩
  refine minModeTags_eq_of_isLeast ?_ ?_
  · refine ⟨fun m => if m.val = 2 then (1 : Fin 2) else 0,
      fun col _ => col, fun m _ => ?_⟩
    rcases m with ⟨m, hm⟩
    match m with
    | 0 => simp [nonTransAcc]
    | 1 => simp [nonTransAcc]
    | 2 => simp [nonTransAcc]
    | n + 3 => omega
  · intro k hk
    rcases hk with ⟨τ, d, hd⟩
    by_contra hlt
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · exact Fin.elim0 (τ 0)
    · have h0 : d (τ 0) () = 0 := hd 0 ()
      have h2 : d (τ 2) () = 1 := hd 2 ()
      have hτ : τ 0 = τ 2 := Subsingleton.elim _ _
      rw [hτ] at h0
      have h01' : (0 : Fin 2) = 1 := h0.symm.trans h2
      exact absurd (congrArg Fin.val h01') (by decide)

-- Finitary and minimal-nonempty incompatibility hypergraphs.
def finitaryIncompatHypergraph {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Hypergraph M where
  edges := { S : Set M | S.Nonempty ∧ S.Finite ∧ Incompatible Acc S }

def minimalIncompatHypergraph {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Hypergraph M where
  edges := { S : Set M | S.Nonempty ∧ Incompatible Acc S ∧
    ∀ T : Set M, T.Nonempty → T ⊂ S → ¬ Incompatible Acc T }

theorem finitary_chromaticNumber_le_minModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    (finitaryIncompatHypergraph Acc).chromaticNumber ≤ minModeTags Acc := by
  rw [minModeTags_eq_chromaticNumber]
  exact Hypergraph.chromaticNumber_mono (fun _ h => ⟨h.1, h.2.2⟩)

theorem minimal_chromaticNumber_le_minModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    (minimalIncompatHypergraph Acc).chromaticNumber ≤ minModeTags Acc := by
  rw [minModeTags_eq_chromaticNumber]
  exact Hypergraph.chromaticNumber_mono (fun _ h => ⟨h.1, h.2.1⟩)

theorem finitary_eq_full_of_finite_modes {M : Type u} {X : Type v} {Y : Type w}
    [Finite M] (Acc : M → X → Y → Prop) :
    finitaryIncompatHypergraph Acc = incompatHypergraph Acc := by
  ext S
  simp only [finitaryIncompatHypergraph, incompatHypergraph, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Set.toFinite S, h.2⟩⟩

-- Compactness-by-finiteness: finite acceptable-answer sets force finitary incompatibility.
theorem incompatible_iff_exists_finite_of_finite_acceptable
    {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfin : ∀ m x, ({ y : Y | Acc m x y }).Finite)
    (S : Set M) :
    Incompatible Acc S ↔ ∃ F : Set M, F ⊆ S ∧ F.Finite ∧ Incompatible Acc F := by
  constructor
  · intro hinc
    by_cases hS : S.Nonempty
    · rcases hS with ⟨m₀, hm₀⟩
      have hinc' : ∃ x : X, ¬ CompatibleAt Acc x S := not_forall.mp hinc
      rcases hinc' with ⟨x, hx⟩
      have hx' : ∀ y : Y, ∃ m ∈ S, ¬ Acc m x y := by
        intro y
        have hnot : ¬ ∀ m ∈ S, Acc m x y := fun hy => hx ⟨y, hy⟩
        rw [not_forall] at hnot
        rcases hnot with ⟨m, hm⟩
        exact ⟨m, Classical.not_imp.mp hm⟩
      let A₀ : Set Y := { y : Y | Acc m₀ x y }
      let pick : Y → M := fun y => Classical.choose (hx' y)
      let F : Set M := insert m₀ (pick '' A₀)
      have hFsub : F ⊆ S := by
        intro m hm
        rcases hm with rfl | ⟨y, _, rfl⟩
        · exact hm₀
        · exact (Classical.choose_spec (hx' y)).1
      have hFfin : F.Finite := ((hfin m₀ x).image pick).insert m₀
      have hFinc : Incompatible Acc F := by
        intro hcomp
        rcases hcomp x with ⟨y, hy⟩
        have hy0 : Acc m₀ x y := hy m₀ (Set.mem_insert m₀ _)
        have hpick_mem : pick y ∈ F :=
          Set.mem_insert_of_mem m₀ ⟨y, hy0, rfl⟩
        have hacc : Acc (pick y) x y := hy (pick y) hpick_mem
        exact (Classical.choose_spec (hx' y)).2 hacc
      exact ⟨F, hFsub, hFfin, hFinc⟩
    · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      exact ⟨∅, subset_rfl, Set.finite_empty, hinc⟩
  · rintro ⟨F, hsub, -, hFinc⟩
    exact hFinc.mono hsub

theorem exists_minimal_nonempty_incompatible_of_finite
    {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {F : Set M}
    (hne : F.Nonempty) (hfin : F.Finite) (hinc : Incompatible Acc F) :
    ∃ K : Set M, K ⊆ F ∧ K ∈ (minimalIncompatHypergraph Acc).edges := by
  have hmain : ∀ n : ℕ, ∀ G : Finset M, G.card = n →
      (↑G : Set M).Nonempty → Incompatible Acc (↑G : Set M) →
      ∃ K : Set M, K ⊆ (↑G : Set M) ∧ K ∈ (minimalIncompatHypergraph Acc).edges := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G hcard hGne hGinc
      by_cases hred : ∃ T : Set M, T.Nonempty ∧ T ⊂ (↑G : Set M) ∧ Incompatible Acc T
      · rcases hred with ⟨T, hTne, hTssub, hTinc⟩
        have hTfin : T.Finite := G.finite_toSet.subset hTssub.1
        let G' : Finset M := hTfin.toFinset
        have hG'coe : (↑G' : Set M) = T := hTfin.coe_toFinset
        have hG'ssub : G' ⊂ G := Finset.coe_ssubset.mp (hG'coe.symm ▸ hTssub)
        have hG'lt : G'.card < n := hcard ▸ Finset.card_lt_card hG'ssub
        rcases ih G'.card hG'lt G' rfl (hG'coe.symm ▸ hTne) (hG'coe.symm ▸ hTinc) with
          ⟨K, hKG', hKmin⟩
        exact ⟨K, hKG'.trans (hG'coe.symm ▸ hTssub.1), hKmin⟩
      · refine ⟨↑G, subset_rfl, hGne, hGinc, fun T hTne hTssub hTinc => ?_⟩
        exact hred ⟨T, hTne, hTssub, hTinc⟩
  rcases hmain hfin.toFinset.card hfin.toFinset rfl
      (by rwa [hfin.coe_toFinset]) (by rwa [hfin.coe_toFinset]) with ⟨K, hKF, hKmin⟩
  rw [hfin.coe_toFinset] at hKF
  exact ⟨K, hKF, hKmin⟩

theorem finitary_properColoring_iff_of_finite_acceptable
    {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} (hfin : ∀ m x, ({ y : Y | Acc m x y }).Finite) (c : M → T) :
    (finitaryIncompatHypergraph Acc).IsProperColoring c ↔
      (incompatHypergraph Acc).IsProperColoring c := by
  constructor
  · intro hc S hS hmono
    rcases hS with ⟨⟨m₀, hm₀⟩, hinc⟩
    rcases (incompatible_iff_exists_finite_of_finite_acceptable hfin S).mp hinc with
      ⟨F, hFsub, hFfin, hFinc⟩
    let F' : Set M := insert m₀ F
    have hF'sub : F' ⊆ S := Set.insert_subset hm₀ hFsub
    have hF'mem : F' ∈ (finitaryIncompatHypergraph Acc).edges :=
      ⟨Set.insert_nonempty m₀ F, hFfin.insert m₀, hFinc.mono (Set.subset_insert m₀ F)⟩
    rcases hmono with ⟨col, hcol⟩
    exact hc F' hF'mem ⟨col, fun m hm => hcol m (hF'sub hm)⟩
  · exact Hypergraph.isProperColoring_of_edges_subset (fun _ h => ⟨h.1, h.2.2⟩)

theorem finitary_chromaticNumber_eq_minModeTags_of_finite_acceptable
    {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfin : ∀ m x, ({ y : Y | Acc m x y }).Finite) :
    (finitaryIncompatHypergraph Acc).chromaticNumber = minModeTags Acc := by
  rw [minModeTags_eq_chromaticNumber]
  unfold Hypergraph.chromaticNumber
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, Hypergraph.Colorable,
    finitary_properColoring_iff_of_finite_acceptable hfin]

theorem minimal_properColoring_iff_of_finite_acceptable
    {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} (hfin : ∀ m x, ({ y : Y | Acc m x y }).Finite) (c : M → T) :
    (minimalIncompatHypergraph Acc).IsProperColoring c ↔
      (incompatHypergraph Acc).IsProperColoring c := by
  constructor
  · intro hc S hS hmono
    rcases hS with ⟨⟨m₀, hm₀⟩, hinc⟩
    rcases (incompatible_iff_exists_finite_of_finite_acceptable hfin S).mp hinc with
      ⟨F, hFsub, hFfin, hFinc⟩
    let F' : Set M := insert m₀ F
    have hF'sub : F' ⊆ S := Set.insert_subset hm₀ hFsub
    rcases exists_minimal_nonempty_incompatible_of_finite
        (Set.insert_nonempty m₀ F) (hFfin.insert m₀) (hFinc.mono (Set.subset_insert m₀ F)) with
      ⟨K, hKF', hKmin⟩
    rcases hmono with ⟨col, hcol⟩
    exact hc K hKmin ⟨col, fun m hm => hcol m (hF'sub (hKF' hm))⟩
  · exact Hypergraph.isProperColoring_of_edges_subset (fun _ h => ⟨h.1, h.2.1⟩)

theorem minimal_chromaticNumber_eq_minModeTags_of_finite_acceptable
    {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfin : ∀ m x, ({ y : Y | Acc m x y }).Finite) :
    (minimalIncompatHypergraph Acc).chromaticNumber = minModeTags Acc := by
  rw [minModeTags_eq_chromaticNumber]
  unfold Hypergraph.chromaticNumber
  congr 1
  ext n
  simp only [Set.mem_setOf_eq, Hypergraph.Colorable,
    minimal_properColoring_iff_of_finite_acceptable hfin]

-- Infinite countermodel separating finitary/minimal hypergraphs from full set-hypergraph
-- and separating feasibility from finite taggability.
def unboundedThresholdAcc : ℕ → Unit → ℕ → Prop :=
  fun m _ y => m ≤ y

private lemma exists_upper_bound_fin : ∀ (k : ℕ) (f : Fin k → ℕ), ∃ B : ℕ, ∀ i : Fin k, f i ≤ B
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    rcases exists_upper_bound_fin k (fun i => f i.castSucc) with ⟨B, hB⟩
    refine ⟨max B (f (Fin.last k)), fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · exact le_max_right B _
    · intro j
      exact le_trans (hB j) (le_max_left B _)

private lemma exists_upper_bound_finset (s : Finset ℕ) : ∃ B : ℕ, ∀ m ∈ s, m ≤ B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hm => by simp at hm⟩
  | @insert a s _ ih =>
    rcases ih with ⟨B, hB⟩
    refine ⟨max a B, fun m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact le_max_left a B
    · exact le_trans (hB m hms) (le_max_right a B)

theorem unboundedThreshold_finitary_lt_minModeTags :
    ModeFeasible unboundedThresholdAcc ∧
      (finitaryIncompatHypergraph unboundedThresholdAcc).chromaticNumber = 1 ∧
      (minimalIncompatHypergraph unboundedThresholdAcc).chromaticNumber = 1 ∧
      minModeTags unboundedThresholdAcc = ⊤ ∧
      minModeTagsCard unboundedThresholdAcc = Cardinal.aleph0 := by
  have hfeas : ModeFeasible unboundedThresholdAcc :=
    ⟨ℕ, id, fun m _ => m, fun _ _ => le_rfl⟩
  have hfin_comp : ∀ F : Set ℕ, F.Finite → Compatible unboundedThresholdAcc F := by
    intro F hF _
    rcases exists_upper_bound_finset hF.toFinset with ⟨B, hB⟩
    exact ⟨B, fun m hm => hB m ((hF.mem_toFinset).mpr hm)⟩
  have hfinitary_empty : (finitaryIncompatHypergraph unboundedThresholdAcc).edges = ∅ := by
    ext S
    simp only [finitaryIncompatHypergraph, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hSfin, hSinc⟩
    exact hSinc (hfin_comp S hSfin)
  have hmin_empty : (minimalIncompatHypergraph unboundedThresholdAcc).edges = ∅ := by
    ext S
    simp only [minimalIncompatHypergraph, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨m₀, hm₀⟩, hSinc, hmin⟩
    have hSinf : S.Infinite := fun hSfin => hSinc (hfin_comp S hSfin)
    let T : Set ℕ := S \ {m₀}
    have hTinf : T.Infinite := hSinf.diff (Set.finite_singleton m₀)
    have hTne : T.Nonempty := hTinf.nonempty
    have hTssub : T ⊂ S := by
      refine ⟨Set.diff_subset, fun hsub => ?_⟩
      exact (hsub hm₀).2 rfl
    have hTinc : Incompatible unboundedThresholdAcc T := by
      intro hcomp
      rcases hcomp () with ⟨B, hB⟩
      have hSubBound : S ⊆ Set.Iic (max m₀ B) := by
        intro m hm
        by_cases hEq : m = m₀
        · subst hEq
          exact le_max_left m₀ B
        · exact le_trans (hB m ⟨hm, hEq⟩) (le_max_right m₀ B)
      exact hSinf ((Set.finite_Iic (max m₀ B)).subset hSubBound)
    exact hmin T hTne hTssub hTinc
  have hchi_empty : ∀ H : Hypergraph ℕ, H.edges = ∅ → H.chromaticNumber = 1 := by
    intro H hE
    refine Hypergraph.chromaticNumber_eq_of_isLeast
      ⟨fun _ => (0 : Fin 1), fun e he => by rw [hE] at he; cases he⟩ ?_
    intro m hm
    rcases hm with ⟨c, _⟩
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact Fin.elim0 (c 0)
  have hno_fin : ∀ k : ℕ, ¬ HasModeTagging unboundedThresholdAcc k := by
    rintro k ⟨τ, d, hd⟩
    rcases exists_upper_bound_fin k (fun i => d i ()) with ⟨B, hB⟩
    have h1 : B + 1 ≤ d (τ (B + 1)) () := hd (B + 1) ()
    have h2 : d (τ (B + 1)) () ≤ B := hB (τ (B + 1))
    omega
  have htop : minModeTags unboundedThresholdAcc = ⊤ :=
    (minModeTags_eq_top_iff unboundedThresholdAcc).mpr hno_fin
  have hcard : minModeTagsCard unboundedThresholdAcc = Cardinal.aleph0 := by
    have hleast := isLeast_minModeTagsCard hfeas
    apply le_antisymm
    · have hle : minModeTagsCard unboundedThresholdAcc ≤ Cardinal.mk ℕ :=
        hleast.2 ⟨ℕ, rfl, id, fun m _ => m, fun _ _ => le_rfl⟩
      rwa [Cardinal.mk_nat] at hle
    · by_contra hlt
      have hlt' : minModeTagsCard unboundedThresholdAcc < Cardinal.aleph0 :=
        lt_of_not_ge hlt
      rcases Cardinal.lt_aleph0.mp hlt' with ⟨k, hk⟩
      rcases hleast.1 with ⟨T, hT, τ, d, hd⟩
      have hmk : Cardinal.mk T = Cardinal.mk (Fin k) := by
        rw [hT, hk, Cardinal.mk_fin]
      rcases Cardinal.eq.mp hmk with ⟨e⟩
      refine hno_fin k ⟨e ∘ τ, fun i x => d (e.symm i) x, fun m x => ?_⟩
      simpa using hd m x
  exact ⟨hfeas, hchi_empty _ hfinitary_empty, hchi_empty _ hmin_empty, htop, hcard⟩

/-!
## 5. Case-Dependent Tagging and Separation from Mode-Only Tagging
-/

def IsCaseDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) (d : T → X → Y) : Prop :=
  ∀ m : M, ∀ x : X, Acc m x (d (σ m x) x)

def CaseTaggedSolvable {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) : Prop :=
  ∃ d : T → X → Y, IsCaseDecoder Acc σ d

def IsRangeCaseDecoder {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T)
    (d : (x : X) → Set.range (fun m => σ m x) → Y) : Prop :=
  ∀ m : M, ∀ x : X, Acc m x (d x ⟨σ m x, m, rfl⟩)

def CaseRangeTaggedSolvable {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) : Prop :=
  ∃ d : (x : X) → Set.range (fun m => σ m x) → Y, IsRangeCaseDecoder Acc σ d

-- Soundness and completeness for case-dependent tagging.
theorem caseTaggedSolvable_sound {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {σ : M → X → T} (h : CaseTaggedSolvable Acc σ) :
    ∀ x : X, ∀ col : T, CompatibleAt Acc x { m : M | σ m x = col } := by
  rcases h with ⟨d, hd⟩
  intro x col
  refine ⟨d col x, fun m hm => ?_⟩
  have hEq : σ m x = col := hm
  rw [← hEq]
  exact hd m x

theorem caseTaggedSolvable_complete {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {σ : M → X → T}
    (h : ∀ x : X, ∀ col : T, CompatibleAt Acc x { m : M | σ m x = col }) :
    CaseTaggedSolvable Acc σ := by
  refine ⟨fun col x => Classical.choose (h x col), fun m x => ?_⟩
  exact Classical.choose_spec (h x (σ m x)) m rfl

theorem caseTagged_iff {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) :
    CaseTaggedSolvable Acc σ ↔ ∀ x : X, ∀ col : T, CompatibleAt Acc x { m : M | σ m x = col } :=
  ⟨caseTaggedSolvable_sound, caseTaggedSolvable_complete⟩

theorem caseTagged_iff_sliceColoring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) :
    CaseTaggedSolvable Acc σ ↔
      ∀ x : X, (sliceIncompatHypergraphAll Acc x).IsProperColoring (fun m => σ m x) := by
  rw [caseTagged_iff]
  constructor
  · intro h x e he ⟨col, hcol⟩
    exact he ((h x col).anti (fun m hm => hcol m hm))
  · intro h x col
    by_contra hinc
    exact h x { m : M | σ m x = col } hinc ⟨col, fun _ hm => hm⟩

theorem caseRangeTagged_iff_sliceColoring {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    (Acc : M → X → Y → Prop) (σ : M → X → T) :
    CaseRangeTaggedSolvable Acc σ ↔
      ∀ x : X, (sliceIncompatHypergraph Acc x).IsProperColoring (fun m => σ m x) := by
  constructor
  · rintro ⟨d, hd⟩ x e ⟨⟨m₀, hm₀⟩, hinc⟩ ⟨col, hcol⟩
    have hmem : col ∈ Set.range (fun m => σ m x) := ⟨m₀, hcol m₀ hm₀⟩
    refine hinc ⟨d x ⟨col, hmem⟩, fun m hm => ?_⟩
    have hsubEq : (⟨σ m x, m, rfl⟩ : Set.range (fun m => σ m x)) = ⟨col, hmem⟩ :=
      Subtype.ext (hcol m hm)
    rw [← hsubEq]
    exact hd m x
  · intro hc
    have hcomp : ∀ x : X, ∀ col : Set.range (fun m => σ m x),
        CompatibleAt Acc x { m : M | σ m x = col.1 } := by
      intro x ⟨col, m₀, hm₀⟩
      by_contra hinc
      exact hc x { m : M | σ m x = col } ⟨⟨m₀, hm₀⟩, hinc⟩ ⟨col, fun _ hm => hm⟩
    refine ⟨fun x col => Classical.choose (hcomp x col), fun m x => ?_⟩
    exact Classical.choose_spec (hcomp x ⟨σ m x, m, rfl⟩) m rfl

-- Answer-cover / hitting-set characterization of case-dependent tagging.
theorem exists_caseTaggedSolvable_iff_answerCover
    {M : Type u} {X : Type v} {Y : Type w} {T : Type t} (Acc : M → X → Y → Prop) :
    (∃ σ : M → X → T, CaseTaggedSolvable Acc σ) ↔
      ∀ x : X, ∃ f : T → Y, ∀ m : M, ∃ col : T, Acc m x (f col) := by
  constructor
  · rintro ⟨σ, d, hd⟩ x
    exact ⟨fun col => d col x, fun m => ⟨σ m x, hd m x⟩⟩
  · intro h
    let d : T → X → Y := fun col x => Classical.choose (h x) col
    let σ : M → X → T := fun m x => Classical.choose (Classical.choose_spec (h x) m)
    refine ⟨σ, d, fun m x => ?_⟩
    exact Classical.choose_spec (Classical.choose_spec (h x) m)

def CaseFeasible {M : Type u} {X : Type v} {Y : Type w} (Acc : M → X → Y → Prop) : Prop :=
  ∃ (T : Type u) (σ : M → X → T), CaseTaggedSolvable Acc σ

theorem caseFeasible_iff_modeFeasible {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    CaseFeasible Acc ↔ ModeFeasible Acc := by
  rw [modeFeasible_iff_serial]
  constructor
  · rintro ⟨T, σ, d, hd⟩ m x
    exact ⟨d (σ m x) x, hd m x⟩
  · intro hser
    rcases (modeFeasible_iff_serial Acc).mpr hser with ⟨T, τ, d, hd⟩
    exact ⟨T, fun m _ => τ m, d, fun m x => hd m x⟩

def HasCaseTagging {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) : Prop :=
  ∃ σ : M → X → Fin k, CaseTaggedSolvable Acc σ

def HasRangeCaseTagging {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (k : ℕ) : Prop :=
  ∃ σ : M → X → Fin k, CaseRangeTaggedSolvable Acc σ

noncomputable def minCaseTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : ENat :=
  sInf { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ HasCaseTagging Acc k }

noncomputable def minRangeCaseTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : ENat :=
  sInf { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ HasRangeCaseTagging Acc k }

theorem minCaseTags_eq_of_isLeast {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} {k : ℕ}
    (hk : HasCaseTagging Acc k) (hmin : ∀ m : ℕ, HasCaseTagging Acc m → k ≤ m) :
    minCaseTags Acc = (k : ENat) := by
  apply le_antisymm
  · exact sInf_le ⟨k, rfl, hk⟩
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (hmin m hm)

theorem exists_isLeast_caseTagging {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (h : ∃ k : ℕ, HasCaseTagging Acc k) :
    ∃ k : ℕ, minCaseTags Acc = (k : ENat) ∧ IsLeast { m : ℕ | HasCaseTagging Acc m } k := by
  classical
  let k₀ := Nat.find h
  have hk₀ : HasCaseTagging Acc k₀ := Nat.find_spec h
  have hmin : ∀ m : ℕ, HasCaseTagging Acc m → k₀ ≤ m := fun m hm => Nat.find_min' h hm
  exact ⟨k₀, minCaseTags_eq_of_isLeast hk₀ hmin, hk₀, hmin⟩

theorem minCaseTags_eq_top_iff {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minCaseTags Acc = ⊤ ↔ ∀ k : ℕ, ¬ HasCaseTagging Acc k := by
  constructor
  · intro htop k hk
    have hle : (⊤ : ENat) ≤ (k : ENat) := htop ▸ sInf_le ⟨k, rfl, hk⟩
    have hk' : (k : ENat) ≠ ⊤ := by simp
    exact hk' (top_le_iff.mp hle)
  · intro hnone
    have hempty : { n : ENat | ∃ k : ℕ, n = (k : ENat) ∧ HasCaseTagging Acc k } = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, -, hk⟩
      exact hnone k hk
    rw [minCaseTags, hempty, sInf_empty]

theorem minCaseTags_eq_zero_of_isEmpty_cases {M : Type u} {X : Type v} {Y : Type w}
    [IsEmpty X] (Acc : M → X → Y → Prop) :
    minCaseTags Acc = 0 := by
  have h0 : HasCaseTagging Acc 0 :=
    ⟨fun _ x => isEmptyElim x, fun i => Fin.elim0 i, fun _ x => isEmptyElim x⟩
  exact le_antisymm (by simpa using sInf_le ⟨0, rfl, h0⟩) (zero_le _)

-- Principal theorem: minimum case-dependent tags equals the supremum of slice chromatic numbers.
theorem minCaseTags_eq_iSup_sliceChromaticNumber {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minCaseTags Acc = ⨆ x : X, (sliceIncompatHypergraph Acc x).chromaticNumber := by
  let S : ENat := ⨆ x : X, (sliceIncompatHypergraph Acc x).chromaticNumber
  have hSR : S ≤ minRangeCaseTags Acc := by
    refine iSup_le (fun x => le_sInf ?_)
    rintro n ⟨k, rfl, σ, hσ⟩
    have hc : (sliceIncompatHypergraph Acc x).IsProperColoring (fun m => σ m x) :=
      (caseRangeTagged_iff_sliceColoring Acc σ).mp hσ x
    exact Hypergraph.Colorable.chromaticNumber_le ⟨fun m => σ m x, hc⟩
  have hRL : minRangeCaseTags Acc ≤ minCaseTags Acc := by
    refine sInf_le_sInf ?_
    rintro n ⟨k, rfl, σ, d, hd⟩
    exact ⟨k, rfl, σ, fun x col => d col.1 x, fun m x => hd m x⟩
  have hLS : minCaseTags Acc ≤ S := by
    by_cases htop : S = ⊤
    · rw [htop]
      exact le_top
    · by_cases hX : IsEmpty X
      · rw [minCaseTags_eq_zero_of_isEmpty_cases Acc]
        exact zero_le S
      · by_cases hM : IsEmpty M
        · have h0 : HasCaseTagging Acc 0 :=
            ⟨fun m => isEmptyElim m, fun i => Fin.elim0 i, fun m => isEmptyElim m⟩
          exact le_trans (by simpa using sInf_le ⟨0, rfl, h0⟩) (zero_le S)
        · haveI : Nonempty M := not_isEmpty_iff.mp hM
          rcases ‹Nonempty M› with ⟨m₀⟩
          rcases ENat.ne_top_iff_exists.mp htop with ⟨k, hk⟩
          have hcol : ∀ x : X, (sliceIncompatHypergraph Acc x).Colorable k := by
            intro x
            have hle : (sliceIncompatHypergraph Acc x).chromaticNumber ≤ (k : ENat) := by
              rw [hk]
              exact le_iSup (fun x => (sliceIncompatHypergraph Acc x).chromaticNumber) x
            exact (Hypergraph.chromaticNumber_le_natCast_iff_of_noEmptyEdge
              (sliceIncompatHypergraph_noEmptyEdge Acc x) k).mp hle
          let σ : M → X → Fin k := fun m x => Classical.choose (hcol x) m
          have hσ_col : ∀ x : X,
              (sliceIncompatHypergraph Acc x).IsProperColoring (fun m => σ m x) :=
            fun x => Classical.choose_spec (hcol x)
          have hσ_solv : CaseTaggedSolvable Acc σ := by
            rw [caseTagged_iff]
            intro x col
            by_cases hmem : ∃ m : M, σ m x = col
            · rcases hmem with ⟨m₁, hm₁⟩
              by_contra hinc
              exact hσ_col x { m : M | σ m x = col } ⟨⟨m₁, hm₁⟩, hinc⟩ ⟨col, fun _ hm => hm⟩
            · have hm₀_comp : CompatibleAt Acc x { m : M | σ m x = σ m₀ x } := by
                by_contra hinc
                exact hσ_col x { m : M | σ m x = σ m₀ x }
                  ⟨⟨m₀, rfl⟩, hinc⟩ ⟨σ m₀ x, fun _ hm => hm⟩
              rcases hm₀_comp with ⟨y₀, _⟩
              exact ⟨y₀, fun m hm => False.elim (hmem ⟨m, hm⟩)⟩
          have hle : minCaseTags Acc ≤ (k : ENat) := sInf_le ⟨k, rfl, σ, hσ_solv⟩
          rwa [hk] at hle
  exact le_antisymm hLS (le_trans hSR hRL)

theorem minCaseTags_eq_minRangeCaseTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minCaseTags Acc = minRangeCaseTags Acc := by
  apply le_antisymm
  · rw [minCaseTags_eq_iSup_sliceChromaticNumber]
    refine iSup_le (fun x => le_sInf ?_)
    rintro n ⟨k, rfl, σ, hσ⟩
    exact Hypergraph.Colorable.chromaticNumber_le
      ⟨fun m => σ m x, (caseRangeTagged_iff_sliceColoring Acc σ).mp hσ x⟩
  · refine sInf_le_sInf ?_
    rintro n ⟨k, rfl, σ, d, hd⟩
    exact ⟨k, rfl, σ, fun x col => d col.1 x, fun m x => hd m x⟩

-- Structural comparison between mode-only and case-dependent tagging.
theorem caseTaggedSolvable_of_modeTaggedSolvable {M : Type u} {X : Type v} {Y : Type w} {T : Type t}
    {Acc : M → X → Y → Prop} {τ : M → T} (h : ModeTaggedSolvable Acc τ) :
    CaseTaggedSolvable Acc (fun m _ => τ m) := by
  rcases h with ⟨d, hd⟩
  exact ⟨d, fun m x => hd m x⟩

theorem modeTaggedSolvable_curry_of_caseTaggedSolvable {M : Type u} {X : Type v} {Y : Type w}
    {T : Type t} {Acc : M → X → Y → Prop} {σ : M → X → T} (h : CaseTaggedSolvable Acc σ) :
    ModeTaggedSolvable Acc (fun m => (fun x => σ m x)) := by
  rcases h with ⟨d, hd⟩
  exact ⟨fun f x => d (f x) x, fun m x => hd m x⟩

theorem minCaseTags_le_minModeTags {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) :
    minCaseTags Acc ≤ minModeTags Acc := by
  rw [minCaseTags_eq_iSup_sliceChromaticNumber, minModeTags_eq_chromaticNumber,
    incompatHypergraph_eq_iUnion]
  exact Hypergraph.iSup_chromaticNumber_le_iUnion (sliceIncompatHypergraph Acc)

theorem minModeTags_le_pow_of_fintype {M : Type u} {X : Type v} {Y : Type w} [Fintype X]
    (Acc : M → X → Y → Prop) {k : ℕ} (hk : HasCaseTagging Acc k) :
    minModeTags Acc ≤ ((k ^ Fintype.card X : ℕ) : ENat) := by
  rcases hk with ⟨σ, d, hd⟩
  let e : (X → Fin k) ≃ Fin (k ^ Fintype.card X) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  have hmode : HasModeTagging Acc (k ^ Fintype.card X) := by
    refine ⟨fun m => e (σ m), fun col x => d (e.symm col x) x, fun m x => ?_⟩
    simpa using hd m x
  exact sInf_le ⟨k ^ Fintype.card X, rfl, hmode⟩

theorem minModeTags_le_minCaseTags_pow {M : Type u} {X : Type v} {Y : Type w} [Fintype X]
    (Acc : M → X → Y → Prop) :
    minModeTags Acc ≤ (minCaseTags Acc) ^ Fintype.card X := by
  by_cases htop : minCaseTags Acc = ⊤
  · by_cases hcard : Fintype.card X = 0
    · haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp hcard
      have h0 : minCaseTags Acc = 0 := minCaseTags_eq_zero_of_isEmpty_cases Acc
      rw [h0] at htop
      exact False.elim (by simp at htop)
    · rw [htop]
      have htop_pow : (⊤ : ENat) ^ Fintype.card X = ⊤ := by
        by_contra hne
        have hlt : (⊤ : ENat) ^ Fintype.card X < ⊤ := lt_top_iff_ne_top.mpr hne
        rcases ENat.pow_lt_top_iff.mp hlt with h1 | h2
        · exact lt_irrefl ⊤ h1
        · exact hcard h2
      rw [htop_pow]
      exact le_top
  · have hex : ∃ k : ℕ, HasCaseTagging Acc k := by
      by_contra hnone
      exact htop ((minCaseTags_eq_top_iff Acc).mpr (fun k hk => hnone ⟨k, hk⟩))
    rcases exists_isLeast_caseTagging hex with ⟨k, hk, hleast⟩
    rw [hk, ← Nat.cast_pow]
    exact minModeTags_le_pow_of_fintype Acc hleast.1

-- Cardinal-valued comparison and product/exponential upper bounds.
def HasCaseTaggingCard {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) (κ : Cardinal.{u}) : Prop :=
  ∃ (T : Type u), Cardinal.mk T = κ ∧ ∃ σ : M → X → T, CaseTaggedSolvable Acc σ

noncomputable def minCaseTagsCard {M : Type u} {X : Type v} {Y : Type w}
    (Acc : M → X → Y → Prop) : Cardinal.{u} :=
  sInf { κ : Cardinal.{u} | HasCaseTaggingCard Acc κ }

theorem isLeast_minCaseTagsCard {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfeas : CaseFeasible Acc) :
    IsLeast { κ : Cardinal.{u} | HasCaseTaggingCard Acc κ } (minCaseTagsCard Acc) := by
  rcases hfeas with ⟨T, σ, hσ⟩
  have hne : ({ κ : Cardinal.{u} | HasCaseTaggingCard Acc κ }).Nonempty :=
    ⟨Cardinal.mk T, T, rfl, σ, hσ⟩
  exact ⟨csInf_mem hne, fun κ hκ => csInf_le ⟨0, fun _ _ => zero_le _⟩ hκ⟩

theorem minCaseTagsCard_le_minModeTagsCard {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfeas : ModeFeasible Acc) :
    minCaseTagsCard Acc ≤ minModeTagsCard Acc := by
  have hL := isLeast_minModeTagsCard hfeas
  have hR := isLeast_minCaseTagsCard ((caseFeasible_iff_modeFeasible Acc).mpr hfeas)
  rcases hL.1 with ⟨T, hT, τ, hτ⟩
  exact hR.2 ⟨T, hT, fun m _ => τ m, caseTaggedSolvable_of_modeTaggedSolvable hτ⟩

theorem minModeTagsCard_le_prod_sliceCardChromaticNumber
    {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfeas : ModeFeasible Acc) :
    Cardinal.lift.{v, u} (minModeTagsCard Acc) ≤
      Cardinal.prod (fun x : X => (sliceIncompatHypergraph Acc x).cardChromaticNumber) := by
  have hcol : (incompatHypergraph Acc).IsColorable :=
    (modeFeasible_iff_isColorable Acc).mp hfeas
  have hslice_col : ∀ x : X, (sliceIncompatHypergraph Acc x).IsColorable := by
    rcases hcol with ⟨T, c, hc⟩
    intro x
    rw [incompatHypergraph_eq_iUnion, Hypergraph.isProperColoring_iUnion_iff] at hc
    exact ⟨T, c, hc x⟩
  have hslice_least : ∀ x : X, ∃ (T : Type u),
      Cardinal.mk T = (sliceIncompatHypergraph Acc x).cardChromaticNumber ∧
      ∃ c : M → T, (sliceIncompatHypergraph Acc x).IsProperColoring c :=
    fun x => (Hypergraph.isLeast_cardChromaticNumber (hslice_col x)).1
  let Tx : X → Type u := fun x => Classical.choose (hslice_least x)
  have hTx : ∀ x : X, Cardinal.mk (Tx x) = (sliceIncompatHypergraph Acc x).cardChromaticNumber :=
    fun x => (Classical.choose_spec (hslice_least x)).1
  let cx : ∀ x : X, M → Tx x := fun x =>
    Classical.choose (Classical.choose_spec (hslice_least x)).2
  have hcx : ∀ x : X, (sliceIncompatHypergraph Acc x).IsProperColoring (cx x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hslice_least x)).2
  let τ : M → ((x : X) → Tx x) := fun m x => cx x m
  have hτ_col : (incompatHypergraph Acc).IsProperColoring τ := by
    rw [incompatHypergraph_eq_iUnion, Hypergraph.isProperColoring_iUnion_iff]
    intro x
    exact Hypergraph.isProperColoring_of_comp (g := fun f : (x : X) → Tx x => f x) (hcx x)
  have hτ_range : ModeRangeTaggedSolvable Acc τ :=
    (modeRangeTagged_iff_isProperColoring Acc τ).mpr hτ_col
  let Q : Type u := Quotient (Setoid.ker τ)
  let q : M → Q := Quotient.mk (Setoid.ker τ)
  let g : Q → ((x : X) → Tx x) := Quotient.lift τ (fun _ _ hEq => hEq)
  have hg : Function.Injective g := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_)
    exact Quotient.sound hab
  have hq : ModeTaggedSolvable Acc q := modeTaggedSolvable_quotient_ker hτ_range
  have hleQ : minModeTagsCard Acc ≤ Cardinal.mk Q :=
    csInf_le ⟨0, fun _ _ => zero_le _⟩ ⟨Q, rfl, q, hq⟩
  let g' : ULift.{v} Q → ((x : X) → Tx x) := fun z => g z.down
  have hg' : Function.Injective g' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact congrArg ULift.up (hg hab)
  have hcard : Cardinal.lift.{v, u} (Cardinal.mk Q) ≤
      Cardinal.prod (fun x : X => (sliceIncompatHypergraph Acc x).cardChromaticNumber) := by
    have h1 := Cardinal.mk_le_of_injective hg'
    rw [Cardinal.mk_uLift, Cardinal.mk_pi] at h1
    simpa only [hTx] using h1
  exact le_trans (Cardinal.lift_le.mpr hleQ) hcard

theorem minModeTagsCard_le_minCaseTagsCard_pow {M : Type u} {X : Type v} {Y : Type w}
    {Acc : M → X → Y → Prop} (hfeas : ModeFeasible Acc) :
    Cardinal.lift.{v, u} (minModeTagsCard Acc) ≤
      Cardinal.lift.{v, u} (minCaseTagsCard Acc) ^ Cardinal.lift.{u, v} (Cardinal.mk X) := by
  have hleast := isLeast_minCaseTagsCard ((caseFeasible_iff_modeFeasible Acc).mpr hfeas)
  rcases hleast.1 with ⟨T, hT, σ, hσ⟩
  have hmode : ModeTaggedSolvable Acc (fun m => (fun x => σ m x)) :=
    modeTaggedSolvable_curry_of_caseTaggedSolvable hσ
  let Q : Type u := Quotient (Setoid.ker (fun m => (fun x => σ m x)))
  let q : M → Q := Quotient.mk (Setoid.ker (fun m => (fun x => σ m x)))
  let g : Q → (X → T) := Quotient.lift (fun m => (fun x => σ m x)) (fun _ _ hEq => hEq)
  have hg : Function.Injective g := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_)
    exact Quotient.sound hab
  have hq : ModeTaggedSolvable Acc q :=
    modeTaggedSolvable_quotient_ker (modeRangeTaggedSolvable_of_total hmode)
  have hleQ : minModeTagsCard Acc ≤ Cardinal.mk Q :=
    csInf_le ⟨0, fun _ _ => zero_le _⟩ ⟨Q, rfl, q, hq⟩
  let g' : ULift.{v} Q → (X → T) := fun z => g z.down
  have hg' : Function.Injective g' := by
    rintro ⟨a⟩ ⟨b⟩ hab
    exact congrArg ULift.up (hg hab)
  have hcard : Cardinal.lift.{v, u} (Cardinal.mk Q) ≤
      Cardinal.lift.{v, u} (Cardinal.mk T) ^ Cardinal.lift.{u, v} (Cardinal.mk X) := by
    have h1 := Cardinal.mk_le_of_injective hg'
    rw [Cardinal.mk_uLift, Cardinal.mk_arrow] at h1
    exact h1
  rw [hT] at hcard
  exact le_trans (Cardinal.lift_le.mpr hleQ) hcard

-- Exact collapse regimes where mode-only and case-dependent tagging agree.
theorem minCaseTags_eq_minModeTags_of_isEmpty_modes {M : Type u} {X : Type v} {Y : Type w}
    [IsEmpty M] (Acc : M → X → Y → Prop) :
    minCaseTags Acc = minModeTags Acc := by
  have hM0 : minModeTags Acc = 0 := by
    rw [minModeTags_eq_chromaticNumber]
    exact Hypergraph.chromaticNumber_eq_zero_of_isEmpty _
  have hC0 : minCaseTags Acc = 0 :=
    le_antisymm (hM0 ▸ minCaseTags_le_minModeTags Acc) (zero_le _)
  exact hC0.trans hM0.symm

theorem minCaseTags_eq_minModeTags_of_unique_case {M : Type u} {X : Type v} {Y : Type w}
    [Nonempty X] [Subsingleton X] (Acc : M → X → Y → Prop) :
    minCaseTags Acc = minModeTags Acc := by
  apply le_antisymm (minCaseTags_le_minModeTags Acc)
  rcases ‹Nonempty X› with ⟨x₀⟩
  refine le_sInf ?_
  rintro n ⟨k, rfl, σ, d, hd⟩
  refine sInf_le ⟨k, rfl, fun m => σ m x₀, d, fun m x => ?_⟩
  rw [Subsingleton.elim x x₀]
  exact hd m x₀

theorem minCaseTags_eq_one_iff_minModeTags_eq_one {M : Type u} {X : Type v} {Y : Type w}
    [Nonempty X] (Acc : M → X → Y → Prop) :
    minCaseTags Acc = 1 ↔ minModeTags Acc = 1 := by
  have hhas1 : HasCaseTagging Acc 1 ↔ HasModeTagging Acc 1 := by
    constructor
    · rintro ⟨σ, d, hd⟩
      refine ⟨fun _ => (0 : Fin 1), d, fun m x => ?_⟩
      have hEq : (0 : Fin 1) = σ m x := Subsingleton.elim _ _
      rw [hEq]
      exact hd m x
    · rintro ⟨τ, hτ⟩
      exact ⟨fun m _ => τ m, caseTaggedSolvable_of_modeTaggedSolvable hτ⟩
  have hno0 : HasCaseTagging Acc 0 ↔ HasModeTagging Acc 0 := by
    rcases ‹Nonempty X› with ⟨x₀⟩
    constructor
    · rintro ⟨σ, _⟩
      exact ⟨fun m => σ m x₀, fun i => Fin.elim0 i, fun m => Fin.elim0 (σ m x₀)⟩
    · rintro ⟨τ, hτ⟩
      exact ⟨fun m _ => τ m, caseTaggedSolvable_of_modeTaggedSolvable hτ⟩
  constructor
  · intro hc1
    have h1 : HasCaseTagging Acc 1 := by
      have hex : ∃ k, HasCaseTagging Acc k := by
        by_contra hnone
        have htop := (minCaseTags_eq_top_iff Acc).mpr (fun k hk => hnone ⟨k, hk⟩)
        rw [hc1] at htop
        exact absurd htop (by simp)
      rcases exists_isLeast_caseTagging hex with ⟨k, hk, hleast⟩
      rw [hc1] at hk
      have hk1 : k = 1 := by
        have : (1 : ENat) = (k : ENat) := hk
        exact (Nat.cast_inj.mp this).symm
      exact hk1 ▸ hleast.1
    have hnot0 : ¬ HasCaseTagging Acc 0 := by
      intro h0
      have hle : minCaseTags Acc ≤ 0 := by simpa using sInf_le ⟨0, rfl, h0⟩
      rw [hc1] at hle
      exact absurd (le_antisymm hle (zero_le _)) (by simp)
    refine minModeTags_eq_of_isLeast (hhas1.mp h1) (fun m hm => ?_)
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact hnot0 (hno0.mpr hm)
  · intro hm1
    have h1 : HasModeTagging Acc 1 := by
      have hex : ∃ k, HasModeTagging Acc k := by
        by_contra hnone
        have htop := (minModeTags_eq_top_iff Acc).mpr (fun k hk => hnone ⟨k, hk⟩)
        rw [hm1] at htop
        exact absurd htop (by simp)
      rcases exists_isLeast_modeTagging hex with ⟨k, hk, hleast⟩
      rw [hm1] at hk
      have hk1 : k = 1 := by
        have : (1 : ENat) = (k : ENat) := hk
        exact (Nat.cast_inj.mp this).symm
      exact hk1 ▸ hleast.1
    have hnot0 : ¬ HasModeTagging Acc 0 := by
      intro h0
      have hle : minModeTags Acc ≤ 0 := by simpa using sInf_le ⟨0, rfl, h0⟩
      rw [hm1] at hle
      exact absurd (le_antisymm hle (zero_le _)) (by simp)
    refine minCaseTags_eq_of_isLeast (hhas1.mpr h1) (fun m hm => ?_)
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    exact hnot0 (hno0.mp hm)

/-!
## 6. Explicit Separation Models: Mode-Only vs Case-Dependent Tagging
-/

-- Separation 1 (degenerate empty-case boundary): `0 < 1`.
theorem emptyCases_separation :
    let Acc : Unit → Empty → Empty → Prop := fun _ x _ => Empty.elim x
    minCaseTags Acc = 0 ∧ minModeTags Acc = 1 := by
  dsimp only
  refine ⟨minCaseTags_eq_zero_of_isEmpty_cases _, ?_⟩
  refine minModeTags_eq_of_isLeast
    ⟨fun _ => (0 : Fin 1), fun _ x => Empty.elim x, fun _ x => Empty.elim x⟩ ?_
  intro k hk
  rcases hk with ⟨τ, _⟩
  by_contra hlt
  have hk0 : k = 0 := by omega
  subst hk0
  exact Fin.elim0 (τ ())

-- Separation 2 (minimal non-degenerate dimensions: `|M|=3, |X|=2, |Y|=2`): `2 < 3`.
def minimalSepFun (m : Fin 3) (x : Fin 2) : Bool :=
  match m.val, x.val with
  | 0, _ => false
  | 1, 0 => false
  | 1, _ => true
  | _, 0 => true
  | _, _ => false

theorem minimal_separation_3_2_2 :
    minCaseTags (functionalAcc minimalSepFun) = 2 ∧
      minModeTags (functionalAcc minimalSepFun) = 3 := by
  constructor
  · refine minCaseTags_eq_of_isLeast ?_ ?_
    · refine ⟨fun m x => if minimalSepFun m x then (1 : Fin 2) else 0,
        fun col _ => decide (col = 1), fun m x => ?_⟩
      cases h : minimalSepFun m x <;> simp [functionalAcc]
    · intro k hk
      rcases hk with ⟨σ, d, hd⟩
      let emb : Bool → Fin k := fun b => if b then σ 2 0 else σ 0 0
      have hemb : Function.Injective emb := by
        intro b₁ b₂ hEq
        cases b₁ <;> cases b₂
        · rfl
        · have h0 : d (σ 0 0) 0 = false := hd 0 0
          have h2 : d (σ 2 0) 0 = true := hd 2 0
          have hσ : σ 0 0 = σ 2 0 := hEq
          rw [hσ] at h0
          exact False.elim (by cases (h0.symm.trans h2))
        · have h0 : d (σ 0 0) 0 = false := hd 0 0
          have h2 : d (σ 2 0) 0 = true := hd 2 0
          have hσ : σ 2 0 = σ 0 0 := hEq
          rw [hσ] at h2
          exact False.elim (by cases (h0.symm.trans h2))
        · rfl
      simpa using Fintype.card_le_of_injective emb hemb
  · refine minModeTags_eq_of_isLeast
      ⟨id, minimalSepFun, fun _ _ => rfl⟩ ?_
    intro k hk
    rcases hk with ⟨τ, d, hd⟩
    have hinj : Function.Injective τ := by
      intro m₁ m₂ hEq
      have hagree : ∀ x : Fin 2, minimalSepFun m₁ x = minimalSepFun m₂ x :=
        fun x => (hd m₁ x).symm.trans (by rw [hEq]; exact hd m₂ x)
      rcases m₁ with ⟨m₁, hm₁⟩
      rcases m₂ with ⟨m₂, hm₂⟩
      apply Fin.ext
      match m₁, m₂ with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => have h := hagree 1; simp [minimalSepFun] at h
      | 1, 0 => have h := hagree 1; simp [minimalSepFun] at h
      | 0, 2 => have h := hagree 0; simp [minimalSepFun] at h
      | 2, 0 => have h := hagree 0; simp [minimalSepFun] at h
      | 1, 2 => have h := hagree 0; simp [minimalSepFun] at h
      | 2, 1 => have h := hagree 0; simp [minimalSepFun] at h
      | n + 3, _ => omega
      | _, n + 3 => omega
    simpa using Fintype.card_le_of_injective τ hinj

-- Separation 3 (sharp exponential family matching `minModeTags ≤ minCaseTags ^ |X|`).
def evalAcc (r k : ℕ) : (Fin r → Fin k) → Fin r → Fin k → Prop :=
  functionalAcc (fun m x => m x)

theorem exponential_separation_family {r k : ℕ} (hr : 0 < r) :
    minCaseTags (evalAcc r k) = (k : ENat) ∧
      minModeTags (evalAcc r k) = ((k ^ r : ℕ) : ENat) := by
  constructor
  · refine minCaseTags_eq_of_isLeast
      ⟨fun m x => m x, fun col _ => col, fun _ _ => rfl⟩ ?_
    intro n hn
    rcases hn with ⟨σ, d, hd⟩
    let x₀ : Fin r := ⟨0, hr⟩
    let emb : Fin k → Fin n := fun a => σ (fun _ => a) x₀
    have hemb : Function.Injective emb := by
      intro a b hEq
      have ha : d (σ (fun _ => a) x₀) x₀ = a := hd (fun _ => a) x₀
      have hb : d (σ (fun _ => b) x₀) x₀ = b := hd (fun _ => b) x₀
      have hσ : σ (fun _ => a) x₀ = σ (fun _ => b) x₀ := hEq
      rw [hσ] at ha
      exact ha.symm.trans hb
    simpa using Fintype.card_le_of_injective emb hemb
  · refine minModeTags_eq_of_isLeast ?_ ?_
    · let e : (Fin r → Fin k) ≃ Fin (k ^ r) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
      refine ⟨e, fun col x => e.symm col x, fun m x => ?_⟩
      simp [evalAcc, functionalAcc]
    · intro n hn
      rcases hn with ⟨τ, d, hd⟩
      have hinj : Function.Injective τ := by
        intro m₁ m₂ hEq
        funext x
        have h1 : d (τ m₁) x = m₁ x := hd m₁ x
        have h2 : d (τ m₂) x = m₂ x := hd m₂ x
        rw [hEq] at h1
        exact h1.symm.trans h2
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective τ hinj

-- Separation 4 (finite case-dependent vs infinite mode-only: `2` vs `⊤` / `ℵ₀`).
def indicatorAcc : ℕ → ℕ → Bool → Prop :=
  functionalAcc (fun m x => decide (m = x))

theorem finiteCase_infiniteMode_separation :
    minCaseTags indicatorAcc = 2 ∧
      minModeTags indicatorAcc = ⊤ ∧
      minCaseTagsCard indicatorAcc = 2 ∧
      minModeTagsCard indicatorAcc = Cardinal.aleph0 := by
  have hcase2 : HasCaseTagging indicatorAcc 2 := by
    refine ⟨fun m x => if m = x then (1 : Fin 2) else 0,
      fun col _ => decide (col = 1), fun m x => ?_⟩
    by_cases h : m = x <;> simp [indicatorAcc, functionalAcc, h]
  have hcase_min : ∀ n : ℕ, HasCaseTagging indicatorAcc n → 2 ≤ n := by
    rintro n ⟨σ, d, hd⟩
    let emb : Bool → Fin n := fun b => if b then σ 0 0 else σ 1 0
    have hemb : Function.Injective emb := by
      intro b₁ b₂ hEq
      cases b₁ <;> cases b₂
      · rfl
      · have h0 : d (σ 0 0) 0 = true := by simpa [indicatorAcc, functionalAcc] using hd 0 0
        have h1 : d (σ 1 0) 0 = false := by simpa [indicatorAcc, functionalAcc] using hd 1 0
        have hσ : σ 1 0 = σ 0 0 := hEq
        rw [hσ] at h1
        exact False.elim (by cases (h0.symm.trans h1))
      · have h0 : d (σ 0 0) 0 = true := by simpa [indicatorAcc, functionalAcc] using hd 0 0
        have h1 : d (σ 1 0) 0 = false := by simpa [indicatorAcc, functionalAcc] using hd 1 0
        have hσ : σ 0 0 = σ 1 0 := hEq
        rw [hσ] at h0
        exact False.elim (by cases (h0.symm.trans h1))
      · rfl
    simpa using Fintype.card_le_of_injective emb hemb
  have hcase_enat : minCaseTags indicatorAcc = 2 :=
    minCaseTags_eq_of_isLeast hcase2 hcase_min
  have hmode_no_fin : ∀ k : ℕ, ¬ HasModeTagging indicatorAcc k := by
    rintro k ⟨τ, d, hd⟩
    rcases Finite.exists_ne_map_eq_of_infinite τ with ⟨m₁, m₂, hne, hEq⟩
    have h1 : d (τ m₁) m₁ = true := by simpa [indicatorAcc, functionalAcc] using hd m₁ m₁
    have h2 : d (τ m₂) m₁ = false := by
      simpa [indicatorAcc, functionalAcc, Ne.symm hne] using hd m₂ m₁
    rw [hEq] at h1
    cases (h1.symm.trans h2)
  have hmode_top : minModeTags indicatorAcc = ⊤ :=
    (minModeTags_eq_top_iff indicatorAcc).mpr hmode_no_fin
  have hfeas : ModeFeasible indicatorAcc :=
    ⟨ℕ, id, fun m x => decide (m = x), fun _ _ => rfl⟩
  have hcase_card : minCaseTagsCard indicatorAcc = 2 := by
    have hleast := isLeast_minCaseTagsCard ((caseFeasible_iff_modeFeasible indicatorAcc).mpr hfeas)
    apply le_antisymm
    · rcases hcase2 with ⟨σ, hσ⟩
      have hle : minCaseTagsCard indicatorAcc ≤ Cardinal.mk (Fin 2) :=
        hleast.2 ⟨Fin 2, rfl, σ, hσ⟩
      simpa using hle
    · have hlt_al : minCaseTagsCard indicatorAcc < Cardinal.aleph0 := by
        rcases hcase2 with ⟨σ, hσ⟩
        have hle : minCaseTagsCard indicatorAcc ≤ 2 := by
          simpa using hleast.2 ⟨Fin 2, rfl, σ, hσ⟩
        exact lt_of_le_of_lt hle (by simp)
      rcases Cardinal.lt_aleph0.mp hlt_al with ⟨n, hn⟩
      rcases hleast.1 with ⟨T, hT, σ, d, hd⟩
      have hmk : Cardinal.mk T = Cardinal.mk (Fin n) := by
        rw [hT, hn, Cardinal.mk_fin]
      rcases Cardinal.eq.mp hmk with ⟨e⟩
      have hn_tag : HasCaseTagging indicatorAcc n := by
        refine ⟨fun m x => e (σ m x), fun col x => d (e.symm col) x, fun m x => ?_⟩
        simpa using hd m x
      have h2n : 2 ≤ n := hcase_min n hn_tag
      rw [hn]
      exact_mod_cast h2n
  have hmode_card : minModeTagsCard indicatorAcc = Cardinal.aleph0 := by
    have hleast := isLeast_minModeTagsCard hfeas
    apply le_antisymm
    · have hle : minModeTagsCard indicatorAcc ≤ Cardinal.mk ℕ :=
        hleast.2 ⟨ℕ, rfl, id, fun m x => decide (m = x), fun _ _ => rfl⟩
      rwa [Cardinal.mk_nat] at hle
    · by_contra hlt
      rcases Cardinal.lt_aleph0.mp (lt_of_not_ge hlt) with ⟨k, hk⟩
      rcases hleast.1 with ⟨T, hT, τ, d, hd⟩
      have hmk : Cardinal.mk T = Cardinal.mk (Fin k) := by
        rw [hT, hk, Cardinal.mk_fin]
      rcases Cardinal.eq.mp hmk with ⟨e⟩
      refine hmode_no_fin k ⟨e ∘ τ, fun col x => d (e.symm col) x, fun m x => ?_⟩
      simpa using hd m x
  exact ⟨hcase_enat, hmode_top, hcase_card, hmode_card⟩

-- Separation 5 (purely relational three-way separation: pairwise graph `1` < case `2` < mode `3`).
def relSepAcc (m : Fin 3 × Fin 3) (x : Fin 2) (y : Fin 3) : Prop :=
  if x.val = 0 then y ≠ m.1 else y ≠ m.2

theorem relational_three_way_separation :
    (pairwiseIncompatGraph relSepAcc).chromaticNumber = 1 ∧
      minCaseTags relSepAcc = 2 ∧
      minModeTags relSepAcc = 3 ∧
      (incompatHypergraph relSepAcc).chromaticNumber = 3 := by
  have hgraph1 : (pairwiseIncompatGraph relSepAcc).chromaticNumber = 1 := by
    have hbot : pairwiseIncompatGraph relSepAcc = ⊥ := by
      ext u v
      simp only [pairwiseIncompatGraph, SimpleGraph.bot_adj, iff_false]
      rintro ⟨-, hinc⟩
      apply hinc
      intro x
      by_cases hx : x.val = 0
      · rcases exists_ne_two_fin3 u.1 v.1 with ⟨y, hyu, hyv⟩
        refine ⟨y, fun m hm => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl <;> simp [relSepAcc, hx, hyu, hyv]
      · rcases exists_ne_two_fin3 u.2 v.2 with ⟨y, hyu, hyv⟩
        refine ⟨y, fun m hm => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl <;> simp [relSepAcc, hx, hyu, hyv]
    exact SimpleGraph.chromaticNumber_eq_one_iff.mpr ⟨hbot, ⟨(0, 0)⟩⟩
  have hcase2 : minCaseTags relSepAcc = 2 := by
    refine minCaseTags_eq_of_isLeast ?_ ?_
    · refine ⟨fun m x =>
          if x.val = 0 then (if m.1 = 0 then (1 : Fin 2) else 0)
          else (if m.2 = 0 then (1 : Fin 2) else 0),
        fun col _ => if col = 0 then (0 : Fin 3) else 1, fun m x => ?_⟩
      by_cases hx : x.val = 0
      · by_cases hm : m.1 = 0
        · simp [relSepAcc, hx, hm]
        · simp [relSepAcc, hx, hm, Ne.symm hm]
      · by_cases hm : m.2 = 0
        · simp [relSepAcc, hx, hm]
        · simp [relSepAcc, hx, hm, Ne.symm hm]
    · intro k hk
      rcases hk with ⟨σ, d, hd⟩
      by_contra hlt
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · exact Fin.elim0 (σ (0, 0) 0)
      · let y₀ : Fin 3 := d 0 0
        have hσ : σ (y₀, 0) 0 = 0 := Subsingleton.elim _ _
        have hacc := hd (y₀, 0) 0
        simp only [relSepAcc, Fin.val_zero, ↓reduceIte, hσ] at hacc
        exact hacc rfl
  have hmode3 : minModeTags relSepAcc = 3 := by
    refine minModeTags_eq_of_isLeast ?_ ?_
    · refine ⟨fun m =>
          if m.1.val ≠ 0 ∧ m.2.val ≠ 0 then (0 : Fin 3)
          else if m.1.val ≠ 1 ∧ m.2.val ≠ 1 then (1 : Fin 3)
          else (2 : Fin 3),
        fun col _ => col, fun m x => ?_⟩
      rcases m with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hne : ∀ c : Fin 3,
          c = (if a ≠ 0 ∧ b ≠ 0 then (0 : Fin 3)
               else if a ≠ 1 ∧ b ≠ 1 then (1 : Fin 3)
               else (2 : Fin 3)) →
          c ≠ ⟨a, ha⟩ ∧ c ≠ ⟨b, hb⟩ := by
        intro c hc
        subst hc
        by_cases h0 : a ≠ 0 ∧ b ≠ 0
        · rw [if_pos h0]
          exact ⟨fun h => h0.1 (congrArg Fin.val h).symm,
            fun h => h0.2 (congrArg Fin.val h).symm⟩
        · rw [if_neg h0]
          by_cases h1 : a ≠ 1 ∧ b ≠ 1
          · rw [if_pos h1]
            exact ⟨fun h => h1.1 (congrArg Fin.val h).symm,
              fun h => h1.2 (congrArg Fin.val h).symm⟩
          · rw [if_neg h1]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · have ha2 : a = 2 := (congrArg Fin.val h).symm
              omega
            · have hb2 : b = 2 := (congrArg Fin.val h).symm
              omega
      have hab := hne _ rfl
      by_cases hx : x.val = 0
      · simpa [relSepAcc, hx] using hab.1
      · simpa [relSepAcc, hx] using hab.2
    · intro k hk
      rcases hk with ⟨τ, d, hd⟩
      by_contra hlt
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Fin.elim0 (τ (0, 0))
      · let y₀ : Fin 3 := d 0 0
        have hτ : τ (y₀, 0) = 0 := Subsingleton.elim _ _
        have hacc := hd (y₀, 0) 0
        simp only [relSepAcc, Fin.val_zero, ↓reduceIte, hτ] at hacc
        exact hacc rfl
      · let m₀ : Fin 3 × Fin 3 := (d 0 0, d 1 1)
        rcases hτ : τ m₀ with ⟨tval, htlt⟩
        match tval with
        | 0 =>
          have h0 : τ m₀ = 0 := Fin.ext (congrArg Fin.val hτ)
          have hacc := hd m₀ 0
          simp only [relSepAcc, Fin.val_zero, ↓reduceIte, h0] at hacc
          exact hacc rfl
        | 1 =>
          have h1 : τ m₀ = 1 := Fin.ext (congrArg Fin.val hτ)
          have hacc := hd m₀ 1
          simp only [relSepAcc, Fin.val_one, one_ne_zero, ↓reduceIte, h1] at hacc
          exact hacc rfl
        | n + 2 => omega
  exact ⟨hgraph1, hcase2, hmode3, (minModeTags_eq_chromaticNumber relSepAcc).symm.trans hmode3⟩

end MinimumAlignmentInformation

#print axioms MinimumAlignmentInformation.modeTaggedSolvable_sound
#print axioms MinimumAlignmentInformation.effectiveModeDecoder_isModeDecoder
#print axioms MinimumAlignmentInformation.modeTagged_iff
#print axioms MinimumAlignmentInformation.modeTagged_iff_isProperColoring
#print axioms MinimumAlignmentInformation.modeRangeTagged_iff_isProperColoring
#print axioms MinimumAlignmentInformation.functional_modeRangeTagged_iff
#print axioms MinimumAlignmentInformation.modeFeasible_iff_serial
#print axioms MinimumAlignmentInformation.minModeTags_eq_chromaticNumber
#print axioms MinimumAlignmentInformation.minModeTagsCard_eq_cardChromaticNumber
#print axioms MinimumAlignmentInformation.finitary_chromaticNumber_eq_minModeTags_of_finite_acceptable
#print axioms MinimumAlignmentInformation.minimal_chromaticNumber_eq_minModeTags_of_finite_acceptable
#print axioms MinimumAlignmentInformation.unboundedThreshold_finitary_lt_minModeTags
#print axioms MinimumAlignmentInformation.caseTagged_iff
#print axioms MinimumAlignmentInformation.minCaseTags_eq_iSup_sliceChromaticNumber
#print axioms MinimumAlignmentInformation.minCaseTags_le_minModeTags
#print axioms MinimumAlignmentInformation.minModeTags_le_minCaseTags_pow
#print axioms MinimumAlignmentInformation.minModeTagsCard_le_prod_sliceCardChromaticNumber
#print axioms MinimumAlignmentInformation.minCaseTags_eq_one_iff_minModeTags_eq_one
#print axioms MinimumAlignmentInformation.exponential_separation_family
#print axioms MinimumAlignmentInformation.finiteCase_infiniteMode_separation
#print axioms MinimumAlignmentInformation.relational_three_way_separation
