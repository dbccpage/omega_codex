/-!
# Polymorphic Combinatorial Gluing, S(n) Carrier Rigidity, and Label Partition Bounds

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero `opaque`, zero custom declarations). AuthorityEffect: None.

Synthesizes three core combinatorial components with all historical `opaque`
shells removed and explicit scope boundaries preserved:
1. Section 1 (de-opaqued from `SolutionMub6GluingG3Opaque.lean` / `Gluing.lean`):
   polymorphic finite-family gluing combinatorics parameterized over an arbitrary
   type `Basis : Type` and relation `mu : Basis → Basis → Prop`, plus finite
   negative controls showing `G1` alone or `G2` alone fails to exclude a 7-family.
2. Section 2 (from `Mub6L1SnTower.lean`): carrier rigidity and `S₂` symmetry
   obstruction for two-element distinctions.
3. Section 3 (from `SolutionMub6RouteCLabelArithmetic.lean` / `RouteCFourierLandingBypass.lean`):
   natural-number partition arithmetic on supplied label counts. These lemmas
   operate purely on supplied natural-number partition counts and supply no
   matrix classification or transition-edge membership map.
-/

namespace MUB.CombinatorialGluing

-- ============================================================================
-- Section 1: Polymorphic MUB Gluing Combinatorics (Zero `opaque`)
-- ============================================================================

section Gluing

variable {Basis : Type} (mu : Basis → Basis → Prop)

/-- A family of `n` bases is pairwise related by `mu` on distinct indices. -/
def PairwiseMU {n : Nat} (B : Fin n → Basis) : Prop :=
  ∀ (i j : Fin n), i ≠ j → mu (B i) (B j)

/-- Existence of a pairwise `mu`-related 7-family. -/
def CompleteMUB6 : Prop :=
  ∃ (B : Fin 7 → Basis), PairwiseMU mu B

/-- Nonexistence of a pairwise `mu`-related 7-family. -/
def NoCompleteMUB6 : Prop :=
  ¬ CompleteMUB6 mu

/-- Existence of a pairwise `mu`-related 4-family. -/
def FourMUB6 : Prop :=
  ∃ (B : Fin 4 → Basis), PairwiseMU mu B

/-- Nonexistence of a pairwise `mu`-related 4-family. -/
def NoFourMUB6 : Prop :=
  ¬ FourMUB6 mu

/-- A triple of bases pairwise related by `mu`. -/
structure MUTriple where
  b0 : Basis
  b1 : Basis
  b2 : Basis
  mu01 : mu b0 b1
  mu02 : mu b0 b2
  mu12 : mu b1 b2

/-- A fourth basis related by `mu` to all three members of a triple `T`. -/
def HasFourthBasis (T : MUTriple mu) : Prop :=
  ∃ (b3 : Basis), mu T.b0 b3 ∧ mu T.b1 b3 ∧ mu T.b2 b3

/-- Witness that `T` is a constituent triple of a 7-family `B`. -/
def InConfig (T : MUTriple mu) (B : Fin 7 → Basis) : Prop :=
  ∃ (i0 i1 i2 : Fin 7),
    i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
    T.b0 = B i0 ∧ T.b1 = B i1 ∧ T.b2 = B i2

/-- Witness that `T` is a constituent triple of a 4-family `B`. -/
def InConfig4 (T : MUTriple mu) (B : Fin 4 → Basis) : Prop :=
  ∃ (i0 i1 i2 : Fin 4),
    i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
    T.b0 = B i0 ∧ T.b1 = B i1 ∧ T.b2 = B i2

/-- Embedding `Fin 4 → Fin 7`. -/
def fin4ToFin7 (i : Fin 4) : Fin 7 := ⟨i.val, by omega⟩

theorem fin4ToFin7_injective (i j : Fin 4) (h : fin4ToFin7 i = fin4ToFin7 j) : i = j := by
  have hv : (fin4ToFin7 i).val = (fin4ToFin7 j).val := congrArg Fin.val h
  exact Fin.ext hv

/-- If no 4-family exists under `mu`, then no 7-family exists under `mu`. -/
theorem no_complete_mub6_of_no_four_mub6 (h : NoFourMUB6 mu) : NoCompleteMUB6 mu := by
  intro ⟨B7, hB7⟩
  apply h
  refine ⟨fun i => B7 (fin4ToFin7 i), ?_⟩
  intro i j hij
  exact hB7 (fin4ToFin7 i) (fin4ToFin7 j) (fun heq => hij (fin4ToFin7_injective i j heq))

/-- Explicit choice of a fourth index distinct from any three indices in `Fin 7`. -/
def candidateFourth (i0 i1 i2 : Fin 7) : Fin 7 :=
  if 0 ≠ i0 ∧ 0 ≠ i1 ∧ 0 ≠ i2 then 0
  else if 1 ≠ i0 ∧ 1 ≠ i1 ∧ 1 ≠ i2 then 1
  else if 2 ≠ i0 ∧ 2 ≠ i1 ∧ 2 ≠ i2 then 2
  else 3

theorem candidateFourth_distinct (i0 i1 i2 : Fin 7) :
    candidateFourth i0 i1 i2 ≠ i0 ∧
    candidateFourth i0 i1 i2 ≠ i1 ∧
    candidateFourth i0 i1 i2 ≠ i2 := by
  revert i0 i1 i2
  decide

/-- Gate `G3` (basis gluing): every constituent triple of a pairwise `mu`-related
7-family has a fourth basis within that family. -/
def G3 : Prop :=
  ∀ (B : Fin 7 → Basis), PairwiseMU mu B →
    ∀ (T : MUTriple mu), InConfig mu T B → HasFourthBasis mu T

/-- Combinatorial proof of `G3` for any carrier `Basis` and relation `mu`. -/
theorem g3_basis_gluing : G3 mu := by
  intro B hB T ⟨i0, i1, i2, _, _, _, h0, h1, h2⟩
  let i3 := candidateFourth i0 i1 i2
  have hd := candidateFourth_distinct i0 i1 i2
  refine ⟨B i3, ?_, ?_, ?_⟩
  · rw [h0]; exact hB i0 i3 (Ne.symm hd.1)
  · rw [h1]; exact hB i1 i3 (Ne.symm hd.2.1)
  · rw [h2]; exact hB i2 i3 (Ne.symm hd.2.2)

/-- If no triple under `mu` extends to a fourth basis, then no 4-family exists. -/
theorem no_four_mub6_of_no_triple_extension
    (h : ∀ (T : MUTriple mu), ¬ HasFourthBasis mu T) : NoFourMUB6 mu := by
  intro ⟨B, hB⟩
  let T0 : MUTriple mu := {
    b0 := B 0
    b1 := B 1
    b2 := B 2
    mu01 := hB 0 1 (by decide)
    mu02 := hB 0 2 (by decide)
    mu12 := hB 1 2 (by decide)
  }
  exact h T0 ⟨B 3, hB 0 3 (by decide), hB 1 3 (by decide), hB 2 3 (by decide)⟩

/-- Gate `G1` (landing cover): every 7-family has a constituent triple in a covered class. -/
def G1 {TripleClass : Type} (Covered : TripleClass → Prop)
    (belongs : MUTriple mu → TripleClass → Prop) : Prop :=
  ∀ (B : Fin 7 → Basis), PairwiseMU mu B →
    ∃ (T : MUTriple mu), InConfig mu T B ∧ ∃ c, Covered c ∧ belongs T c

/-- Gate `G2` (classwise non-extension): no triple in any covered class has a fourth basis. -/
def G2 {TripleClass : Type} (Covered : TripleClass → Prop)
    (belongs : MUTriple mu → TripleClass → Prop) : Prop :=
  ∀ c, Covered c → ∀ (T : MUTriple mu), belongs T c → ¬ HasFourthBasis mu T

/-- Polymorphic gluing assembly: given `G1` and `G2`, the combinatorial theorem
`g3_basis_gluing` rules out any pairwise `mu`-related 7-family. -/
theorem gluing_assembly {TripleClass : Type}
    (Covered : TripleClass → Prop) (belongs : MUTriple mu → TripleClass → Prop)
    (hG1 : G1 mu Covered belongs) (hG2 : G2 mu Covered belongs) :
    NoCompleteMUB6 mu := by
  intro ⟨B, hB⟩
  obtain ⟨T, hIn, c, hCov, hBel⟩ := hG1 B hB
  exact hG2 c hCov T hBel (g3_basis_gluing mu B hB T hIn)

/-- Decomposition of `G2` into a representative wall plus invariance across each class. -/
theorem g2_of_wall_and_transport {TripleClass : Type}
    (Covered : TripleClass → Prop) (belongs : MUTriple mu → TripleClass → Prop)
    (hWall : ∀ c, Covered c → ∃ Trep, belongs Trep c ∧ ¬ HasFourthBasis mu Trep)
    (hTrans : ∀ c, Covered c → ∀ T T', belongs T c → belongs T' c →
      (HasFourthBasis mu T ↔ HasFourthBasis mu T')) :
    G2 mu Covered belongs := by
  intro c hc T hT hHas4
  obtain ⟨Trep, hRepBel, hNo4Rep⟩ := hWall c hc
  exact hNo4Rep ((hTrans c hc T Trep hT hRepBel).mp hHas4)

end Gluing

/-! ### Finite negative controls for `G1` and `G2` independence -/

/-- Negative control: on `Basis := Fin 7` with `mu := (· ≠ ·)`, `G1` holds
(every 7-family lands in the single covered class `Unit.unit`), yet a 7-family
still exists (`id : Fin 7 → Fin 7`). Thus `G1` alone cannot establish `NoCompleteMUB6`. -/
theorem g1_alone_does_not_exclude_complete_mub6 :
    G1 (fun a b : Fin 7 => a ≠ b) (fun _ : Unit => True) (fun _ _ => True) ∧
      CompleteMUB6 (fun a b : Fin 7 => a ≠ b) := by
  constructor
  · intro B hB
    let T0 : MUTriple (fun a b : Fin 7 => a ≠ b) := {
      b0 := B 0
      b1 := B 1
      b2 := B 2
      mu01 := hB 0 1 (by decide)
      mu02 := hB 0 2 (by decide)
      mu12 := hB 1 2 (by decide)
    }
    exact ⟨T0, ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩, (), trivial, trivial⟩
  · exact ⟨id, fun _ _ hij => hij⟩

/-- Negative control: on `Basis := Fin 7` with `mu := (· ≠ ·)`, `G2` holds
vacuously when `Covered := fun _ => False`, yet a 7-family still exists.
Thus `G2` alone cannot establish `NoCompleteMUB6`. -/
theorem g2_alone_does_not_exclude_complete_mub6 :
    G2 (fun a b : Fin 7 => a ≠ b) (fun _ : Unit => False) (fun _ _ => True) ∧
      CompleteMUB6 (fun a b : Fin 7 => a ≠ b) := by
  constructor
  · intro _ hFalse
    exact False.elim hFalse
  · exact ⟨id, fun _ _ hij => hij⟩

-- ============================================================================
-- Section 2: S(n) Tower Carrier Rigidity (from `Mub6L1SnTower.lean`)
-- ============================================================================

/-- An irreflexive relation forces endpoint inequality whenever witnessed. -/
theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

/-- A subsingleton carrier hosts no witnessed irreflexive relation. -/
theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

/-- The directed cut `D2` on `Bool`: the single oriented arc `false → true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- Every endomap of `Bool` preserving and reflecting `D2` is the identity. -/
theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

/-- The symmetric link `S2` on `Bool`: inequality `x ≠ y`. -/
def S2 (x y : Bool) : Prop := x ≠ y

/-- Boolean negation is an automorphism of the symmetric link `S2`. -/
theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

/-- Any Boolean classifier invariant under `S2` transposition is constant. -/
theorem symmetric_no_equivariant_classifier (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true := by
  simpa using (hinv false).symm

-- ============================================================================
-- Section 3: Natural-Number Label Partition Arithmetic (Explicit Scope)
-- ============================================================================

/-- Binomial pair count `n(n - 1)/2`. -/
def pairCombinations (n : Nat) : Nat := n * (n - 1) / 2

/-- Binomial triple count `n(n - 1)(n - 2)/6`. -/
def triadCombinations (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

/-- Natural-number partition with supplied capacity bounds. The field names are
symbolic labels only; this structure supplies no matrix classification or
transition-edge membership map. -/
structure MUB6OrbitConfiguration where
  n_dita : Nat
  n_tao : Nat
  n_szollosi : Nat
  n_haagerup : Nat
  h_sum : 6 = n_dita + n_tao + n_szollosi + n_haagerup
  h_cross : n_tao + n_szollosi ≤ 1
  h_haag : n_haagerup ≤ 0

/-- The supplied sum and capacity inequalities force `5 ≤ cfg.n_dita`. -/
theorem fourier_count_ge_five (cfg : MUB6OrbitConfiguration) : 5 ≤ cfg.n_dita := by
  have hs := cfg.h_sum
  have hc := cfg.h_cross
  have hh := cfg.h_haag
  omega

/-- Pair count on the supplied `n_dita` label is at least 10. -/
theorem fourier_pairs_ge_ten (cfg : MUB6OrbitConfiguration) :
    10 ≤ pairCombinations cfg.n_dita := by
  have h5 : 5 ≤ cfg.n_dita := fourier_count_ge_five cfg
  have h6 : cfg.n_dita ≤ 6 := by
    have hs := cfg.h_sum
    omega
  have hcases : cfg.n_dita = 5 ∨ cfg.n_dita = 6 := by omega
  rcases hcases with h | h <;> rw [h] <;> decide

/-- Triple count on the supplied `n_dita` label is at least 10. -/
theorem fourier_triads_ge_ten (cfg : MUB6OrbitConfiguration) :
    10 ≤ triadCombinations cfg.n_dita := by
  have h5 : 5 ≤ cfg.n_dita := fourier_count_ge_five cfg
  have h6 : cfg.n_dita ≤ 6 := by
    have hs := cfg.h_sum
    omega
  have hcases : cfg.n_dita = 5 ∨ cfg.n_dita = 6 := by omega
  rcases hcases with h | h <;> rw [h] <;> decide

/-- Arithmetic lower bound `15 ≤ n_dita + C(n_dita, 2)` on the supplied label counts.
Supplies no matrix classification. -/
theorem fourier_landing_edges_lower_bound (cfg : MUB6OrbitConfiguration) :
    15 ≤ cfg.n_dita + pairCombinations cfg.n_dita := by
  have hd := fourier_count_ge_five cfg
  have hp := fourier_pairs_ge_ten cfg
  omega

end MUB.CombinatorialGluing
