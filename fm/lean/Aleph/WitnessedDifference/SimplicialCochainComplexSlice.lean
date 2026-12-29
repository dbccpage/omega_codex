import WitnessedDifference.GraphTallyCohomology
import WitnessedDifference.CechContextCohomology
import WitnessedDifference.HigherSimplicialCohomology
import WitnessedDifference.Z2Associator

/-!
# SimplicialCochainComplexSlice: degree-generic alternating simplicial cochain complex d_{k+1} ∘ d_k = 0 for all k, cone-homotopy exactness, and adapters to DER-13003, DER-55, and DER-206 (DER-14503, first slice of IMG-01)

Layer: formal distinction and structural obstruction. Nothing here is an operational specification
or a performed witnessing.

Context (Band `B-GEO`, Stage 5 Problem 4, first derived slice motivating `IMG-01`). `IMG-01`
(`higher_simplicial_carrier_terms`) calls for arbitrary degree-`k` (`k >= 5`) simplicial cochain
complexes extending the fixed low-degree `Delta^2`, `Delta^3`, `dDelta^3`, and `Delta^4` complexes in
`DER-30` and `DER-55` (`HigherSimplicialCohomology`), alongside non-abelian presheaf cohomology.

This module delivers the first derived slice of `IMG-01` — the constructive degree-generic
alternating simplicial cochain complex over any vertex type `V : Type` for all `k : Nat` (while
leaving general non-abelian presheaf cohomology open on `IMG-01`):

1. **Simplicial face deletion and commuting face law:**
   - `deleteSlot i σ` deletes slot `i : Fin (k + 2)` from `(k + 2)`-tuple `σ`;
   - `deleteSlot_comm`: for all `j, i : Fin (k + 2)` with `j.val ≤ i.val`, deleting `i + 1` then `j`
     agrees with deleting `j` then `i`.
2. **Degree-generic alternating coboundary `sCoboundary k` and `d_{k+1} ∘ d_k = 0` for all `k : Nat`:**
   - `SCochain V k := (Fin (k + 1) → V) → Int` and `sCoboundary k : SCochain V k → SCochain V (k + 1)`;
   - `sCoboundary_comp_zero`: `sCoboundary (k + 1) (sCoboundary k c) σ = 0` for **every** `k : Nat`
     and `V : Type`, via triangular cancellation (`triangle_cancel`);
   - `sCoboundary_cone_homotopy` and `full_simplex_cocycle_exact_iff`: rooted cone antiderivative
     `coneAntiderivative r` establishes `ker d_{k+1} = im d_k` on the full tuple complex `SCochain V`
     for all `k : Nat` (instantiated explicitly at degree `k = 5` on `Fin 7`).
3. **Explicit chain-map / adapter theorems:**
   - Degree `0 → 1` (`DER-13003` / `DER-14500`): `sCoboundary0_matches_graph_d0`;
   - Degree `1 → 2` on `Fin 4` (`DER-55` hollow tetrahedron): `sCoboundary1_matches_tet_d1`,
     `sCoboundary2_tet_eq_neg_bianchiCharge`, and `hollow_tet_monopole_not_sCoboundary1`;
   - Degree `2 → 3 → 4` on `Fin 5` (`DER-55` pentachoron): `sCoboundary2_matches_pent_d2` and
     `sCoboundary3_matches_pent_d3`;
   - Degree `2 → 3 → 4` mod-2 group bar cochains (`DER-206`): `intMod2Odd_sCoboundary`,
     `barCoboundary2_matches_z2_cob`, `barCoboundary3_zero_iff_z2_coherent`, and
     `xyz_bar3_cocycle_not_equivariant_coboundary`.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.SimplicialCochainComplexSlice

open OmegaCodex.Reasoning.WalkHolonomy (Graph)
open WitnessedDifference.GraphTallyCohomology (Cochain0 coboundary0)
open WitnessedDifference.CechContextCohomology (finXor)
open WitnessedDifference.HigherSimplicialCohomology
  (TetChain1 TetChain2 tet_coboundary_d1 bianchiCharge hollow_tet_monopole_nonexact_witness
   PentCochain2 PentCochain3 pent_d2 pent_d3)

/-! ## 1. Simplicial face deletion `deleteSlot` and commuting face identity -/

/-- Embed `Fin (k + 2)` into `Fin (k + 3)` by shifting up by `1`. -/
def liftUpper {k : Nat} (i : Fin (k + 2)) : Fin (k + 3) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Embed `Fin (k + 2)` into `Fin (k + 3)` preserving the index value. -/
def castLower {k : Nat} (j : Fin (k + 2)) : Fin (k + 3) :=
  ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

/-- Delete slot `i : Fin (k + 2)` from a `(k + 2)`-tuple `σ : Fin (k + 2) → V`. -/
def deleteSlot {V : Type} {k : Nat} (i : Fin (k + 2)) (σ : Fin (k + 2) → V) : Fin (k + 1) → V :=
  fun m =>
    if m.val < i.val then σ ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
    else σ ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩

/-- Simplicial face commutation law: for `j.val ≤ i.val`, deleting `i + 1` then `j` equals
deleting `j` then `i`. -/
theorem deleteSlot_comm {V : Type} {k : Nat} (j i : Fin (k + 2)) (hji : j.val ≤ i.val)
    (σ : Fin (k + 3) → V) :
    deleteSlot j (deleteSlot (liftUpper i) σ) = deleteSlot i (deleteSlot (castLower j) σ) := by
  funext m
  unfold deleteSlot liftUpper castLower
  dsimp only
  by_cases hmj : m.val < j.val
  · have hmi : m.val < i.val := Nat.lt_of_lt_of_le hmj hji
    have hmi1 : m.val < i.val + 1 := by omega
    rw [if_pos hmj, if_pos hmi, if_pos hmi1, if_pos hmj]
  · by_cases hmi : m.val < i.val
    · have hmi1 : m.val + 1 < i.val + 1 := by omega
      rw [if_neg hmj, if_pos hmi, if_pos hmi1, if_neg hmj]
    · have hmi1 : ¬ (m.val + 1 < i.val + 1) := by omega
      have hmj1 : ¬ (m.val + 1 < j.val) := by omega
      rw [if_neg hmj, if_neg hmi, if_neg hmi1, if_neg hmj1]

/-! ## 2. Degree-generic integer cochains `SCochain V k` and `d_{k+1} ∘ d_k = 0` -/

/-- Degree-`k` integer cochains on `(k + 1)`-tuples of vertices in `V`. -/
abbrev SCochain (V : Type) (k : Nat) : Type :=
  (Fin (k + 1) → V) → Int

/-- Alternating sign `(-1)^n` on `Nat`. -/
def altSign (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

theorem altSign_succ (n : Nat) : altSign (n + 1) = - altSign n := by
  unfold altSign
  by_cases h : n % 2 = 0
  · have h1 : ¬ ((n + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]
    omega

/-- Integer sum over `Fin n` peeling slot `0`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun t : Fin n => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Int) :
    finSum f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun t : Fin n => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) :=
  rfl

theorem finSum_2 (f : Fin 2 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change f ⟨0, _⟩ + (f ⟨1, _⟩ + 0) = _
  omega

theorem finSum_3 (f : Fin 3 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  change f ⟨0, _⟩ + (f ⟨1, _⟩ + (f ⟨2, _⟩ + 0)) = _
  omega

theorem finSum_4 (f : Fin 4 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  change f ⟨0, _⟩ + (f ⟨1, _⟩ + (f ⟨2, _⟩ + (f ⟨3, _⟩ + 0))) = _
  omega

theorem finSum_5 (f : Fin 5 → Int) :
    finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  change f ⟨0, _⟩ + (f ⟨1, _⟩ + (f ⟨2, _⟩ + (f ⟨3, _⟩ + (f ⟨4, _⟩ + 0)))) = _
  omega

theorem finSum_zero : ∀ {n : Nat}, finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp only [finSum, finSum_zero]; omega

theorem finSum_add :
    ∀ {n : Nat} (a b : Fin n → Int),
      finSum (fun x => a x + b x) = finSum a + finSum b
  | 0, _, _ => by simp [finSum]
  | n + 1, a, b => by
      simp only [finSum, finSum_add]
      omega

theorem finSum_sub :
    ∀ {n : Nat} (a b : Fin n → Int),
      finSum (fun x => a x - b x) = finSum a - finSum b
  | 0, _, _ => by simp [finSum]
  | n + 1, a, b => by
      simp only [finSum, finSum_sub]
      omega

theorem finSum_mul_left (s : Int) :
    ∀ {n : Nat} (f : Fin n → Int),
      s * finSum f = finSum (fun x => s * f x)
  | 0, _ => by simp [finSum]
  | n + 1, f => by
      simp only [finSum, Int.mul_add, finSum_mul_left s]

/-- General triangular cancellation for double sums over `Fin (m + 1) × Fin m`. -/
theorem triangle_cancel :
    ∀ (m : Nat) (F : Fin (m + 1) → Fin m → Int),
      (∀ (j i : Fin m), j.val ≤ i.val →
        F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j + F ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ i = 0) →
      finSum (fun p : Fin (m + 1) => finSum (fun q : Fin m => F p q)) = 0
  | 0, _, _ => rfl
  | m + 1, F, hpair => by
      rw [finSum_succ]
      have hsplit :
          (fun p' : Fin (m + 1) =>
            finSum (fun q : Fin (m + 1) => F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ q)) =
          (fun p' : Fin (m + 1) =>
            F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩ +
              finSum (fun q' : Fin m =>
                F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ ⟨q'.val + 1, Nat.succ_lt_succ q'.isLt⟩)) :=
        funext fun p' => rfl
      rw [hsplit, finSum_add]
      have hhead :
          finSum (fun q : Fin (m + 1) => F ⟨0, Nat.zero_lt_succ (m + 1)⟩ q) +
            finSum (fun p' : Fin (m + 1) => F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩) = 0 := by
        rw [← finSum_add]
        have hz :
            (fun i : Fin (m + 1) =>
              F ⟨0, Nat.zero_lt_succ (m + 1)⟩ i +
                F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ m⟩) =
              (fun _ => 0) := by
          funext i
          have hp := hpair ⟨0, Nat.zero_lt_succ m⟩ i (Nat.zero_le i.val)
          dsimp only at hp
          omega
        rw [hz]
        exact finSum_zero
      have htail :
          finSum (fun p' : Fin (m + 1) =>
            finSum (fun q' : Fin m =>
              F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ ⟨q'.val + 1, Nat.succ_lt_succ q'.isLt⟩)) = 0 := by
        refine triangle_cancel m
          (fun p' q' => F ⟨p'.val + 1, Nat.succ_lt_succ p'.isLt⟩ ⟨q'.val + 1, Nat.succ_lt_succ q'.isLt⟩) ?_
        intro j' i' hle
        exact hpair ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩
          (Nat.succ_le_succ hle)
      omega

/-- Alternating simplicial coboundary `d_k : SCochain V k → SCochain V (k + 1)`. -/
def sCoboundary {V : Type} (k : Nat) (c : SCochain V k) : SCochain V (k + 1) :=
  fun σ => finSum (fun i : Fin (k + 2) => altSign i.val * c (deleteSlot i σ))

theorem sign_pair_cancel (a b v : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (-a) * (b * v) + b * (a * v) = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

theorem altSign_pm1 (n : Nat) : altSign n = 1 ∨ altSign n = -1 := by
  unfold altSign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Degree-generic cochain complex identity `d_{k+1} ∘ d_k = 0` for **all** `k : Nat`. -/
theorem sCoboundary_comp_zero {V : Type} (k : Nat) (c : SCochain V k)
    (σ : Fin (k + 3) → V) :
    sCoboundary (k + 1) (sCoboundary k c) σ = 0 := by
  unfold sCoboundary
  have hpush :
      (fun p : Fin (k + 3) =>
        altSign p.val * finSum (fun q : Fin (k + 2) => altSign q.val * c (deleteSlot q (deleteSlot p σ)))) =
      (fun p : Fin (k + 3) =>
        finSum (fun q : Fin (k + 2) =>
          altSign p.val * (altSign q.val * c (deleteSlot q (deleteSlot p σ))))) :=
    funext fun p => finSum_mul_left (altSign p.val) _
  rw [hpush]
  refine triangle_cancel (k + 2)
    (fun p q => altSign p.val * (altSign q.val * c (deleteSlot q (deleteSlot p σ)))) ?_
  intro j i hji
  dsimp only
  have hcomm : deleteSlot j (deleteSlot ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ σ) =
      deleteSlot i (deleteSlot ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ σ) :=
    deleteSlot_comm j i hji σ
  rw [hcomm, altSign_succ i.val]
  exact sign_pair_cancel (altSign i.val) (altSign j.val) _ (altSign_pm1 i.val) (altSign_pm1 j.val)

/-- Degree-`k` cocycle predicate `d_k c = 0`. -/
def IsSCocycle {V : Type} (k : Nat) (c : SCochain V k) : Prop :=
  ∀ σ : Fin (k + 2) → V, sCoboundary k c σ = 0

/-- Degree-`(k + 1)` coboundary predicate `c ∈ im(d_k)`. -/
def IsSCoboundary {V : Type} (k : Nat) (c : SCochain V (k + 1)) : Prop :=
  ∃ b : SCochain V k, sCoboundary k b = c

theorem sCoboundary_is_cocycle {V : Type} (k : Nat) (b : SCochain V k) :
    IsSCocycle (k + 1) (sCoboundary k b) :=
  sCoboundary_comp_zero k b

/-! ## 3. Rooted cone homotopy and exactness for all `k : Nat` (`k >= 5` slice of `IMG-01`) -/

/-- Prepend a base vertex `r : V` at slot `0` of `τ : Fin (k + 1) → V`. -/
def prependVertex {V : Type} (r : V) {k : Nat} (τ : Fin (k + 1) → V) : Fin (k + 2) → V
  | ⟨0, _⟩ => r
  | ⟨m + 1, hm⟩ => τ ⟨m, Nat.lt_of_succ_lt_succ hm⟩

theorem deleteSlot_zero_prependVertex {V : Type} (r : V) {k : Nat} (τ : Fin (k + 1) → V) :
    deleteSlot ⟨0, Nat.zero_lt_succ (k + 1)⟩ (prependVertex r τ) = τ := by
  funext m
  unfold deleteSlot
  have hneg : ¬ (m.val < 0) := Nat.not_lt_zero m.val
  dsimp only
  rw [if_neg hneg]
  rfl

theorem deleteSlot_succ_prependVertex {V : Type} (r : V) {k : Nat}
    (j : Fin (k + 2)) (σ : Fin (k + 2) → V) :
    deleteSlot ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (prependVertex r σ) =
      prependVertex r (deleteSlot j σ) := by
  funext ⟨val, isLt⟩
  cases val with
  | zero =>
      unfold deleteSlot
      have hpos : 0 < j.val + 1 := Nat.zero_lt_succ j.val
      dsimp only
      rw [if_pos hpos]
      rfl
  | succ m =>
      unfold deleteSlot prependVertex
      dsimp only
      by_cases hlt : m < j.val
      · have hlt1 : m + 1 < j.val + 1 := Nat.succ_lt_succ hlt
        rw [if_pos hlt1, if_pos hlt]
      · have hlt1 : ¬ (m + 1 < j.val + 1) := by omega
        rw [if_neg hlt1, if_neg hlt]

/-- Rooted cone antiderivative operator `s_r : SCochain V (k + 1) → SCochain V k`. -/
def coneAntiderivative {V : Type} (r : V) {k : Nat} (c : SCochain V (k + 1)) : SCochain V k :=
  fun τ => c (prependVertex r τ)

/-- Cochain cone homotopy identity `d_k (s_r c) + s_r (d_{k+1} c) = c` for all `k : Nat`. -/
theorem sCoboundary_cone_homotopy {V : Type} (r : V) (k : Nat)
    (c : SCochain V (k + 1)) (σ : Fin (k + 2) → V) :
    sCoboundary k (coneAntiderivative r c) σ +
      coneAntiderivative r (sCoboundary (k + 1) c) σ = c σ := by
  have hrhs :
      coneAntiderivative r (sCoboundary (k + 1) c) σ =
        c σ - sCoboundary k (coneAntiderivative r c) σ := by
    change finSum (fun i : Fin (k + 3) => altSign i.val * c (deleteSlot i (prependVertex r σ))) =
      c σ - finSum (fun t : Fin (k + 2) => altSign t.val * c (prependVertex r (deleteSlot t σ)))
    rw [finSum_succ]
    dsimp only
    rw [deleteSlot_zero_prependVertex]
    have ha0 : altSign 0 = 1 := rfl
    rw [ha0, Int.one_mul]
    have htail :
        (fun t : Fin (k + 2) =>
          altSign (t.val + 1) * c (deleteSlot ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ (prependVertex r σ))) =
        (fun t : Fin (k + 2) =>
          0 - altSign t.val * c (prependVertex r (deleteSlot t σ))) := by
      funext t
      rw [deleteSlot_succ_prependVertex, altSign_succ t.val, Int.neg_mul]
      omega
    rw [htail, finSum_sub, finSum_zero]
    omega
  omega

/-- Full-complex exactness (`ker d_{k+1} = im d_k`) around any inhabited vertex `r : V` for all `k : Nat`. -/
theorem full_simplex_cocycle_exact_iff {V : Type} (r : V) (k : Nat)
    (c : SCochain V (k + 1)) :
    IsSCocycle (k + 1) c ↔ IsSCoboundary k c := by
  constructor
  · intro hcoc
    refine ⟨coneAntiderivative r c, funext fun σ => ?_⟩
    have hh := sCoboundary_cone_homotopy r k c σ
    have hz : coneAntiderivative r (sCoboundary (k + 1) c) σ = 0 := hcoc (prependVertex r σ)
    omega
  · rintro ⟨b, rfl⟩
    exact sCoboundary_is_cocycle k b

/-- Explicit degree `k = 5` (`6`-simplices / `7`-tuples on `Fin 7`) slice check toward `IMG-01`. -/
theorem degree5_cochain_slice_exact_iff (c : SCochain (Fin 7) 6) :
    (∀ τ : Fin 8 → Fin 7, sCoboundary 6 (sCoboundary 5 (coneAntiderivative 0 c)) τ = 0) ∧
    (IsSCocycle 6 c ↔ IsSCoboundary 5 c) :=
  ⟨sCoboundary_comp_zero 5 (coneAntiderivative 0 c),
   full_simplex_cocycle_exact_iff (0 : Fin 7) 5 c⟩

/-! ## 4. Explicit adapters to `DER-13003`, `DER-55`, and `DER-206` -/

/-- Explicit small-degree tuple constructors. -/
def sim0 {V : Type} (a : V) : Fin 1 → V :=
  fun _ => a

def sim1 {V : Type} (a b : V) : Fin 2 → V
  | ⟨0, _⟩ => a
  | _ => b

def sim2 {V : Type} (a b c : V) : Fin 3 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | _ => c

def sim3 {V : Type} (a b c d : V) : Fin 4 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | _ => d

def sim4 {V : Type} (a b c d e : V) : Fin 5 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | _ => e

theorem deleteSlot_sim1_0 {V : Type} (a b : V) :
    deleteSlot ⟨0, by decide⟩ (sim1 a b) = sim0 b :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | q + 1 => False.elim (by omega)

theorem deleteSlot_sim1_1 {V : Type} (a b : V) :
    deleteSlot ⟨1, by decide⟩ (sim1 a b) = sim0 a :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | q + 1 => False.elim (by omega)

theorem deleteSlot_sim2_0 {V : Type} (a b c : V) :
    deleteSlot ⟨0, by decide⟩ (sim2 a b c) = sim1 b c :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | q + 2 => False.elim (by omega)

theorem deleteSlot_sim2_1 {V : Type} (a b c : V) :
    deleteSlot ⟨1, by decide⟩ (sim2 a b c) = sim1 a c :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | q + 2 => False.elim (by omega)

theorem deleteSlot_sim2_2 {V : Type} (a b c : V) :
    deleteSlot ⟨2, by decide⟩ (sim2 a b c) = sim1 a b :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | q + 2 => False.elim (by omega)

theorem deleteSlot_sim3_0 {V : Type} (a b c d : V) :
    deleteSlot ⟨0, by decide⟩ (sim3 a b c d) = sim2 b c d :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | q + 3 => False.elim (by omega)

theorem deleteSlot_sim3_1 {V : Type} (a b c d : V) :
    deleteSlot ⟨1, by decide⟩ (sim3 a b c d) = sim2 a c d :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | q + 3 => False.elim (by omega)

theorem deleteSlot_sim3_2 {V : Type} (a b c d : V) :
    deleteSlot ⟨2, by decide⟩ (sim3 a b c d) = sim2 a b d :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | q + 3 => False.elim (by omega)

theorem deleteSlot_sim3_3 {V : Type} (a b c d : V) :
    deleteSlot ⟨3, by decide⟩ (sim3 a b c d) = sim2 a b c :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | q + 3 => False.elim (by omega)

theorem deleteSlot_sim4_0 {V : Type} (a b c d e : V) :
    deleteSlot ⟨0, by decide⟩ (sim4 a b c d e) = sim3 b c d e :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | q + 4 => False.elim (by omega)

theorem deleteSlot_sim4_1 {V : Type} (a b c d e : V) :
    deleteSlot ⟨1, by decide⟩ (sim4 a b c d e) = sim3 a c d e :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | q + 4 => False.elim (by omega)

theorem deleteSlot_sim4_2 {V : Type} (a b c d e : V) :
    deleteSlot ⟨2, by decide⟩ (sim4 a b c d e) = sim3 a b d e :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | q + 4 => False.elim (by omega)

theorem deleteSlot_sim4_3 {V : Type} (a b c d e : V) :
    deleteSlot ⟨3, by decide⟩ (sim4 a b c d e) = sim3 a b c e :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | q + 4 => False.elim (by omega)

theorem deleteSlot_sim4_4 {V : Type} (a b c d e : V) :
    deleteSlot ⟨4, by decide⟩ (sim4 a b c d e) = sim3 a b c d :=
  funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | q + 4 => False.elim (by omega)

/-- Embed a graph 0-cochain `φ : Cochain0 n` into `SCochain (Fin n) 0`. -/
def sCochain0OfGraph {n : Nat} (φ : Cochain0 n) : SCochain (Fin n) 0 :=
  fun σ => φ (σ ⟨0, Nat.zero_lt_one⟩)

/-- 1-simplex `(src e, tgt e)` associated to link `e` of `G : Graph n m`. -/
def linkSimplex {n m : Nat} (G : Graph n m) (e : Fin m) : Fin 2 → Fin n :=
  sim1 (G.src e) (G.tgt e)

/-- Degree `0 → 1` adapter (`DER-13003` / `DER-14500`): `sCoboundary 0` evaluated on `linkSimplex G e`
recovers `coboundary0 G φ e = φ (G.tgt e) - φ (G.src e)`. -/
theorem sCoboundary0_matches_graph_d0 {n m : Nat} (G : Graph n m)
    (φ : Cochain0 n) (e : Fin m) :
    sCoboundary 0 (sCochain0OfGraph φ) (linkSimplex G e) = coboundary0 G φ e := by
  unfold sCoboundary linkSimplex coboundary0
  rw [finSum_2]
  dsimp only
  rw [deleteSlot_sim1_0, deleteSlot_sim1_1]
  have hs0 : altSign 0 = 1 := rfl
  have hs1 : altSign 1 = -1 := rfl
  rw [hs0, hs1]
  unfold sCochain0OfGraph sim0
  omega

/-- Extract `TetChain1` on `Fin 4` from `SCochain (Fin 4) 1`. -/
def tet1OfSCochain (c : SCochain (Fin 4) 1) : TetChain1 :=
  ⟨c (sim1 0 1), c (sim1 0 2), c (sim1 0 3), c (sim1 1 2), c (sim1 1 3), c (sim1 2 3)⟩

/-- Extract `TetChain2` on `Fin 4` from `SCochain (Fin 4) 2`. -/
def tet2OfSCochain (F : SCochain (Fin 4) 2) : TetChain2 :=
  ⟨F (sim2 0 1 2), F (sim2 0 1 3), F (sim2 0 2 3), F (sim2 1 2 3)⟩

theorem sCoboundary_1_sim2 {V : Type} (c : SCochain V 1) (a b d : V) :
    sCoboundary 1 c (sim2 a b d) = c (sim1 a b) + c (sim1 b d) - c (sim1 a d) := by
  have hs0 : altSign 0 = 1 := rfl
  have hs1 : altSign 1 = -1 := rfl
  have hs2 : altSign 2 = 1 := rfl
  unfold sCoboundary
  rw [finSum_3]
  dsimp only
  rw [deleteSlot_sim2_0, deleteSlot_sim2_1, deleteSlot_sim2_2, hs0, hs1, hs2]
  omega

theorem sCoboundary_2_sim3 {V : Type} (F : SCochain V 2) (a b c d : V) :
    sCoboundary 2 F (sim3 a b c d) =
      F (sim2 b c d) - F (sim2 a c d) + F (sim2 a b d) - F (sim2 a b c) := by
  have hs0 : altSign 0 = 1 := rfl
  have hs1 : altSign 1 = -1 := rfl
  have hs2 : altSign 2 = 1 := rfl
  have hs3 : altSign 3 = -1 := rfl
  unfold sCoboundary
  rw [finSum_4]
  dsimp only
  rw [deleteSlot_sim3_0, deleteSlot_sim3_1, deleteSlot_sim3_2, deleteSlot_sim3_3,
      hs0, hs1, hs2, hs3]
  omega

/-- Degree `1 → 2` adapter (`DER-55`): `sCoboundary 1` on `Fin 4` recovers `tet_coboundary_d1`. -/
theorem sCoboundary1_matches_tet_d1 (c : SCochain (Fin 4) 1) :
    tet2OfSCochain (sCoboundary 1 c) = tet_coboundary_d1 (tet1OfSCochain c) := by
  apply HigherSimplicialCohomology.tet_chain2_ext <;>
    simp only [tet2OfSCochain, tet_coboundary_d1, tet1OfSCochain, sCoboundary_1_sim2]

/-- Degree `2 → 3` Bianchi adapter (`DER-55`): `sCoboundary 2 F (sim3 0 1 2 3)` equals
`- bianchiCharge (tet2OfSCochain F)`. -/
theorem sCoboundary2_tet_eq_neg_bianchiCharge (F : SCochain (Fin 4) 2) :
    sCoboundary 2 F (sim3 0 1 2 3) = - bianchiCharge (tet2OfSCochain F) := by
  rw [sCoboundary_2_sim3]
  unfold bianchiCharge tet2OfSCochain
  dsimp only
  omega

/-- Hollow-tetrahedron monopole obstruction (`DER-55` in `SCochain`): no `c : SCochain (Fin 4) 1`
has `sCoboundary 1 c` realizing the monopole 2-cochain `⟨1, 0, 0, 0⟩` on `∂Δ³`. -/
theorem hollow_tet_monopole_not_sCoboundary1 :
    ¬ ∃ c : SCochain (Fin 4) 1, tet2OfSCochain (sCoboundary 1 c) = ⟨1, 0, 0, 0⟩ := by
  rintro ⟨c, hc⟩
  rw [sCoboundary1_matches_tet_d1 c] at hc
  exact hollow_tet_monopole_nonexact_witness.2 ⟨tet1OfSCochain c, hc⟩

/-- Extract `PentCochain2` on `Fin 5` from `SCochain (Fin 5) 2`. -/
def pent2OfSCochain (F : SCochain (Fin 5) 2) : PentCochain2 where
  f012 := F (sim2 0 1 2)
  f013 := F (sim2 0 1 3)
  f014 := F (sim2 0 1 4)
  f023 := F (sim2 0 2 3)
  f024 := F (sim2 0 2 4)
  f034 := F (sim2 0 3 4)
  f123 := F (sim2 1 2 3)
  f124 := F (sim2 1 2 4)
  f134 := F (sim2 1 3 4)
  f234 := F (sim2 2 3 4)

/-- Extract `PentCochain3` on `Fin 5` from `SCochain (Fin 5) 3`. -/
def pent3OfSCochain (G : SCochain (Fin 5) 3) : PentCochain3 where
  t0123 := G (sim3 0 1 2 3)
  t0124 := G (sim3 0 1 2 4)
  t0134 := G (sim3 0 1 3 4)
  t0234 := G (sim3 0 2 3 4)
  t1234 := G (sim3 1 2 3 4)

/-- Degree `2 → 3` pentachoron adapter (`DER-55`): `sCoboundary 2` recovers `pent_d2`. -/
theorem sCoboundary2_matches_pent_d2 (F : SCochain (Fin 5) 2) :
    pent3OfSCochain (sCoboundary 2 F) = pent_d2 (pent2OfSCochain F) := by
  apply HigherSimplicialCohomology.pent_cochain3_ext <;>
    simp only [pent3OfSCochain, pent_d2, pent2OfSCochain, sCoboundary_2_sim3]

/-- Degree `3 → 4` pentachoron adapter (`DER-55`): `sCoboundary 3` on `(0, 1, 2, 3, 4)` recovers `pent_d3`. -/
theorem sCoboundary3_matches_pent_d3 (G : SCochain (Fin 5) 3) :
    sCoboundary 3 G (sim4 0 1 2 3 4) = pent_d3 (pent3OfSCochain G) := by
  have hs0 : altSign 0 = 1 := rfl
  have hs1 : altSign 1 = -1 := rfl
  have hs2 : altSign 2 = 1 := rfl
  have hs3 : altSign 3 = -1 := rfl
  have hs4 : altSign 4 = 1 := rfl
  unfold sCoboundary pent_d3 pent3OfSCochain
  rw [finSum_5]
  dsimp only
  rw [deleteSlot_sim4_0, deleteSlot_sim4_1, deleteSlot_sim4_2, deleteSlot_sim4_3, deleteSlot_sim4_4,
      hs0, hs1, hs2, hs3, hs4]
  omega

/-! ## 5. Mod-2 simplicial cochains and `DER-206` (`Z2Associator`) bar adapter -/

theorem finXor_4 (f : Fin 4 → Bool) :
    finXor f = (f ⟨0, by decide⟩ ^^ (f ⟨1, by decide⟩ ^^ (f ⟨2, by decide⟩ ^^ f ⟨3, by decide⟩))) := by
  change (f ⟨0, _⟩ ^^ (f ⟨1, _⟩ ^^ (f ⟨2, _⟩ ^^ (f ⟨3, _⟩ ^^ false)))) = _
  cases f ⟨3, by decide⟩ <;> rfl

theorem finXor_5 (f : Fin 5 → Bool) :
    finXor f = (f ⟨0, by decide⟩ ^^ (f ⟨1, by decide⟩ ^^ (f ⟨2, by decide⟩ ^^ (f ⟨3, by decide⟩ ^^ f ⟨4, by decide⟩)))) := by
  change (f ⟨0, _⟩ ^^ (f ⟨1, _⟩ ^^ (f ⟨2, _⟩ ^^ (f ⟨3, _⟩ ^^ (f ⟨4, _⟩ ^^ false))))) = _
  cases f ⟨4, by decide⟩ <;> rfl

/-- Mod-2 simplicial `k`-cochains (`Bool` with `xor`). -/
abbrev SCochainMod2 (V : Type) (k : Nat) : Type :=
  (Fin (k + 1) → V) → Bool

/-- Mod-2 simplicial coboundary `d_k mod 2` summing `c (deleteSlot i σ)` via `finXor`. -/
def sCoboundaryMod2 {V : Type} (k : Nat) (c : SCochainMod2 V k) : SCochainMod2 V (k + 1) :=
  fun σ => finXor (fun i : Fin (k + 2) => c (deleteSlot i σ))

/-- Odd-parity projection `Int → Bool` (`z % 2 != 0`). -/
def intMod2Odd (z : Int) : Bool :=
  z % 2 != 0

/-- Lift a `Bool` cochain to `{0, 1} ⊆ Int`. -/
def liftMod2Cochain {V : Type} {k : Nat} (c : SCochainMod2 V k) : SCochain V k :=
  fun σ => cond (c σ) 1 0

theorem intMod2Odd_add (a b : Int) :
    intMod2Odd (a + b) = (intMod2Odd a ^^ intMod2Odd b) := by
  unfold intMod2Odd
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hb1 : b % 2 = 1 := by omega
    have hab : (a + b) % 2 = 1 := by omega
    simp [ha, hb1, hab]
  · have ha1 : a % 2 = 1 := by omega
    have hab : (a + b) % 2 = 1 := by omega
    simp [ha1, hb, hab]
  · have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    have hab : (a + b) % 2 = 0 := by omega
    simp [ha1, hb1, hab]

theorem intMod2Odd_altSign_cond (n : Nat) (b : Bool) :
    intMod2Odd (altSign n * cond b 1 0) = b := by
  rcases altSign_pm1 n with hs | hs <;> rw [hs] <;> cases b <;> decide

theorem intMod2Odd_finSum :
    ∀ {m : Nat} (g : Fin m → Bool) (sgnFn : Fin m → Nat),
      intMod2Odd (finSum (fun i : Fin m => altSign (sgnFn i) * cond (g i) 1 0)) = finXor g
  | 0, _, _ => rfl
  | m + 1, g, sgnFn => by
      simp only [finSum, finXor, intMod2Odd_add, intMod2Odd_altSign_cond]
      rw [intMod2Odd_finSum
        (fun t : Fin m => g ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)
        (fun t : Fin m => sgnFn ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)]

/-- Reducing integer `sCoboundary k` modulo `2` recovers `sCoboundaryMod2 k`. -/
theorem intMod2Odd_sCoboundary {V : Type} (k : Nat) (c : SCochainMod2 V k)
    (σ : Fin (k + 2) → V) :
    intMod2Odd (sCoboundary k (liftMod2Cochain c) σ) = sCoboundaryMod2 k c σ := by
  unfold sCoboundary sCoboundaryMod2 liftMod2Cochain
  exact intMod2Odd_finSum (fun i => c (deleteSlot i σ)) (fun i => i.val)

theorem intMod2Odd_finSum_plain :
    ∀ {m : Nat} (f : Fin m → Int),
      finXor (fun i => intMod2Odd (f i)) = intMod2Odd (finSum f)
  | 0, _ => rfl
  | m + 1, f => by
      simp only [finXor, finSum, intMod2Odd_add]
      rw [intMod2Odd_finSum_plain (fun t : Fin m => f ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)]

theorem intMod2Odd_altSign_mul (n : Nat) (z : Int) :
    intMod2Odd z = intMod2Odd (altSign n * z) := by
  rcases altSign_pm1 n with hs | hs
  · rw [hs, Int.one_mul]
  · rw [hs]
    unfold intMod2Odd
    have hneg : (-1 : Int) * z = -z := by omega
    rw [hneg]
    by_cases hz : z % 2 = 0
    · have hn : (-z) % 2 = 0 := by omega
      simp [hz, hn]
    · have hz1 : z % 2 = 1 := by omega
      have hn1 : (-z) % 2 = 1 := by omega
      simp [hz1, hn1]

/-- `d_{k+1} ∘ d_k = 0 (mod 2)` for all `k : Nat`, inherited from integer `sCoboundary_comp_zero`. -/
theorem sCoboundaryMod2_comp_zero {V : Type} (k : Nat) (c : SCochainMod2 V k)
    (σ : Fin (k + 3) → V) :
    sCoboundaryMod2 (k + 1) (sCoboundaryMod2 k c) σ = false := by
  have hcongr :
      (fun i : Fin (k + 3) => sCoboundaryMod2 k c (deleteSlot i σ)) =
      (fun i : Fin (k + 3) => intMod2Odd (altSign i.val * sCoboundary k (liftMod2Cochain c) (deleteSlot i σ))) :=
    funext fun i => (intMod2Odd_sCoboundary k c (deleteSlot i σ)).symm.trans
      (intMod2Odd_altSign_mul i.val _)
  change finXor (fun i : Fin (k + 3) => sCoboundaryMod2 k c (deleteSlot i σ)) = false
  rw [hcongr, intMod2Odd_finSum_plain]
  change intMod2Odd (sCoboundary (k + 1) (sCoboundary k (liftMod2Cochain c)) σ) = false
  rw [sCoboundary_comp_zero]
  rfl

theorem sim3_at0 {V : Type} (a b c d : V) : sim3 a b c d 0 = a := rfl
theorem sim3_at1 {V : Type} (a b c d : V) : sim3 a b c d 1 = b := rfl
theorem sim3_at2 {V : Type} (a b c d : V) : sim3 a b c d 2 = c := rfl
theorem sim3_at3 {V : Type} (a b c d : V) : sim3 a b c d 3 = d := rfl

/-- Homogeneous `Z/2`-invariant 2-cochain associated to `b : Z2Associator.T2`. -/
def homogBar2 (b : Z2Associator.T2) : SCochainMod2 Bool 2 :=
  fun σ => b (σ 0 ^^ σ 1) (σ 1 ^^ σ 2)

/-- Homogeneous `Z/2`-invariant 3-cochain associated to `a : Z2Associator.T3`. -/
def homogBar3 (a : Z2Associator.T3) : SCochainMod2 Bool 3 :=
  fun σ => a (σ 0 ^^ σ 1) (σ 1 ^^ σ 2) (σ 2 ^^ σ 3)

/-- Inhomogeneous-to-homogeneous 3-simplex `(0, x, x+y, x+y+z)`. -/
def barSimplex3 (x y z : Bool) : Fin 4 → Bool :=
  sim3 false x (x ^^ y) ((x ^^ y) ^^ z)

/-- Inhomogeneous-to-homogeneous 4-simplex `(0, w, w+x, w+x+y, w+x+y+z)`. -/
def barSimplex4 (w x y z : Bool) : Fin 5 → Bool :=
  sim4 false w (w ^^ x) ((w ^^ x) ^^ y) (((w ^^ x) ^^ y) ^^ z)

/-- Degree `2 → 3` group bar adapter (`DER-206`): `sCoboundaryMod2 2 (homogBar2 b)` on
`barSimplex3 x y z` recovers `Z2Associator.cob b x y z`. -/
theorem barCoboundary2_matches_z2_cob (b : Z2Associator.T2) (x y z : Bool) :
    sCoboundaryMod2 2 (homogBar2 b) (barSimplex3 x y z) = Z2Associator.cob b x y z := by
  unfold sCoboundaryMod2 barSimplex3
  rw [finXor_4]
  rw [deleteSlot_sim3_0, deleteSlot_sim3_1, deleteSlot_sim3_2, deleteSlot_sim3_3]
  unfold homogBar2 Z2Associator.cob sim2
  rw [Z2Associator.t2_eta b]
  generalize b false false = p
  generalize b false true = q
  generalize b true false = r
  generalize b true true = s
  cases x <;> cases y <;> cases z <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-- Degree `3 → 4` group bar adapter (`DER-206`): `homogBar3 a` is a mod-2 simplicial 3-cocycle on
`Bool` iff `a` satisfies the five-term coherence `Z2Associator.Coherent a`. -/
theorem barCoboundary3_zero_iff_z2_coherent (a : Z2Associator.T3) :
    (∀ σ : Fin 5 → Bool, sCoboundaryMod2 3 (homogBar3 a) σ = false) ↔
      Z2Associator.Coherent a := by
  constructor
  · intro hcoc w x y z
    have h4 := hcoc (barSimplex4 w x y z)
    unfold sCoboundaryMod2 barSimplex4 at h4
    rw [finXor_5] at h4
    rw [deleteSlot_sim4_0, deleteSlot_sim4_1, deleteSlot_sim4_2,
        deleteSlot_sim4_3, deleteSlot_sim4_4] at h4
    simp only [homogBar3, sim3_at0, sim3_at1, sim3_at2, sim3_at3] at h4
    unfold Z2Associator.CoherentAt
    rw [Z2Associator.t3_eta a] at h4 ⊢
    generalize a false false false = v0 at h4 ⊢
    generalize a false false true = v1 at h4 ⊢
    generalize a false true false = v2 at h4 ⊢
    generalize a false true true = v3 at h4 ⊢
    generalize a true false false = v4 at h4 ⊢
    generalize a true false true = v5 at h4 ⊢
    generalize a true true false = v6 at h4 ⊢
    generalize a true true true = v7 at h4 ⊢
    revert h4
    revert w x y z v0 v1 v2 v3 v4 v5 v6 v7
    decide
  · intro hcoh σ
    have hw := hcoh (σ 0 ^^ σ 1) (σ 1 ^^ σ 2) (σ 2 ^^ σ 3) (σ 3 ^^ σ 4)
    unfold Z2Associator.CoherentAt at hw
    unfold sCoboundaryMod2
    rw [finXor_5]
    have h4eq : σ = sim4 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) :=
      funext fun ⟨v, h⟩ => match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | q + 5 => False.elim (by omega)
    rw [h4eq, deleteSlot_sim4_0, deleteSlot_sim4_1, deleteSlot_sim4_2,
        deleteSlot_sim4_3, deleteSlot_sim4_4]
    simp only [homogBar3, sim3_at0, sim3_at1, sim3_at2, sim3_at3]
    have hstep02 : (σ 0 ^^ σ 2) = ((σ 0 ^^ σ 1) ^^ (σ 1 ^^ σ 2)) := by
      cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> rfl
    have hstep13 : (σ 1 ^^ σ 3) = ((σ 1 ^^ σ 2) ^^ (σ 2 ^^ σ 3)) := by
      cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> rfl
    have hstep24 : (σ 2 ^^ σ 4) = ((σ 2 ^^ σ 3) ^^ (σ 3 ^^ σ 4)) := by
      cases σ 2 <;> cases σ 3 <;> cases σ 4 <;> rfl
    rw [hstep02, hstep13, hstep24]
    generalize a (σ 1 ^^ σ 2) (σ 2 ^^ σ 3) (σ 3 ^^ σ 4) = t0 at hw ⊢
    generalize a ((σ 0 ^^ σ 1) ^^ (σ 1 ^^ σ 2)) (σ 2 ^^ σ 3) (σ 3 ^^ σ 4) = t1 at hw ⊢
    generalize a (σ 0 ^^ σ 1) ((σ 1 ^^ σ 2) ^^ (σ 2 ^^ σ 3)) (σ 3 ^^ σ 4) = t2 at hw ⊢
    generalize a (σ 0 ^^ σ 1) (σ 1 ^^ σ 2) ((σ 2 ^^ σ 3) ^^ (σ 3 ^^ σ 4)) = t3 at hw ⊢
    generalize a (σ 0 ^^ σ 1) (σ 1 ^^ σ 2) (σ 2 ^^ σ 3) = t4 at hw ⊢
    revert hw
    revert t0 t1 t2 t3 t4
    decide

/-- `Z2Associator.xyz` induces a mod-2 simplicial 3-cocycle on `Bool` that is not the coboundary of
any `Z/2`-equivariant 2-cochain `homogBar2 b` (`DER-206` in `SCochainMod2`). -/
theorem xyz_bar3_cocycle_not_equivariant_coboundary :
    (∀ σ : Fin 5 → Bool, sCoboundaryMod2 3 (homogBar3 Z2Associator.xyz) σ = false) ∧
    ¬ (∃ b : Z2Associator.T2, sCoboundaryMod2 2 (homogBar2 b) = homogBar3 Z2Associator.xyz) := by
  refine ⟨(barCoboundary3_zero_iff_z2_coherent Z2Associator.xyz).mpr Z2Associator.xyz_coherent, ?_⟩
  rintro ⟨b, hb⟩
  apply Z2Associator.xyz_not_coboundary
  refine ⟨b, fun x y z => ?_⟩
  have hval := congrFun hb (barSimplex3 x y z)
  rw [barCoboundary2_matches_z2_cob b x y z] at hval
  have hrhs : homogBar3 Z2Associator.xyz (barSimplex3 x y z) = Z2Associator.xyz x y z := by
    unfold homogBar3 barSimplex3 sim3
    cases x <;> cases y <;> cases z <;> rfl
  exact (hval.trans hrhs).symm

end WitnessedDifference.SimplicialCochainComplexSlice
