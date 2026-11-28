/-!
# Finite Horizon: Reversible Steps Whose Reports Lose Fibres (`DER-12800` & `DER-12802`)

Reconstructed standalone for Core Lean `4.33.0` (zero imports, zero `Mathlib`,
zero `Std`) from:
- `lean4/BlackHoles/ReportFibre.lean` (`DER-12800`, 18 theorems, lines 1-195)
- `lean4/BlackHoles/FibreSizeInvariance.lean` (`DER-12802` / `OWE-10800`,
  13 theorems, lines 1-170)
- `dag/derivations/12_black_holes/der_12800_report_fibre.md` (lines 1-73)
- `dag/derivations/12_black_holes/README.md` (lines 42-125)
- `dag/derivations/12_black_holes/evidence/lean_receipts/report_fibre_verification.json`
- `dag/derivations/12_black_holes/evidence/lean_receipts/fibre_size_invariance_verification.json`

at Git revisions `27f89173efe4a2d98ce0ec48a618f0800595de30` (source scan) and
`a32f21cbe0aaa85cac3c776878ae75093d5aef25` (`origin/main`).

Terms:
- A carrier `α` (and for fibre-size invariance, a duplicate-free complete
  enumeration `L : List α` with `L.Nodup` and `∀ x : α, x ∈ L`),
- A full-state step `U : Reversible α` with an explicitly supplied two-sided
  inverse (`back_step`, `step_back`),
- A report `r : α → β` (what the outside keeps) and read-back `g : β → α` with
  `g (r x) = x` for every `x`. A *horizon* in this module means only a report
  with no read-back (some report value whose fibre holds two distinct states).
- An inverse of `hadamard` as an integer matrix would require extending
  coefficients by `1/2`. Integer division gives a read-back on its image.

Scope boundary: finite constructive carrier models only; makes no claim about
astrophysical black holes, Hawking radiation, real-valued entropy, or Page curves.
AuthorityEffect: None.
-/

namespace GR002.HorizonReportFibre

universe u v

/-- A full-state step together with an explicitly supplied two-sided inverse. -/
structure Reversible (α : Type u) where
  step : α → α
  back : α → α
  back_step : ∀ x, back (step x) = x
  step_back : ∀ y, step (back y) = y

/-- `g` recovers every state from its report `r`. -/
def ReadsBack {α : Type u} {β : Type v} (r : α → β) (g : β → α) : Prop :=
  ∀ x, g (r x) = x

/-- Two states with one report are one state. -/
def Injective {α : Type u} {β : Type v} (r : α → β) : Prop :=
  ∀ x y, r x = r y → x = y

theorem readsBack_injective {α : Type u} {β : Type v} {r : α → β} {g : β → α}
    (h : ReadsBack r g) : Injective r := by
  intro x y hxy
  have hx := h x
  have hy := h y
  rw [hxy] at hx
  exact hx.symm.trans hy

theorem no_readBack_of_merge {α : Type u} {β : Type v} {r : α → β} {x y : α}
    (hr : r x = r y) (hne : x ≠ y) : ¬ ∃ g, ReadsBack r g := by
  intro ⟨g, hg⟩
  exact hne (readsBack_injective hg x y hr)

theorem reversible_injective {α : Type u} (U : Reversible α) : Injective U.step := by
  intro x y hxy
  have hx := U.back_step x
  have hy := U.back_step y
  rw [hxy] at hx
  exact hx.symm.trans hy

/-- A reversible step moves report loss along unchanged. -/
theorem readBack_after_step_iff {α : Type u} {β : Type v} (U : Reversible α) (r : α → β) :
    (∃ g, ReadsBack (fun x => r (U.step x)) g) ↔ (∃ g, ReadsBack r g) := by
  constructor
  · intro ⟨h, hh⟩
    refine ⟨fun b => U.step (h b), ?_⟩
    intro y
    have e := hh (U.back y)
    simp only [U.step_back] at e
    show U.step (h (r y)) = y
    rw [e, U.step_back]
  · intro ⟨g, hg⟩
    refine ⟨fun b => U.back (g b), ?_⟩
    intro x
    show U.back (g (r (U.step x))) = x
    rw [hg, U.back_step]

/-! ## Mass keeping does not give injectivity -/

/-- Total population of a two-place count vector. -/
def mass (v : Nat × Nat) : Nat := v.1 + v.2

/-- Population map of the matrix `[[1,1],[0,0]]`. -/
def merge (v : Nat × Nat) : Nat × Nat := (v.1 + v.2, 0)

theorem merge_keeps_mass (v : Nat × Nat) : mass (merge v) = mass v := by
  simp [mass, merge]

theorem merge_merges : merge (1, 0) = merge (0, 1) := rfl

theorem merge_not_injective : ¬ Injective merge := by
  intro h
  have := h (1, 0) (0, 1) rfl
  cases this

theorem mass_keeping_not_injective :
    ¬ ∀ f : Nat × Nat → Nat × Nat, (∀ v, mass (f v) = mass v) → Injective f := by
  intro h
  exact merge_not_injective (h merge merge_keeps_mass)

/-! ## A scaled inverse is not an inverse -/

/-- The integer map of `[[1,1],[1,-1]]`. -/
def hadamard (v : Int × Int) : Int × Int := (v.1 + v.2, v.1 - v.2)

theorem hadamard_twice (v : Int × Int) : hadamard (hadamard v) = (2 * v.1, 2 * v.2) := by
  obtain ⟨a, b⟩ := v
  simp only [hadamard, Prod.mk.injEq]
  constructor <;> omega

theorem hadamard_injective : Injective hadamard := by
  intro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [hadamard, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : a = c := by omega
  have e2 : b = d := by omega
  rw [e1, e2]

/-- An integer linear map on two coordinates, by its four entries. -/
def lin (w00 w01 w10 w11 : Int) (v : Int × Int) : Int × Int :=
  (w00 * v.1 + w01 * v.2, w10 * v.1 + w11 * v.2)

theorem hadamard_no_integer_linear_left_inverse :
    ¬ ∃ w00 w01 w10 w11 : Int, ∀ v, lin w00 w01 w10 w11 (hadamard v) = v := by
  intro ⟨w00, w01, w10, w11, h⟩
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  simp only [lin, hadamard, Prod.mk.injEq] at h1 h2
  omega

/-- Both numerators are even on reports in the image of the Hadamard map. -/
def hadamardReadBack (v : Int × Int) : Int × Int :=
  ((v.1 + v.2) / 2, (v.1 - v.2) / 2)

theorem hadamard_reads_back : ReadsBack hadamard hadamardReadBack := by
  intro ⟨a, b⟩
  simp only [hadamard, hadamardReadBack, Prod.mk.injEq]
  constructor <;> omega

/-! ## Fixture: inside bit, outside bit -/

/-- `(inside, outside)`; the step writes the inside bit into the outside bit by `xor`. -/
def tangle (s : Bool × Bool) : Bool × Bool := (s.1, xor s.2 s.1)

theorem tangle_tangle (s : Bool × Bool) : tangle (tangle s) = s := by
  obtain ⟨i, o⟩ := s
  cases i <;> cases o <;> rfl

def tangleRev : Reversible (Bool × Bool) where
  step := tangle
  back := tangle
  back_step := tangle_tangle
  step_back := tangle_tangle

/-- The outside keeps only the outside bit. -/
def outside (s : Bool × Bool) : Bool := s.2

theorem outside_after_tangle_merges :
    outside (tangle (false, false)) = outside (tangle (true, true)) := rfl

theorem outside_after_tangle_no_readBack :
    ¬ ∃ g, ReadsBack (fun s => outside (tangleRev.step s)) g :=
  no_readBack_of_merge outside_after_tangle_merges (by decide)

theorem outside_no_readBack : ¬ ∃ g, ReadsBack outside g :=
  fun h => outside_after_tangle_no_readBack ((readBack_after_step_iff tangleRev outside).mpr h)

def allStates : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem allStates_complete (s : Bool × Bool) : s ∈ allStates := by
  obtain ⟨i, o⟩ := s
  cases i <;> cases o <;> decide

/-- Number of states the outside report sends to `b`. -/
def fibreCount (r : Bool × Bool → Bool) (b : Bool) : Nat :=
  (allStates.filter (fun s => r s == b)).length

theorem fibres_after_tangle :
    fibreCount (fun s => outside (tangle s)) false = 2 ∧
    fibreCount (fun s => outside (tangle s)) true = 2 := by decide

/-- With the inside bit added to the report, the state is read back. -/
theorem full_report_readBack :
    ReadsBack (fun s => ((tangle s).1, outside (tangle s))) (fun p => tangle p) := by
  intro ⟨i, o⟩
  cases i <;> cases o <;> rfl

/-! ## Finite-carrier fibre-size invariance (`DER-12802` / `OWE-10800`) -/

/-- Reversing the roles of `step` and `back` gives the inverse `Reversible` step. -/
def reversibleSymm {α : Type u} (U : Reversible α) : Reversible α where
  step := U.back
  back := U.step
  back_step := U.step_back
  step_back := U.back_step

/-- Any membership witness in a list splits the list around that occurrence. -/
theorem mem_split {α : Type u} {x : α} : ∀ {L : List α}, x ∈ L →
    ∃ A B : List α, L = A ++ x :: B
  | [], h => nomatch h
  | _ :: ys, .head _ => ⟨[], ys, rfl⟩
  | y :: _, .tail _ hm =>
    let ⟨A, B, hAB⟩ := mem_split hm
    ⟨y :: A, B, by rw [hAB]; rfl⟩

theorem mem_append_of_mem_cons_ne {α : Type u} {y x : α} (hne : y ≠ x) :
    ∀ {A B : List α}, y ∈ A ++ x :: B → y ∈ A ++ B
  | [], B, h => by
    cases h with
    | head _ => exact absurd rfl hne
    | tail _ hm => exact hm
  | z :: A, B, h => by
    cases h with
    | head _ => exact .head _
    | tail _ hm => exact .tail z (mem_append_of_mem_cons_ne hne hm)

theorem length_append_cons {α : Type u} (A : List α) (x : α) (B : List α) :
    (A ++ x :: B).length = (A ++ B).length + 1 := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append, List.length_cons, ih]

/-- A duplicate-free list contained in `L2` is no longer than `L2`. -/
theorem nodup_sub_length_le {α : Type u} :
    ∀ (L1 L2 : List α), L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    obtain ⟨A, B, rfl⟩ := mem_split (hsub x (.head xs))
    have hxs_sub : ∀ y ∈ xs, y ∈ A ++ B := by
      intro y hy
      have hne : y ≠ x := fun e => hx_not (e ▸ hy)
      exact mem_append_of_mem_cons_ne hne (hsub y (.tail x hy))
    have ih := nodup_sub_length_le xs (A ++ B) hxs_nd hxs_sub
    rw [List.length_cons, length_append_cons]
    exact Nat.succ_le_succ ih

theorem nodup_filter {α : Type u} (P : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter P).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    rw [List.filter_cons]
    cases hP : P x
    · exact nodup_filter P hxs_nd
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_filter P hxs_nd⟩
      intro hm
      exact hx_not ((List.mem_filter.mp hm).1)

theorem nodup_map_of_injective {α : Type u} {β : Type v} {f : α → β} (hf : Injective f) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not, hxs_nd⟩ := hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_injective hf hxs_nd⟩
    rintro ⟨y, hy, hfy⟩
    exact hx_not (hf y x hfy ▸ hy)

theorem reversible_pred_count_le {α : Type u} (U : Reversible α) (L : List α)
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) (P : α → Bool) :
    (L.filter (fun s => P (U.step s))).length ≤ (L.filter P).length := by
  let L1 := (L.filter (fun s => P (U.step s))).map U.step
  have hlen : L1.length = (L.filter (fun s => P (U.step s))).length := List.length_map _
  rw [← hlen]
  apply nodup_sub_length_le L1 (L.filter P)
  · exact nodup_map_of_injective (reversible_injective U) (nodup_filter _ hnd)
  · intro y hy
    rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
    have hPs : P (U.step s) = true := (List.mem_filter.mp hs).2
    exact List.mem_filter.mpr ⟨hall (U.step s), hPs⟩

/-- Every Boolean test keeps its count across a reversible step on a complete duplicate-free
carrier list. -/
theorem reversible_pred_count_eq {α : Type u} (U : Reversible α) (L : List α)
    (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L) (P : α → Bool) :
    (L.filter (fun s => P (U.step s))).length = (L.filter P).length := by
  have h1 := reversible_pred_count_le U L hnd hall P
  have h2 := reversible_pred_count_le (reversibleSymm U) L hnd hall (fun s => P (U.step s))
  have heq : (fun s => P (U.step ((reversibleSymm U).step s))) = P := by
    funext s
    exact congrArg P (U.step_back s)
  rw [heq] at h2
  exact Nat.le_antisymm h1 h2

/-- General finite-carrier fibre-size invariance (`OWE-10800`): for any report `r : α → β`
into a type with decidable equality, a reversible step keeps the size of every fibre on `L`. -/
theorem reversible_fibre_size_eq {α : Type u} {β : Type v} [DecidableEq β]
    (U : Reversible α) (L : List α) (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L)
    (r : α → β) (b : β) :
    (L.filter (fun s => decide (r (U.step s) = b))).length =
      (L.filter (fun s => decide (r s = b))).length :=
  reversible_pred_count_eq U L hnd hall (fun s => decide (r s = b))

/-- `BEq` presentation matching `fibreCount`. -/
theorem reversible_beq_fibre_size_eq {α : Type u} {β : Type v} [BEq β]
    (U : Reversible α) (L : List α) (hnd : L.Nodup) (hall : ∀ x : α, x ∈ L)
    (r : α → β) (b : β) :
    (L.filter (fun s => r (U.step s) == b)).length =
      (L.filter (fun s => r s == b)).length :=
  reversible_pred_count_eq U L hnd hall (fun s => r s == b)

theorem allStates_nodup : allStates.Nodup := by decide

theorem tangle_preserves_any_bool_fibre (r : Bool × Bool → Bool) (b : Bool) :
    fibreCount (fun s => r (tangleRev.step s)) b = fibreCount r b :=
  reversible_beq_fibre_size_eq tangleRev allStates allStates_nodup allStates_complete r b

/-- Negative control: a non-reversible step on `Bool × Bool` alters report fibre sizes on the
same duplicate-free complete carrier list. -/
def mergeBool (s : Bool × Bool) : Bool × Bool := (false, s.1 || s.2)

theorem mergeBool_changes_fibre_size :
    fibreCount (fun s => outside (mergeBool s)) false = 1 ∧
    fibreCount outside false = 2 := by decide

/-! ## Explicit Scope Fence -/

inductive AuthorityEffect where
  | none
  deriving DecidableEq

structure ScopeFence where
  finiteCarriersOnly : Bool
  reversibleReadBackEquivalenceMechanized : Bool
  finiteFibreSizeInvarianceMechanized : Bool
  astrophysicalBlackHoleClaimed : Bool
  hawkingOrPageCurveClaimed : Bool
  authorityEffect : AuthorityEffect
  deriving DecidableEq

def scopeFence : ScopeFence where
  finiteCarriersOnly := true
  reversibleReadBackEquivalenceMechanized := true
  finiteFibreSizeInvarianceMechanized := true
  astrophysicalBlackHoleClaimed := false
  hawkingOrPageCurveClaimed := false
  authorityEffect := .none

theorem scopeFence_exact :
    scopeFence =
      { finiteCarriersOnly := true
        reversibleReadBackEquivalenceMechanized := true
        finiteFibreSizeInvarianceMechanized := true
        astrophysicalBlackHoleClaimed := false
        hawkingOrPageCurveClaimed := false
        authorityEffect := .none } :=
  rfl

theorem authority_effect_none : scopeFence.authorityEffect = .none :=
  rfl

end GR002.HorizonReportFibre
