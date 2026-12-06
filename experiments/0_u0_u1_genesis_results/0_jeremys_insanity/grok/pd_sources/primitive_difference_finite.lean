import Mathlib
import primitive_difference

/-!
# Finite-domain soundness bridge for the Rust `primitive_difference` kernel

The Rust `ValidatedFiniteCarrier` checks the zero-laws and `DeltaCongruent` over a
*declared finite domain* and decides descent on it. This file is the Lean counterpart:
restrict a `PrimitiveDifference` to the sub-carrier `{x // S x}` (the membership predicate
of the declared domain) and recover the descent-iff-congruence theorem **on that
sub-carrier** as a corollary of the general theorem. That is the soundness statement the
Rust finite checker is the decidable shadow of.

Obligation map (see `os/primitive_difference.yaml`):
- **PD-L4** — finite `DeltaCongruent` checker ↔ Lean `DeltaCongruent` on the sub-carrier:
  `deltaFactorOn_exists_iff_deltaCongruentOn` (descent on `{x // S x}` iff `DeltaCongruentOn`).
- **PD-L6** — `delta_factor` is representative-independent when congruent:
  `deltaFactorOn` / `deltaFactorOn_classOf_classOf` (the descended `δ̄` is well-defined on
  classes, by construction via `Quotient`).
- **PD-L5** — the Rust `reps` / `residual_quotient` enumerate exactly the Lean quotient
  classes present in the declared finite domain (a `List`; its membership predicate is the `S`
  of PD-L4/6/7): `residualQuotient_reps_enumerate` — `classReps` mapped through `classOf` is
  `Nodup` (each class at most once) and its membership coincides with the domain's classes
  (each class at least once). Proved over `[DecidableRel P.ZeroRel]` (the decidable shadow of
  the Rust zero-check); no `Fintype` is needed — the finite domain *is* the list.
-/

namespace OmegaCore
namespace PrimitiveDifferenceFinite

universe u v w

variable {α : Type u} {β : Type v}

/-- Restrict a `PrimitiveDifference` to the sub-carrier `{x // S x}` carved out by the
declared finite domain's membership predicate `S`. `δ` and `Zero` are inherited from the
ambient primitive, and the three zero-laws follow from the ambient ones on representatives. -/
def restrict (P : PrimitiveDifference α β) (S : α → Prop) :
    PrimitiveDifference {x : α // S x} β where
  δ a b := P.δ a.val b.val
  Zero := P.Zero
  zero_refl a := P.zero_refl a.val
  zero_symm a b h := P.zero_symm a.val b.val h
  zero_trans a b c h₁ h₂ := P.zero_trans a.val b.val c.val h₁ h₂

/-- `ZeroRel` on the sub-carrier is the ambient `ZeroRel` on representatives. -/
theorem restrict_zeroRel (P : PrimitiveDifference α β) (S : α → Prop)
    (a b : {x : α // S x}) :
    (restrict P S).ZeroRel a b ↔ P.ZeroRel a.val b.val :=
  Iff.rfl

/-- `DeltaCongruent` of the restricted carrier — congruence of `δ` over the finite domain `S`.
This is the predicate the Rust `validate_delta_congruence` / `delta_congruent_on_domain`
decides. -/
def DeltaCongruentOn (P : PrimitiveDifference α β) (S : α → Prop) : Prop :=
  (restrict P S).DeltaCongruent

/-- **PD-L4.** `δ` factors through the residual quotient of the finite sub-carrier **iff**
`DeltaCongruentOn` holds — the general descent theorem applied to `restrict P S`. This is the
soundness statement for the Rust `delta_factors_through_quotient_on_domain` decision. -/
theorem deltaFactorOn_exists_iff_deltaCongruentOn
    (P : PrimitiveDifference α β) (S : α → Prop) :
    (∃ F : (restrict P S).ResidualQuotient → (restrict P S).ResidualQuotient → β,
        ∀ a b : {x : α // S x},
          F ((restrict P S).classOf a) ((restrict P S).classOf b) = (restrict P S).δ a b)
      ↔ DeltaCongruentOn P S :=
  PrimitiveDifference.deltaFactor_exists_iff_deltaCongruent (restrict P S)

/-- If congruence fails on the domain, no factorization exists (contrapositive direction,
matching the Rust `try_delta_factor` returning `Err`). -/
theorem no_deltaFactorOn_of_not_deltaCongruentOn
    (P : PrimitiveDifference α β) (S : α → Prop)
    (h : ¬ DeltaCongruentOn P S) :
    ¬ (∃ F : (restrict P S).ResidualQuotient → (restrict P S).ResidualQuotient → β,
        ∀ a b : {x : α // S x},
          F ((restrict P S).classOf a) ((restrict P S).classOf b) = (restrict P S).δ a b) :=
  PrimitiveDifference.deltaFactor_no_factor_of_not_deltaCongruent (restrict P S) h

/-- **PD-L6.** When `DeltaCongruentOn` holds, the descended difference `δ̄` on the quotient of
the sub-carrier. Well-defined on classes by construction (`Quotient.lift₂`), i.e.
representative-independent — the property the Rust `DeltaFactor::apply` relies on. -/
def deltaFactorOn (P : PrimitiveDifference α β) (S : α → Prop)
    (h : DeltaCongruentOn P S) :
    (restrict P S).ResidualQuotient → (restrict P S).ResidualQuotient → β :=
  (restrict P S).deltaFactor h

/-- `δ̄` on class representatives equals the ambient `δ` on those representatives — the
representative-independence witness (PD-L6). -/
theorem deltaFactorOn_classOf_classOf (P : PrimitiveDifference α β) (S : α → Prop)
    (h : DeltaCongruentOn P S) (a b : {x : α // S x}) :
    deltaFactorOn P S h ((restrict P S).classOf a) ((restrict P S).classOf b)
      = P.δ a.val b.val :=
  PrimitiveDifference.deltaFactor_classOf_classOf (restrict P S) h a b

/-- **PD-L7.** LGGR pair-obstruction on the finite sub-carrier `{x // S x}`: if observable `φ`
descends (is `InvariantCongruent`) but `ψ` does not, then `φ` factors through the restricted
residual quotient while the pair `(φ, ψ)` does **not** — the soundness statement for the Rust
`local_green_global_red` / `validate_pair_descent_on_domain` finite checker. The general
`localGreenGlobalRed_pair_obstruction` applied to `restrict P S`. -/
theorem localGreenGlobalRedOn_pair_obstruction {γ η : Type w}
    (P : PrimitiveDifference α β) (S : α → Prop)
    (φ : {x : α // S x} → γ) (ψ : {x : α // S x} → η)
    (hφ : PrimitiveDifference.InvariantCongruent (restrict P S) φ)
    (hψ : ¬ PrimitiveDifference.InvariantCongruent (restrict P S) ψ) :
    (∃ F : (restrict P S).ResidualQuotient → γ,
        ∀ a : {x : α // S x}, F ((restrict P S).classOf a) = φ a) ∧
      ¬ (∃ F : (restrict P S).ResidualQuotient → γ × η,
          ∀ a : {x : α // S x}, F ((restrict P S).classOf a) = (φ a, ψ a)) :=
  PrimitiveDifference.localGreenGlobalRed_pair_obstruction (restrict P S) φ ψ hφ hψ

/-- **PD-L7 (witness form).** The Rust `local_green_global_red` counterexample: a zero-related
sub-carrier pair `(a, b)` on which `φ` agrees (local green) while `ψ` differs (global red), so
the pair `(φ, ψ)` does not descend. The general `localGreenGlobalRed_pair_witness_and_obstruction`
applied to `restrict P S`. -/
theorem localGreenGlobalRedOn_pair_witness {γ η : Type w}
    (P : PrimitiveDifference α β) (S : α → Prop)
    (φ : {x : α // S x} → γ) (ψ : {x : α // S x} → η)
    (hφ : PrimitiveDifference.InvariantCongruent (restrict P S) φ)
    {a b : {x : α // S x}}
    (hab : (restrict P S).ZeroRel a b) (hne : ψ a ≠ ψ b) :
    φ a = φ b ∧ (φ a, ψ a) ≠ (φ b, ψ b) ∧
      (∃ F : (restrict P S).ResidualQuotient → γ,
        ∀ c : {x : α // S x}, F ((restrict P S).classOf c) = φ c) ∧
      ¬ (∃ F : (restrict P S).ResidualQuotient → γ × η,
          ∀ c : {x : α // S x}, F ((restrict P S).classOf c) = (φ c, ψ c)) :=
  PrimitiveDifference.localGreenGlobalRed_pair_witness_and_obstruction
    (restrict P S) φ ψ hφ hab hne

/-!
## PD-L5 — the Rust `residual_quotient` enumerates the domain's classes exactly

`ValidatedFiniteCarrier.residual_quotient` / `reps` scans the declared finite domain (a list of
carrier elements) and keeps one representative per `ZeroRel`-class. `classReps` is that decidable
algorithm; the theorems below are its soundness. Mapped through `classOf`, the kept representatives
are duplicate-free (each class **at most** once) and cover exactly the classes occurring in the
domain (each class **at least** once) — i.e. they enumerate the Lean quotient classes of the domain
exactly. No `Fintype` is needed: the finite domain *is* the list. `[DecidableRel P.ZeroRel]` is the
Lean shadow of the Rust decidable zero-check.
-/

/-- Class equality in the residual quotient is exactly `ZeroRel`. -/
theorem classOf_eq_iff (P : PrimitiveDifference α β) (a b : α) :
    P.classOf a = P.classOf b ↔ P.ZeroRel a b :=
  ⟨fun h => Quotient.exact h, fun h => P.classOf_eq_of_zero h⟩

/-- The Rust `residual_quotient` / `reps`: scan the declared finite domain and keep one
representative per `ZeroRel`-class (drop an element when a kept representative is already
`ZeroRel` to it). `[DecidableRel P.ZeroRel]` is the decidable zero-check the Rust embodies. -/
def classReps (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel] :
    List α → List α
  | [] => []
  | x :: xs =>
      -- bind the recursive result once so it is evaluated a single time per
      -- element: O(n²), not the O(2ⁿ) of spelling `classReps P xs` out thrice
      -- (PR #694 review). `classReps_cons` below zeta-reduces this `let` away,
      -- so the soundness proofs are unaffected.
      let reps := classReps P xs
      if ∃ r ∈ reps, P.ZeroRel x r then reps
      else x :: reps

/-- One-step unfolding of `classReps` on a `cons`. -/
theorem classReps_cons (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (x : α) (xs : List α) :
    classReps P (x :: xs) =
      if ∃ r ∈ classReps P xs, P.ZeroRel x r then classReps P xs
      else x :: classReps P xs := by
  simp only [classReps]

/-- Kept representatives are drawn from the domain (no spurious classes). -/
theorem mem_of_mem_classReps (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel] :
    ∀ {dom : List α} {r : α}, r ∈ classReps P dom → r ∈ dom := by
  intro dom
  induction dom with
  | nil => intro r h; simp [classReps] at h
  | cons x xs ih =>
      intro r h
      rw [classReps_cons] at h
      by_cases hc : ∃ r' ∈ classReps P xs, P.ZeroRel x r'
      · rw [if_pos hc] at h
        exact List.mem_cons_of_mem x (ih h)
      · rw [if_neg hc] at h
        rcases List.mem_cons.mp h with hrx | h'
        · rw [hrx]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih h')

/-- Every domain element is `ZeroRel` to some kept representative (classes are covered). -/
theorem classReps_covers (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (dom : List α) : ∀ a ∈ dom, ∃ r ∈ classReps P dom, P.ZeroRel a r := by
  induction dom with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
      intro a ha
      rw [classReps_cons]
      by_cases hc : ∃ r ∈ classReps P xs, P.ZeroRel x r
      · rw [if_pos hc]
        rcases List.mem_cons.mp ha with hax | ha'
        · rw [hax]; exact hc
        · exact ih a ha'
      · rw [if_neg hc]
        rcases List.mem_cons.mp ha with hax | ha'
        · rw [hax]
          exact ⟨x, List.mem_cons_self, P.zeroRel_refl x⟩
        · obtain ⟨r, hr, hzr⟩ := ih a ha'
          exact ⟨r, List.mem_cons_of_mem x hr, hzr⟩

/-- Kept representatives are pairwise non-`ZeroRel` (they sit in distinct classes). -/
theorem classReps_pairwise (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (dom : List α) : (classReps P dom).Pairwise (fun a b => ¬ P.ZeroRel a b) := by
  induction dom with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      rw [classReps_cons]
      by_cases hc : ∃ r ∈ classReps P xs, P.ZeroRel x r
      · rw [if_pos hc]; exact ih
      · rw [if_neg hc]
        refine List.pairwise_cons.mpr ⟨?_, ih⟩
        intro r hr hzr
        exact hc ⟨r, hr, hzr⟩

/-- The kept representatives map to **distinct** quotient classes. -/
theorem classReps_classOf_nodup (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (dom : List α) : ((classReps P dom).map P.classOf).Nodup := by
  have hp : (classReps P dom).Pairwise (fun a b => P.classOf a ≠ P.classOf b) := by
    apply (classReps_pairwise P dom).imp
    intro a b hab heq
    exact hab ((classOf_eq_iff P a b).mp heq)
  show ((classReps P dom).map P.classOf).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  exact hp

/-- The representatives' classes are exactly the classes occurring in the domain. -/
theorem classReps_classOf_mem_iff (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (dom : List α) (q : P.ResidualQuotient) :
    q ∈ (classReps P dom).map P.classOf ↔ q ∈ dom.map P.classOf := by
  constructor
  · intro hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨r, mem_of_mem_classReps P hr, rfl⟩
  · intro hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨r, hr, hzr⟩ := classReps_covers P dom a ha
    exact List.mem_map.mpr ⟨r, hr, (P.classOf_eq_of_zero hzr).symm⟩

/-- **PD-L5.** The Rust `residual_quotient` / `reps` enumerate **exactly** the Lean quotient
classes of the declared finite domain: once each (`Nodup`) and onto (membership coincides with the
classes of the domain elements). This is the soundness statement for
`ValidatedFiniteCarrier.residual_quotient`. -/
theorem residualQuotient_reps_enumerate (P : PrimitiveDifference α β) [DecidableRel P.ZeroRel]
    (dom : List α) :
    ((classReps P dom).map P.classOf).Nodup ∧
      ∀ q : P.ResidualQuotient,
        q ∈ (classReps P dom).map P.classOf ↔ q ∈ dom.map P.classOf :=
  ⟨classReps_classOf_nodup P dom, classReps_classOf_mem_iff P dom⟩

end PrimitiveDifferenceFinite
end OmegaCore
