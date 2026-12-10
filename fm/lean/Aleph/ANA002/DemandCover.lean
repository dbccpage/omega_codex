import Aleph.«000_030_Obstruction»

/-!
# A pool learner without the cover row

This file defines one pool step on a need and a supplied pool, with no
separation term. A witnessed collision adds the first separating feature
when the pool has one. A missing separator is `PoolVerdict.refused`, and
the pair is retained as a residual.
AuthorityEffect: None.
Terms: results hold on types `H` and `A`, a need `H → A`, a pool
`List (H → Bool)`, and a learner `PoolAleph H`. No cover row is added.
Stem `Demand`: the cover row is demanded and this file does not supply it.
DAG section: aleph:sec_11.
Restates aleph_001.lean lines 9832-10163.
-/

namespace Aleph.ANA002.DemandCover

variable {H A : Type}

/-- `Aleph.Obstruction.O` under the collision name. -/
abbrev Collision {R : Type} (report : H → R) (need : H → A) (a b : H) : Prop :=
  Aleph.Obstruction.O report need a b

structure Aleph (H : Type) where
  features : List (H → Bool)
  ledger : List (H × H)

namespace Aleph

variable {H : Type}

def report (σ : Aleph H) (h : H) : List Bool :=
  σ.features.map (fun f => f h)

def addStructure (f : H → Bool) (σ : Aleph H) : Aleph H :=
  { σ with features := f :: σ.features }

def retain (e : H × H) (σ : Aleph H) : Aleph H :=
  { σ with ledger := e :: σ.ledger }

end Aleph

open Aleph

/-- The first feature in a supplied pool that separates `a` from `b`. -/
def firstSeparator (pool : List (H → Bool)) (a b : H) : Option (H → Bool) :=
  pool.find? (fun f => f a != f b)

theorem firstSeparator_ne {pool : List (H → Bool)} {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) : f a ≠ f b := by
  unfold firstSeparator at h
  have hb : (f a != f b) = true :=
    List.find?_some (p := fun g : H → Bool => g a != g b) h
  intro he
  rw [he, bne_self_eq_false] at hb
  cases hb

theorem firstSeparator_none {pool : List (H → Bool)} {a b : H}
    (h : firstSeparator pool a b = none) : ∀ f ∈ pool, f a = f b := by
  intro f hf
  unfold firstSeparator at h
  rw [List.find?_eq_none] at h
  exact Decidable.byContradiction (fun hne => h f hf (bne_iff_ne.mpr hne))

variable [DecidableEq A]

instance instDecidableCollision {R : Type} [DecidableEq R] (report : H → R) (need : H → A)
    (a b : H) : Decidable (Collision report need a b) :=
  inferInstanceAs (Decidable (report a = report b ∧ need a ≠ need b))

/-- `refused` is a witnessed need-distinct pair that no pool feature separates. -/
inductive PoolVerdict where
  | confirmed
  | resolved
  | refused
  deriving DecidableEq, Repr

structure PoolAleph (H : Type) where
  self : Aleph H
  residual : List (H × H)

def poolVerdict (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    PoolVerdict :=
  if Collision σ.self.report need e.1 e.2 then
    match firstSeparator pool e.1 e.2 with
    | some _ => .resolved
    | none => .refused
  else .confirmed

variable [DecidableEq H]

/-- Retain a residual pair once. -/
def addResidual (σ : PoolAleph H) (e : H × H) : PoolAleph H :=
  if e ∈ σ.residual then σ else ⟨σ.self, e :: σ.residual⟩

def poolLearn (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    PoolAleph H :=
  if Collision σ.self.report need e.1 e.2 then
    match firstSeparator pool e.1 e.2 with
    | some f => ⟨retain e (addStructure f σ.self), σ.residual⟩
    | none => addResidual σ e
  else σ

theorem addResidual_self (σ : PoolAleph H) (e : H × H) : (addResidual σ e).self = σ.self := by
  unfold addResidual; split <;> rfl

theorem addResidual_residual (σ : PoolAleph H) (e : H × H) {r : H × H} :
    r ∈ (addResidual σ e).residual ↔ r = e ∨ r ∈ σ.residual := by
  unfold addResidual
  split
  next h => exact ⟨Or.inr, fun hr => hr.elim (fun he => by rw [he]; exact h) id⟩
  next => exact List.mem_cons

theorem addResidual_nodup (σ : PoolAleph H) (e : H × H) (h : σ.residual.Nodup) :
    (addResidual σ e).residual.Nodup := by
  unfold addResidual
  split
  next => exact h
  next hn => exact List.nodup_cons.mpr ⟨hn, h⟩

/-- The three cases of a pool step, each tied to its verdict. -/
theorem poolLearn_cases (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H) (e : H × H) :
    (¬ Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .confirmed ∧
        poolLearn need pool σ e = σ) ∨
    (Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .resolved ∧
        ∃ f ∈ pool, f e.1 ≠ f e.2 ∧
          poolLearn need pool σ e = ⟨retain e (addStructure f σ.self), σ.residual⟩) ∨
    (Collision σ.self.report need e.1 e.2 ∧ poolVerdict need pool σ e = .refused ∧
        (∀ f ∈ pool, f e.1 = f e.2) ∧ poolLearn need pool σ e = addResidual σ e) := by
  unfold poolVerdict poolLearn
  by_cases hc : Collision σ.self.report need e.1 e.2
  · simp only [if_pos hc]
    cases hf : firstSeparator pool e.1 e.2 with
    | some f =>
      refine Or.inr (Or.inl ⟨hc, rfl, f, ?_, firstSeparator_ne hf, rfl⟩)
      unfold firstSeparator at hf
      exact List.mem_of_find?_eq_some hf
    | none => exact Or.inr (Or.inr ⟨hc, rfl, firstSeparator_none hf, rfl⟩)
  · exact Or.inl ⟨hc, by rw [if_neg hc], by rw [if_neg hc]⟩

/-- Refusal is a witnessed collision that no pool feature separates. -/
theorem poolVerdict_refused_iff (need : H → A) (pool : List (H → Bool)) (σ : PoolAleph H)
    (e : H × H) :
    poolVerdict need pool σ e = .refused ↔
      Collision σ.self.report need e.1 e.2 ∧ ∀ f ∈ pool, f e.1 = f e.2 := by
  rcases poolLearn_cases need pool σ e with ⟨hc, hv, _⟩ | ⟨hc, hv, f, hf, hne, _⟩ | ⟨hc, hv, gap, _⟩
  · rw [hv]; exact ⟨(fun h => nomatch h), fun h => absurd h.1 hc⟩
  · rw [hv]; exact ⟨(fun h => nomatch h), fun h => absurd (h.2 f hf) hne⟩
  · rw [hv]; exact ⟨fun _ => ⟨hc, gap⟩, fun _ => rfl⟩

end Aleph.ANA002.DemandCover
