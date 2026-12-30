import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open Function Finset

variable {Vertex Dart : Type} (origin : Dart → Vertex) (reverse : Dart → Dart)

structure GraphDef1 : Prop where
  involutive : Involutive reverse
  connected : ∀ S : Set Vertex, (∀ d, origin d ∈ S → origin (reverse d) ∈ S) → ∀ a ∈ S, ∀ b, b ∈ S
  moves : ∀ d, ∃ (g : Equiv.Perm Vertex) (h : Equiv.Perm Dart), (∀ e, origin (h e) = g (origin e)) ∧
    (∀ e, reverse (h e) = h (reverse e)) ∧ g (origin d) = origin d ∧ g (origin (reverse d)) ≠ origin (reverse d)

structure IsBranch (o : Vertex) (S : Set Vertex) : Prop where
  notMem : o ∉ S
  nonempty : S.Nonempty
  proper : ∃ a, a ∉ S ∧ a ≠ o
  closed : ∀ d, origin d ∈ S → origin (reverse d) ≠ o → origin (reverse d) ∈ S

variable {origin reverse} {o : Vertex} {S : Set Vertex}

theorem IsBranch.compl (hr : Involutive reverse) (h : IsBranch origin reverse o S) :
    IsBranch origin reverse o {a | a ∉ S ∧ a ≠ o} where
  notMem ho := ho.2 rfl
  nonempty := h.proper
  proper := h.nonempty.imp fun _ ha => ⟨fun hb => hb.1 ha, fun hb => h.notMem (hb ▸ ha)⟩
  closed d hd ne := ⟨fun hS => hd.1 (hr d ▸ h.closed _ hS (by rw [hr d]; exact hd.2)), ne⟩

namespace GraphDef1
variable (flexible : GraphDef1 origin reverse)
include flexible

theorem origin_reverse_ne (d : Dart) : origin (reverse d) ≠ origin d := fun eq => by
  obtain ⟨g, -, -, -, fixed, moved⟩ := flexible.moves d
  exact moved (eq ▸ fixed)

theorem not_isBranch [Finite Vertex] : ¬IsBranch origin reverse o S := by
  induction S using WellFoundedLT.induction generalizing o with | _ S smaller
  intro hS
  obtain ⟨d, hd, rfl⟩ : ∃ d, origin d ∈ S ∧ origin (reverse d) = o := by
    by_contra! none
    obtain ⟨a, ha⟩ := hS.nonempty
    exact hS.notMem (flexible.connected S (fun d hd => hS.closed d hd (none d hd)) a ha o)
  obtain ⟨g, h, horigin, hreverse, fixed, moved⟩ := flexible.moves d
  have inside : g (origin (reverse d)) ∈ S := by
    have := hS.closed (h d)
    rw [hreverse, horigin, horigin, fixed] at this
    exact this hd moved
  have image : IsBranch origin reverse (g (origin (reverse d))) (g '' S) := by
    refine ⟨by simpa using hS.notMem, hS.nonempty.image _, ?_, h.surjective.forall.2 fun e => ?_⟩
    · obtain ⟨a, ha⟩ := hS.proper
      exact ⟨g a, by simpa using ha⟩
    · simpa [hreverse, horigin] using hS.closed e
  obtain ⟨T, hT, outside⟩ : ∃ T, IsBranch origin reverse (g (origin (reverse d))) T ∧ origin (reverse d) ∉ T := by
    by_cases mem : origin (reverse d) ∈ g '' S
    exacts [⟨_, image.compl flexible.involutive, fun h => h.1 mem⟩, ⟨_, image, mem⟩]
  refine smaller T ⟨fun a ha => by_contra fun haS => ?_, fun le => hT.notMem (le inside)⟩ hT
  refine outside (flexible.connected (T \ S) (fun e he => ?_) a ⟨ha, haS⟩ _).1
  have : origin (reverse e) ∉ S := fun mem => he.2 (flexible.involutive e ▸ hS.closed _ mem (by
    rw [flexible.involutive e]
    exact fun eq => outside (eq ▸ he.1)))
  exact ⟨hT.closed e he.1 fun eq => this (eq ▸ inside), this⟩

theorem exists_const [Finite Vertex] {T : Type} (φ : Vertex → T)
    (h : ∀ d, origin d ≠ o → origin (reverse d) ≠ o → φ (origin d) = φ (origin (reverse d))) :
    ∃ c, ∀ a ≠ o, φ a = c := by
  by_contra! none
  obtain ⟨a, ha, -⟩ := none (φ o)
  obtain ⟨b, hb, ne⟩ := none (φ a)
  exact flexible.not_isBranch (o := o) (S := {b | b ≠ o ∧ φ b = φ a})
    ⟨fun h => h.1 rfl, ⟨a, ha, rfl⟩, ⟨b, fun h => ne h.2, hb⟩,
      fun d hd ne => ⟨ne, (h d hd.1 ne).symm.trans hd.2⟩⟩

theorem exists_flow [Finite Vertex] [DecidableEq Vertex] [Fintype Dart] {B : Type} [AddCommGroup B] (f₀ : Dart → B)
    (balanced : ∑ d, (if origin d = o then f₀ d else 0) = 0) :
    ∃ f : Dart → B, (∀ d, f (reverse d) = -f d) ∧ (∀ d, origin d = o → f d = f₀ d) ∧
      ∀ (T : Type) [AddCommGroup T] (Φ : Vertex → B →+ T), ∑ d, Φ (origin d) (f d) = 0 := by
  classical
  let δ (a : Vertex) : B →+ Vertex →₀ B := Finsupp.singleAddHom a
  let boundary : (Dart → B) →+ Vertex →₀ B :=
    ∑ d, (δ (origin d) - δ (origin (reverse d))).comp (Pi.evalAddMonoidHom _ d)
  have formula (g : Dart → B) : boundary g = ∑ d, (δ (origin d) (g d) - δ (origin (reverse d)) (g d)) := by
    simp [boundary]
  let Z := (AddSubgroup.pi {d | origin d = o ∨ origin (reverse d) = o} fun _ => (⊥ : AddSubgroup B)).map boundary
  let π := QuotientAddGroup.mk' Z
  obtain ⟨c, hc⟩ := flexible.exists_const (o := o) (fun a => π.comp (δ a)) fun d h h' => AddMonoidHom.ext fun b =>
    QuotientAddGroup.eq_iff_sub_mem.2 ⟨Pi.single d b,
      fun e he => AddSubgroup.mem_bot.2 (Pi.single_eq_of_ne (by rintro rfl; exact he.elim h h') _), by
        rw [formula, Fintype.sum_eq_single d fun e he => by simp [he]]
        simp⟩
  let f₁ (d : Dart) : B := if origin d = o then f₀ d else 0
  obtain ⟨g, away, hg⟩ : boundary f₁ ∈ Z := by
    refine (QuotientAddGroup.eq_zero_iff _).1 (?_ : π _ = 0)
    rw [← map_zero (π.comp (δ o) - c), ← balanced, formula, map_sum, map_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : origin d = o
    · simp [f₁, h, ← hc _ (h ▸ flexible.origin_reverse_ne d)]
    · simp [f₁, h]
  refine ⟨fun d => (f₁ - g) d - (f₁ - g) (reverse d), fun d => by simp only [neg_sub, flexible.involutive d],
    fun d h => ?_, fun T _ Φ => ?_⟩
  · have h₁ : g d = 0 := away d (.inl h)
    have h₂ : g (reverse d) = 0 := away _ (.inr (by rwa [flexible.involutive d]))
    simp [f₁, h, h₁, h₂, h ▸ flexible.origin_reverse_ne d]
  · have zero : boundary (f₁ - g) = 0 := by rw [map_sub, hg, sub_self]
    generalize f₁ - g = f at zero
    have := congrArg (Finsupp.liftAddHom Φ) ((formula f).symm.trans zero)
    simp only [map_sum, map_sub, map_zero, δ, Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single,
      sum_sub_distrib] at this ⊢
    rw [← this, ← flexible.involutive.bijective.sum_comp fun d => Φ (origin d) (f (reverse d))]
    simp only [flexible.involutive _]

end GraphDef1
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
