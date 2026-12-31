import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic

noncomputable section
namespace FormsAsCovers.Summit.Main.Choices
open Grand Grand.Limit FormsAsCovers.Graph Fibres
open Twin (π)

variable {G : Given} (C : Choices G)

abbrev three := C.square.line.line.line

theorem lifting_square (i) : Lifting C.total C.square (π i) := ⟨⟨C.atlases.above.over.hom i⟩, fun _ m => Twin.unit m i⟩

variable [C.HasGrids]

abbrev shortWing (a : signs) : FactorWithLines C.pr C.total C.total.line where
  σ := Prod.fst
  l := [(id, a)]
  spare := []
  s := ![(·.2) ⊔ 0, (C.slow ·.1)]
  i := 1
  lifting := .toLine _
  factors := have h := (Lifting.toLine C.total).family C.family
    ⟨(Lifting.toLine C.total).pulls, h, nofun, List.forall_mem_singleton.2 ⟨fun _ => id, Lifting.unit_snd, h, fun _ => rfl, a.2⟩⟩
  few := by simp
  isSpare := C.atlases.spare.1.line
  grid := HasGrids.one.line |> Eq.subst (motive := C.total.line.IsGrid _) (by ext1 i; fin_cases i <;> rfl)
  slow := rfl
  coords := List.forall_mem_singleton.2 ⟨0, by decide, rfl⟩

abbrev shortWings (a : Fin 2 → signs) : FactorWithLines C.pr C.total C.three where
  σ q := π 0 q.1.1.1
  l := [(fun q => (π 0 q.1.1.1, q.1.1.2), a 0), (fun q => (π 1 q.1.1.1, q.1.2), a 1)]
  spare := [Prod.snd]
  s := ![(·.2) ⊔ 0, (·.1.2) ⊔ 0, (·.1.1.2) ⊔ 0, fun q => C.slow (π 0 q.1.1.1)]
  i := 3
  lifting := ((C.lifting_square 0).andThen (.toLine _)).skip
  factors := by
    have h i := ((C.lifting_square i).andThen (.toLine _)).skip
    have x := (C.lifting_square 0).line.skip
    have y := ((C.lifting_square 1).andThen (.toLine _)).line.andThen (.toLine _)
    exact ⟨(h 0).pulls, (h 0).family C.family, List.forall_mem_singleton.2 Lifting.unit_snd, List.forall_mem_cons.2
      ⟨⟨x.pulls, x.unit _ Lifting.unit_snd, (h 0).family C.family, fun _ => rfl, (a 0).2⟩, List.forall_mem_singleton.2
        ⟨y.pulls, y.unit _ Lifting.unit_snd, (h 1).family C.family, fun q => congrArg Prod.fst q.1.1.1.same.symm, (a 1).2⟩⟩⟩
  few := le_rfl
  isSpare := (C.atlases.spare.2.square _).line.line.line
  grid := HasGrids.two.line.line.line |> Eq.subst (motive := C.three.IsGrid _) (by ext1 i; fin_cases i <;> rfl)
  slow := rfl
  coords := List.forall_mem_cons.2 ⟨⟨2, by decide, rfl⟩, List.forall_mem_cons.2 ⟨⟨1, by decide, rfl⟩, List.forall_mem_singleton.2 ⟨0, by decide, rfl⟩⟩⟩

end FormsAsCovers.Summit.Main.Choices

namespace FormsAsCovers.Summit.Far.Short
open Main Fibres Joint
open Grand.Limit (Divisors)

variable (G : Given) (p : ∀ ⦃C : Choices G⦄ ⦃P : Type⦄ [Divisors P] ⦃d : ℕ⦄ [NeZero d] ⦃X : Summit.Model P d⦄, FactorWithLines C.pr C.total X → Prop)

def OnShort : Prop := ∀ᶠ C : Choices G in choices G, ∀ [C.HasGrids], (∀ a, p (C.shortWing a)) ∧ ∀ a, p (C.shortWings a)

theorem onShort_isSound : OnShort G fun _ _ _ _ _ _ => IsSound := (Basic.eventually_hasGauge.and ((Basic.cost_eventually_constant_le_kappa _).and (Basic.cost_eventually_constant_le_kappa _))).mono
  fun C h _ => ⟨fun a => Basic.HasGauge.isSound (C.shortWing a) h.1 h.2.1, fun a => Basic.HasGauge.isSound (C.shortWings a) h.1 h.2.2⟩

end FormsAsCovers.Summit.Far.Short
