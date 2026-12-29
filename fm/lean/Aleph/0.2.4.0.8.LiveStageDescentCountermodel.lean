import Aleph.«0.0.2.3.2.DiffInterface»

/-!
# Live-stage preservation without global quotient descent

AuthorityEffect: None.

Extracted from `0.2.4.0.8.ObserverPairsCompat` (dropping the six redundant
`type_of%` checks against `InformationTheory.ObserverPairs` and
`1.2.0.0.8.ObsDescent`). Shows a concrete `DiffInterface.StageMaps` fixture
where every map preserves `ZeroRel` on `stage.live` (`{none}`), yet `update`
does not descend globally to `DiffInterface.ObsQuotient stage.obs`.
-/

set_option autoImplicit false

namespace OmegaCodexEschaton.LiveStageDescentCountermodel

def report : Option Bool → Bool := fun x => x.getD false

def update : Option Bool → Option Bool
  | none => none
  | some _ => some true

def stage : DiffInterface.Stage (Option Bool) (Bool × Bool) where
  live x := x = none
  retained _ _ := False
  guarded _ _ := False
  obs := DiffInterface.kernelObs report

def maps : DiffInterface.StageMaps stage where
  maps := [id, update]
  id_mem := List.Mem.head _
  live_pres := by
    intro g hg x hx
    change x = none at hx
    subst x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  retained_pres := fun _ _ _ _ h => h.elim
  guarded_pres := fun _ _ _ _ h => h.elim
  zero_pres := by
    intro g _ x y hx hy _
    change x = none at hx
    change y = none at hy
    subst x
    subst y
    exact stage.obs.zero_refl _

theorem live_preservation_without_global_factor :
    update ∈ maps.maps ∧
    ¬ ∃ F : DiffInterface.ObsQuotient stage.obs → DiffInterface.ObsQuotient stage.obs,
        ∀ x, F (DiffInterface.ObsQuotient.mk stage.obs x) =
          DiffInterface.ObsQuotient.mk stage.obs (update x) := by
  refine ⟨List.Mem.tail _ (List.Mem.head _), ?_⟩
  rintro ⟨F, h⟩
  have he := DiffInterface.obsQuotient_eq_of_zero stage.obs
    (x := none) (y := some false) (by rfl)
  have hq := (h none).symm.trans ((congrArg F he).trans (h (some false)))
  exact Bool.noConfusion (Quotient.exact hq)

#print axioms live_preservation_without_global_factor

end OmegaCodexEschaton.LiveStageDescentCountermodel
