import InformationTheory.ObserverPairs
import Aleph.«0.2.4.0.7.ObservationCompat»

/-!
# Aleph.«0.2.4.0.8.ObserverPairsCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ObserverPairsCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Check the maintained proofs at the literal frozen signatures. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.ObserverPairsCompat

open OmegaCodexEschaton.ObservationCompat (ofFrozen)
open OmegaCodexEschaton.ObserverPairs

theorem frozen_mod : type_of% @ObsDescent.descendMod_exists_iff :=
  fun O f S => descendMod_exists_iff (ofFrozen O) f S

theorem frozen_pair : type_of% @ObsDescent.pair_descend_exists_iff :=
  fun O f g => pair_descend_exists_iff (ofFrozen O) f g

theorem frozen_pair_blocked : type_of% @ObsDescent.view_descends_pair_blocked := by
    intro X R Y Z O f g hf x y hxy hg
    exact view_descends_pair_blocked (ofFrozen O) f g hf hxy hg

theorem frozen_delta_mod : type_of% @ObsDescent.deltaDescendMod_exists_iff :=
  fun O S => deltaDescendMod_exists_iff (ofFrozen O) S

theorem frozen_collapse : ofFrozen ObsDescent.collapseAllObs = collapseAllObs := rfl

theorem frozen_own {X R : Type} (O : DiffInterface.DiffObs X R) :
    ObsDescent.DeltaConstant O ↔ DeltaConstant (ofFrozen O) := Iff.rfl

/-! A live input and a dormant input report false. Only the dormant input
changes its report. Identity and the displayed update obey all five StageMaps fields. -/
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
  exact Bool.noConfusion (ObsDescent.obsQuotient_exact stage.obs hq)

#print axioms frozen_mod
#print axioms frozen_pair
#print axioms frozen_pair_blocked
#print axioms frozen_delta_mod
#print axioms frozen_collapse
#print axioms frozen_own
#print axioms report
#print axioms update
#print axioms stage
#print axioms maps
#print axioms live_preservation_without_global_factor

end OmegaCodexEschaton.ObserverPairsCompat
