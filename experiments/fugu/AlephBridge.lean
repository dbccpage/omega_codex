import One.TOEV0
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.4.1.2.0.RelativeClocks»
import Aleph.«0.4.4.0.9.Bridge»
import Aleph.«0.6.4.2.1.LpBell»
import Aleph.«1.2.0.0.55.CoherentPreparations»

/-! Optional cross-package replay. Keep the paper independent of the fm Lake
project. The two packages share the compiler version. AuthorityEffect: None. -/
namespace Aleph.TOECrosscheck
open CyclePeriod RelativeClocks
set_option autoImplicit false

theorem loss {X R Q : Type} (p : X → R) (q : X → Q) (a b : X)
    (h : One.Kernel.O p q a b) : ¬ Obstruction.Factors p q :=
  Obstruction.O_blocks_factors p q (a := a) (b := b) h

theorem paid_orientation (a b : Bool) (h : a ≠ b) : (!a,!b) ≠ (a,b) :=
  _root_.Bridge.no_swap_fixed_offdiag_pair a b h

theorem triangle (g : C1) (shift : C0) :
    One.LocalCuts.fits (period (rebase g shift)) 0 ↔ IsExact g := by
  rw [One.LocalCuts.fits_iff, period_rebase, Int.sub_zero, exact_iff_period_zero]

open Aleph.Discovery.Cogops.LpBell

-- Equal CHSH values leave the four setting-dependent distributions unresolved.
theorem same_score :
    correlator false false + correlator false true +
      correlator true false - correlator true true = 14/5 ∧
    One.FiniteTests.score One.FiniteTests.corr = 70 ∧
    fullSupportCell false false false false ≠ 40/100 := by
  refine ⟨fullSupport_chsh, by decide, ?_⟩
  simp [fullSupportCell] <;> grind

open OmegaCodex.Cosmos.CoherentPreparations
open RationalQubitCarrier

theorem context_split :
    Obstruction.O (fun d => read d zEffect) (fun d => read d plusEffect)
      plusState minusState := by
  refine ⟨agree_on_z.1.trans agree_on_z.2.symm, ?_⟩
  rw [separated_by_plus.1, separated_by_plus.2]
  decide +kernel

#print axioms loss
#print axioms triangle
#print axioms same_score
#print axioms context_split
end Aleph.TOECrosscheck
