import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.CauchyPowerSeries

open Finset
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SymmetricFunctionUniqueness
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Proofs₂.SymmetricGeneratingFunctions

theorem main : PieriFunctionUniqueness := by
  intro n a s p s0
  have h := (generated_pad_of_pieri le_rfl p).uq0 ((pad_apply_zero _ s).trans s0)
  have up : ∀ (N : ℕ) l, Antitone l → s (l + fun _ => (N : ℤ)) = 0 → s l = 0 := fun N => by
    induction N with
    | zero => exact fun l _ e => (congrArg s (add_zero l)).symm.trans e
    | succ N ih =>
      refine fun l an e => ih l an ?_
      have r := p.rule (l + fun _ => (N : ℤ)) (an.add antitone_const) n le_rfl
      rw [show powersetCard n (univ : Finset (Fin n)) = {univ} by simpa using powersetCard_self (univ : Finset (Fin n)),
        sum_singleton, show a.esymm n = a.prod by rw [← p.card, Multiset.esymm, Multiset.powersetCard_self]; simp] at r
      exact (mul_eq_zero.1 (r.symm.trans (Eq.trans (congrArg s (funext fun j => by simp [add_assoc])) e))).resolve_left p.ne
  funext l
  by_cases an : Antitone l
  swap; · exact p.zero l an
  refine up (∑ j, (l j).natAbs) l an (Eq.trans ?_ (h fun j => (l j + (∑ j, (l j).natAbs : ℕ)).toNat))
  rw [pd, if_pos fun j d => absurd j.2 d.not_gt]
  refine congrArg s (funext fun j => (Int.toNat_of_nonneg ?_).symm)
  have := single_le_sum (f := fun j => (l j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
  show 0 ≤ l j + ((∑ j, (l j).natAbs : ℕ) : ℤ)
  omega

end GeneralLinearForms.Proofs₂.SymmetricFunctionUniqueness
