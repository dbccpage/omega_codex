import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalTatePairing

namespace ArtinSoluble.Tate

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} {A R X ι : Type} [CommRing A] [CA.IsCNL A] [AddCommGroup X]
  [Module A X] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]

theorem IsTateTwistTwoCocycle.localInvariantCoeff_eq_inv {c : Loc K.toSubgroup w → Loc K.toSubgroup w → X} (h : IsTateTwistTwoCocycle A c) : localInvariantCoeff A c = LocalPair.inv A c := by
  obtain ⟨x, e, hx⟩ := h.spec
  have := Module.Finite.iff_fg.2 h.cont.fg_span
  have key : ∀ (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N] (c : Loc K.toSubgroup w → Loc K.toSubgroup w → N) x,
      HasInv A c x → x = Classical.epsilon fun y : N => ∀ n : ℕ, (Ring.jacobson A ^ n • ⊤ : Submodule A N).mkQ y =
        LocalPair.dinv fun a b => Submodule.mkQ _ (c a b) := fun N _ _ _ c x hx =>
    have k := fun n => (hx _ (Submodule.mkQ _) n (killed_quot A N n)).symm
    (IsHausdorff.eq_iff_smodEq (I := Ring.jacobson A)).2 fun n => (k n).trans
      (Classical.epsilon_spec (p := fun y : N => ∀ n : ℕ, (Ring.jacobson A ^ n • ⊤ : Submodule A N).mkQ y =
        LocalPair.dinv fun a b => Submodule.mkQ _ (c a b)) ⟨x, k⟩ n).symm
  rw [← e, key _ _ x hx]; rfl

theorem IsTate.pair_eq {r r' : MatRep (Loc K.toSubgroup w) ι R} (t : IsTate A r r') {h h'} (hh : IsContCocycle A r.lin ∅ h)
    (hh' : IsContCocycle A r'.lin ∅ h') : Tate.pair A h h' = LocalPair.pair A h h' :=
  (t.isC2_cup hh hh').localInvariantCoeff_eq_inv.trans (congrArg _ (funext₂ fun _ _ => md_eq_dotProduct (A := A) _ _))

end ArtinSoluble.Tate
