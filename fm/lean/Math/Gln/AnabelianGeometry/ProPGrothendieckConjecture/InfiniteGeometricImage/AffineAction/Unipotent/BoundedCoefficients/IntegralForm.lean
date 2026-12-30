import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.BoundedCoefficients.Words

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
theorem exists_integral_shiftsPlane_unipotent : ForallSurfaceGroups fun p _ Y => ∀ G (s t : MulAut Y.Q) U α β x a, IsOpenCharacteristicSubgroup U → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t → Tq G s U t α β x a → (∀ ψ : U →* ℂ_[p], Continuous ψ → (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCocycles (.zpowers t) ψ) →
    ∃ x a, (∀ y, x y ∈ (zC p).range) ∧ Tq G s U t α β x a ∧ A.ShiftsPlane U x a t ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → ψ y = 1) → IsUnipotentOnCoset x ψ t := fun _ _ _ _ _ _ _ _ _ _ _ cr ss st tq un =>
  let ⟨_, _, xz, tq⟩ := exists_smul_integral_scaling cr.1 ss st tq
  have sh := Sf_of_Pn cr st.1 tq.1 tq.2.1
  ⟨_, _, xz, tq, sh, fun _ => Uc_of_Un cr st.1 tq.1.1 (fun y m => (sh.choose_spec y m).1) fun ψ a b => un ψ a fun y z => b y (by simp [z])⟩
end ProPGrothendieck.SO.A.U
