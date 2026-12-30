import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ConstantClasses.CuspOfClassZero
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cusp_space_eq_span_cusp_vector_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g : ℕ}
    {α β : Fin g → M.up.V} {y : Fin 1 → M.up.V} (hM : MarkSys p α β y) (hCs : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y)
    (hE : ∀ r, ThetaConnection z.T (fun r => onZ z.G.io z.β (M.D (y 0) r)) r = onZ z.G.io z.β (M.D (y 0) r)) {x : z.G.CC}
    (hne : ¬ Eqv z.β 0 x) : z.CuspSectionSpace x = ⊥ ∧ (∀ r, Hol z.β (onZ z.G.io z.β (M.D (y 0) r))) ∧
      ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ →
        z.Cv ψ = Submodule.span z.G.CC {fun r => val z.β ψ (onZ z.G.io z.β (M.D (y 0) r))} := by
  obtain ⟨-, -, -, -, -, -, -, hz⟩ := (hCu X M).2 _ 1 α β y hM hCs
  obtain ⟨a, t, H, xc, w, -, -, hw, -, hK, hli, -, hCv, hx⟩ := hz z
  have hw0 : w 0 = fun r => onZ z.G.io z.β (M.D (y 0) r) := funext (hw 0)
  obtain ⟨⟨h1, h2⟩, -⟩ := (((hC X M z).2.2.2.2.2.2.1 (xc 0)).2.1 _).mp (hK 0).1
  have hx0 : xc 0 = 0 := by
    by_contra hc
    refine hli.ne_zero 0 (funext fun r => ?_)
    have h3 := h2 r
    rw [hw0, hE r, ← hw 0 r] at h3
    have h4 : PowerSeries.C (xc 0) * PowerSeries.X * w 0 r = 0 := by
      rw [hw0] at h3 ⊢
      simp only [← hw 0] at h3 ⊢
      linear_combination -h3
    refine (mul_eq_zero.mp h4).resolve_left (mul_ne_zero ?_ PowerSeries.X_ne_zero)
    exact fun h => hc (by simpa using congrArg PowerSeries.constantCoeff h)
  refine ⟨?_, fun r => hw 0 r ▸ h1 r, fun ψ hψ => ?_⟩
  · rw [(hx x).1, Submodule.span_eq_bot]
    rintro v ⟨f, hf, -⟩
    rw [Subsingleton.elim f 0, hx0] at hf
    exact absurd hf hne
  · rw [(hCv ψ hψ).1, Set.range_unique]
    simp only [hw]
    rfl

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ce
