import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.ClassZeroCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cusp_spaces_eq_span_singleton_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g : ℕ}
    {α β : Fin g → M.up.V} {y : Fin 1 → M.up.V} (hM : MarkSys p α β y) (hCs : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.P.x M.up.V y)
    (hE : ∀ r, ThetaConnection z.T (fun r => onZ z.G.io z.β (M.D (y 0) r)) r = onZ z.G.io z.β (M.D (y 0) r)) {x : z.G.CC}
    (hne : ¬ Eqv z.β 0 x) : z.CuspSections₂ x = ⊥ ∧ (∀ r, Hol z.β (onZ z.G.io z.β (M.D (y 0) r))) ∧
      z.C = Submodule.span (PowerSeries z.G.CC) {fun r => onZ z.G.io z.β (M.D (y 0) r)} ∧
      ∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ →
        z.Cv ψ = Submodule.span z.G.CC {fun r => val z.β ψ (onZ z.G.io z.β (M.D (y 0) r))} := by
  obtain ⟨-, -, -, -, -, -, -, hz⟩ := (hCu X M).2 _ 1 α β y hM hCs
  obtain ⟨a, t, H, xc, w, -, -, hw, -, hK, hli, hCC, hCv, hx⟩ := hz z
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
  refine ⟨?_, fun r => hw 0 r ▸ h1 r, by rw [hCC, Set.range_unique, ← hw0]; rfl, fun ψ hψ => ?_⟩
  · rw [(hx x).1, Submodule.span_eq_bot]
    rintro v ⟨f, hf, -⟩
    rw [Subsingleton.elim f 0, hx0] at hf
    exact absurd hf hne
  · rw [(hCv ψ hψ).1, Set.range_unique]
    simp only [hw]
    rfl

theorem exists_cusp_line_eigL_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) (hGr : ClosedSurfaceClasses.Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hDi : EigensectionDictionaryAtEveryPrime p) {X : CtxAtEveryPrime p}
    {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g : ℕ} {α β : Fin g → M.up.V} {y : Fin 1 → M.up.V} (hM : IsMarkedOneCuspModuleAtEveryPrime M g α β y)
    {c : Fin M.FreeModuleRank₂ → PowerSeries z.G.CC} (hc : c = fun r => onZ z.G.io z.β (M.D (y 0) r))
    (hE : ∀ r, ThetaConnection z.T0 c r = c r) {x : z.G.CC} (hne : ¬ Eqv z.β 0 x) : z.CuspSections₂ x = ⊥ ∧ (∀ r, Hol z.β (c r)) ∧
      z.C = Submodule.span (PowerSeries z.G.CC) {c} ∧
      (∀ ψ : AddChar M.B z.G.CC, Tors z.β ψ → z.Cv ψ = Submodule.span z.G.CC {fun r => val z.β ψ (c r)}) ∧
      ∀ x', ∀ v ∈ z.K x', IsHolomorphicEigencycleModulo z.β z.T0 M.δ c x' v := by
  have h1 : z.T *ᵥ c = z.T0 *ᵥ c :=
    (hGr X.P M.up M.up z.up LinearMap.id z.β le_rfl (fun _ _ => rfl) rfl).1.2.1 c
      ⟨1, one_ne_zero, Submodule.smul_mem _ _ (Submodule.subset_span ⟨y 0, hM.rad, hc.symm⟩)⟩
  subst hc
  obtain ⟨h2, h3, h4, h5⟩ := cusp_spaces_eq_span_singleton_atEveryPrime hC hCu z hM.mark hM.cusp (fun r => by rw [ThetaConnection, h1]; exact hE r) hne
  refine ⟨h2, h3, h4, h5, fun x' v hv => ?_⟩
  obtain ⟨h6, h7⟩ := (((hC X M z).2.2.2.2.2.2.1 x').2.1 v).mp hv
  have h8 := (hDi X M z x').1 v hv
  rw [h4, Submodule.mem_span_singleton] at h8
  obtain ⟨a, ha⟩ := h8
  exact ⟨h6.1, h7, by rw [← ha, wedge_smul_right, wedge_self_eq_zero, smul_zero]⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
