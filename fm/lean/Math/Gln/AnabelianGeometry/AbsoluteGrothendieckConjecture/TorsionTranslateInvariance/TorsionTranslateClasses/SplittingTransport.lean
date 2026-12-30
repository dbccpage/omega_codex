import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.TranslationRingHom

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ}

theorem hol_one_matrix (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) (i j : Fin R) : Hol β ((1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) i j) := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]; exact (holSeriesSubring hF hio hβ).one_mem
  · rw [Matrix.one_apply_ne hij]; exact (holSeriesSubring hF hio hβ).zero_mem

theorem split_map_ringHom (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : Lin io β) (τ : PowerSeries CC → PowerSeries CC)
    (hτ : ∀ f, Hol β f → Hol β (τ f) ∧ τ (PowerSeries.derivative (R := CC) f) = PowerSeries.derivative (R := CC) (τ f) ∧
      ∀ g, Hol β g → τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g)
    (hX : τ PowerSeries.X = PowerSeries.X) (hCc : ∀ c, τ (PowerSeries.C c) = PowerSeries.C c)
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hS : Split p β T x w) : Split p β (T.map τ) x (fun i r => τ (w i r)) := by
  obtain ⟨hT, ⟨C, hC, eC⟩, heig, A1, A2, hA, e1, e2⟩ := hS
  have t1 : τ 1 = 1 := by simpa using hCc 1
  have t0 : τ 0 = 0 := by simpa using hCc 0
  have h1T : ∀ i j, Hol β ((1 - T) i j) := fun i j => by
    rw [Matrix.sub_apply]; exact (holSeriesSubring hF hio hβ).sub_mem (hol_one_matrix hF hio hβ i j) (hT i j)
  have hW : ∀ i j, Hol β ((Matrix.of w).transpose i j) := fun i j => (heig j).1 i
  refine ⟨fun i j => (hτ _ (hT i j)).1, ⟨C.map τ, fun i j => (hτ _ (hC i j)).1, ?_⟩, fun i => ?_,
    A1.map τ, A2.map τ, fun i j => ⟨(hτ _ (hA i j).1).1, (hτ _ (hA i j).2).1⟩, ?_, ?_⟩
  · have e := congrArg (fun M => Matrix.map M τ) eC
    rwa [matrix_map_mul_of_hol hF hio hβ τ hτ hCc _ _ h1T hT, matrix_map_one_sub_of_hol hF hio hβ τ hτ hCc T hT,
      map_X_smul_matrix hF hio hβ τ hτ hX hCc C hC] at e
  · have hw := (heig i).1
    refine ⟨fun r => (hτ _ (hw r)).1, fun r => ?_⟩
    have hD : Hol β (PowerSeries.derivative (R := CC) (w i r)) := (hol_add_mul_derivative hF hio hβ (hw r) (hw r)).2.2
    have hXD := (hol_add_mul_derivative hF hio hβ (translationRingHom_hol_X hβ) hD).2.1
    have hTw : ∀ j, Hol β (T r j * w i j) := fun j => (hol_add_mul_derivative hF hio hβ (hT r j) (hw j)).2.1
    have hs : Hol β (∑ j, T r j * w i j) := (holSeriesSubring hF hio hβ).sum_mem fun j _ => hTw j
    have hCX := (hol_add_mul_derivative hF hio hβ (hol_C hβ (x i)) (translationRingHom_hol_X hβ)).2.1
    have h1 : Hol β (1 + PowerSeries.C (x i) * PowerSeries.X) := (holSeriesSubring hF hio hβ).add_mem
      (holSeriesSubring hF hio hβ).one_mem hCX
    have e := congrArg τ ((heig i).2 r)
    simp only [ThetaConnection, Matrix.mulVec, dotProduct] at e ⊢
    rw [((hτ _ hXD).2.2 _ hs).1, ((hτ _ (translationRingHom_hol_X hβ)).2.2 _ hD).2, hX, (hτ _ (hw r)).2.1,
      translation_map_sum hF hio hβ τ hτ hCc _ _ hTw, ((hτ _ h1).2.2 _ (hw r)).2,
      ((hτ _ ((holSeriesSubring hF hio hβ).one_mem)).2.2 _ hCX).1, t1, ((hτ _ (hol_C hβ (x i))).2.2 _ (translationRingHom_hol_X hβ)).2,
      hCc, hX] at e
    rw [← e]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (((hτ _ (hT r j)).2.2 _ (hw j)).2).symm
  · rw [e1]; exact matrix_map_mul_of_hol hF hio hβ τ hτ hCc _ _ hW fun i j => (hA i j).1
  · have e := congrArg (fun M => Matrix.map M τ) e2
    rw [map_X_smul_matrix hF hio hβ τ hτ hX hCc _ (hol_one_matrix hF hio hβ), Matrix.map_one τ t0 t1,
      matrix_map_mul_of_hol hF hio hβ τ hτ hCc _ _ hW fun i j => (hA i j).2] at e
    exact e

end
end AbsoluteGrothendieck.W72.U
