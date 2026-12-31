import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.HolomorphicSubring

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R : ℕ}

theorem translationRingHom_hol_X {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} (hβ : Lin io β) :
    Hol β (PowerSeries.X : PowerSeries CC) := fun r _ =>
  ⟨{0}, fun _ => PowerSeries.X, by simp [lin_zero_eq_zero hβ, expSeries_zero₅], fun _ _ => conv_X⟩

section
variable (hF : FunAuxiliaryStatement p) {io : ℂ_[p] →+* CC} (hio : ∀ a, ‖io a‖ = ‖a‖) {β : (Fin h → ℤ_[p]) → CC}
  (hβ : Lin io β) (τ : PowerSeries CC → PowerSeries CC)
  (hτ : ∀ f, Hol β f → Hol β (τ f) ∧ τ (PowerSeries.derivative (R := CC) f) = PowerSeries.derivative (R := CC) (τ f) ∧
    ∀ g, Hol β g → τ (f + g) = τ f + τ g ∧ τ (f * g) = τ f * τ g)
  (hX : τ PowerSeries.X = PowerSeries.X) (hCc : ∀ c, τ (PowerSeries.C c) = PowerSeries.C c)
include hF hio hβ hτ hCc

def holSubringHom : holSeriesSubring hF hio hβ →+* PowerSeries CC where
  toFun f := τ f.1
  map_one' := by simpa using hCc 1
  map_mul' f g := ((hτ f.1 f.2).2.2 g.1 g.2).2
  map_zero' := by simpa using hCc 0
  map_add' f g := ((hτ f.1 f.2).2.2 g.1 g.2).1

theorem translation_map_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries CC) (hf : ∀ i, Hol β (f i)) :
    τ (∑ i ∈ s, f i) = ∑ i ∈ s, τ (f i) := by
  have := map_sum (holSubringHom hF hio hβ τ hτ hCc) (fun i => (⟨f i, hf i⟩ : holSeriesSubring hF hio hβ)) s
  have e : (holSeriesSubring hF hio hβ).subtype (∑ i ∈ s, (⟨f i, (mem_holSeriesSubring hF hio hβ).2 (hf i)⟩ : holSeriesSubring hF hio hβ)) =
      ∑ i ∈ s, f i := by
    rw [map_sum]; rfl
  calc τ (∑ i ∈ s, f i) = holSubringHom hF hio hβ τ hτ hCc
        (∑ i ∈ s, (⟨f i, (mem_holSeriesSubring hF hio hβ).2 (hf i)⟩ : holSeriesSubring hF hio hβ)) := by rw [← e]; rfl
    _ = _ := this

theorem matrix_map_mul_of_hol (M N : Matrix (Fin R) (Fin R) (PowerSeries CC)) (hM : ∀ i j, Hol β (M i j))
    (hN : ∀ i j, Hol β (N i j)) : (M * N).map τ = M.map τ * N.map τ := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [translation_map_sum hF hio hβ τ hτ hCc _ _ fun k => (hol_add_mul_derivative hF hio hβ (hM i k) (hN k j)).2.1]
  exact Finset.sum_congr rfl fun k _ => ((hτ _ (hM i k)).2.2 _ (hN k j)).2

theorem matrix_map_one_sub_of_hol (M : Matrix (Fin R) (Fin R) (PowerSeries CC)) (hM : ∀ i j, Hol β (M i j)) :
    (1 - M).map τ = 1 - M.map τ := by
  refine Matrix.ext fun i j => ?_
  have := map_sub (holSubringHom hF hio hβ τ hτ hCc)
    (⟨(1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) i j, by
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; exact (holSeriesSubring hF hio hβ).one_mem
      · rw [Matrix.one_apply_ne hij]; exact (holSeriesSubring hF hio hβ).zero_mem⟩ : holSeriesSubring hF hio hβ) ⟨M i j, hM i j⟩
  have t1 : τ 1 = 1 := by simpa using hCc 1
  have t0 : τ 0 = 0 := by simpa using hCc 0
  by_cases hij : i = j
  · simpa [holSubringHom, hij, Matrix.one_apply, t1] using this
  · simpa [holSubringHom, hij, Matrix.one_apply, t0] using this

include hX in
theorem map_X_smul_matrix (M : Matrix (Fin R) (Fin R) (PowerSeries CC)) (hM : ∀ i j, Hol β (M i j)) :
    ((PowerSeries.X : PowerSeries CC) • M).map τ = (PowerSeries.X : PowerSeries CC) • M.map τ := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [((hτ _ (translationRingHom_hol_X hβ)).2.2 _ (hM i j)).2, hX]

end
end
end AbsoluteGrothendieck.W72.U
