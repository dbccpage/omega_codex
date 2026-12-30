import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.EigenvalueComparison

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime]
section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R n : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {ξ : Fin n → Fin h → ℤ_[p]}

theorem exponentials_independent_of_sys (hFun : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : Lin io β) (hr : 0 < r) (ha : ∃ a : CC, ‖a‖ = r)
    (hs : Sys β r ξ) : cmInd (fun i => β (ξ i)) r :=
  fun g hg h0 => (hFun CC io h β hio hL).2.2.1 r n (fun i => β (ξ i)) g hr ha hg (fun i j hij => hs.2 i j hij) h0

theorem coordinateSum_holR_es (a : Fin h → ℤ_[p]) : IsHolomorphicOverRadius β r (es (β a)) :=
  ⟨{a}, fun _ => 1, by simp, fun _ _ => conv_one⟩

theorem exists_isMatrixInExpBasis_of_hol (hFun : FunAuxiliaryStatement p) (hGen : Gen_Cut p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : Lin io β) (hr : 0 < r)
    (hs : Sys β r ξ) (F : Matrix (Fin R) (Fin R) (PowerSeries CC)) (hF : ∀ u v, Hol β (F u v)) :
    ∃ M, isMatrixInExpBasis (fun i => β (ξ i)) r F M := by
  refine exists_isMatrixInExpBasis (P := IsHolomorphicOverRadius β r) ((hGen CC io h β hio hL).2 r n ξ hr hs) fun u v b => ?_
  exact ((hFun CC io h β hio hL).1 r hr _ _ (hF u v r hr) (coordinateSum_holR_es (ξ b))).2.1

theorem eigen_equation_entry_of_isEig {T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hE : ∀ i, IsEig β T' (x i) (w i)) (u i : Fin R) :
    PowerSeries.X * PowerSeries.derivative (R := CC) ((Matrix.of w).transpose u i) + (T' * (Matrix.of w).transpose) u i =
      (1 + PowerSeries.C (x i) * PowerSeries.X) * (Matrix.of w).transpose u i := by
  have := (hE i).2 u
  simp only [ThetaConnection, Matrix.mulVec, dotProduct] at this
  simpa [Matrix.mul_apply] using this

theorem exists_expBasis_eigenvector_matrices (hFun : FunAuxiliaryStatement p) (hGen : Gen_Cut p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : Lin io β) (hr : 0 < r)
    (ha : ∃ a : CC, ‖a‖ = r) (hs : Sys β r ξ) {T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC}
    {w : Fin R → Fin R → PowerSeries CC} (hSp : Split p β T' x w)
    {MT : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (hMT : isMatrixInExpBasis (fun i => β (ξ i)) r T' MT) :
    ∃ MW MA1 MA2 : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC), EntriesConvergeOn r MW ∧ EntriesConvergeOn r MA1 ∧ EntriesConvergeOn r MA2 ∧
      MT = MW * MA1 ∧ (PowerSeries.X : PowerSeries CC) • (1 : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)) =
        MW * MA2 ∧ cmEig MW MT (fun k => β (ξ k.1)) (fun l => x l.2 + β (ξ l.1)) ∧
      isMatrixInExpBasis (fun i => β (ξ i)) r (Matrix.of w).transpose MW := by
  obtain ⟨-, -, hEig, A1, A2, hA, hTA, hSA⟩ := hSp
  have hI := exponentials_independent_of_sys hFun hio hL hr ha hs
  obtain ⟨MW, hW⟩ := exists_isMatrixInExpBasis_of_hol hFun hGen hio hL hr hs (R := R) (Matrix.of w).transpose fun u i => (hEig i).1 u
  obtain ⟨MA1, h1⟩ := exists_isMatrixInExpBasis_of_hol hFun hGen hio hL hr hs A1 fun u v => (hA u v).1
  obtain ⟨MA2, h2⟩ := exists_isMatrixInExpBasis_of_hol hFun hGen hio hL hr hs A2 fun u v => (hA u v).2
  refine ⟨MW, MA1, MA2, hW.1, h1.1, h2.1, ?_, ?_, eigen_equation_in_expBasis hI hr x hW hMT (eigen_equation_entry_of_isEig hEig), hW⟩
  · exact isMatrixInExpBasis_unique hI hr.le hMT (hTA ▸ isMatrixInExpBasis_mul hr.le hW h1)
  · exact isMatrixInExpBasis_unique hI hr.le (isMatrixInExpBasis_X_smul hr.le isMatrixInExpBasis_one) (hSA ▸ isMatrixInExpBasis_mul hr.le hW h2)

def coordinateSumMatrix (n R : ℕ) : Matrix (Fin R) (Fin n × Fin R) CC := fun u k => if u = k.2 then 1 else 0

theorem coordinateSumMatrix_mul_constantCoeff_eq_ev0 {w : Fin R → Fin R → PowerSeries CC} {MW : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)}
    {y : Fin n → CC} (hW : isMatrixInExpBasis y r (Matrix.of w).transpose MW) (b : Fin n) (i : Fin R) :
    (fun u => ((coordinateSumMatrix n R : Matrix (Fin R) (Fin n × Fin R) CC) * MW.map PowerSeries.constantCoeff) u (b, i)) = ev0 (w i) := by
  funext u
  rw [ev0, show w i u = (Matrix.of w).transpose u i from rfl, constantCoeff_eq_sum_of_isMatrixInExpBasis hW u i b]
  simp only [coordinateSumMatrix, Matrix.mul_apply, Matrix.map_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq]

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
