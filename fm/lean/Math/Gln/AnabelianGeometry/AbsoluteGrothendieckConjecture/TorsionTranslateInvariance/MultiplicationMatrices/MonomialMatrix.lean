import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.PowerBound

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {p h n : ℕ} [Fact p.Prime]
  (ξ : Fin n → Fin h → ℤ_[p]) (π : Fin h → Fin n → Fin n) {r : ℝ}

def monomialMulMatrix (β : (Fin h → ℤ_[p]) → CC) (I : Fin h →₀ ℕ) : Matrix (Fin n) (Fin n) (PowerSeries CC) :=
  (List.ofFn fun i => (expMulMatrix ξ π β i - 1) ^ (I i)).prod

variable {ξ π}

theorem monomialMulMatrix_spec (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : 0 < r) (hes : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y))
    {β : (Fin h → ℤ_[p]) → CC} (hadd : ∀ x y, β (x + y) = β x + β y)
    (hind : ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (β (ξ i)) * g i = 0 → g = 0)
    (hb : ∀ i b, r * ‖β (translateSubRepresentative ξ π i b)‖ < expConvergenceRadius p) {l : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hRq : (p : ℝ)⁻¹ ≤ R ^ (p ^ l))
    (hy : ∀ i, r * ‖((p ^ l : ℕ) : CC) * β (Pi.single i 1)‖ ≤ expConvergenceRadius p / p) (I : Fin h →₀ ℕ) :
    MatrixGaussNormLe r (∏ i, (p * R ^ (I i))) (monomialMulMatrix ξ π β I) ∧ MatrixConvergesOn r (monomialMulMatrix ξ π β I) ∧
      IsMultiplicationMatrix (fun a => β (ξ a)) (∏ i, (es (β (Pi.single i 1)) - 1) ^ (I i)) (monomialMulMatrix ξ π β I) := by
  have hq : 0 < p ^ l := pow_pos (Fact.out : p.Prime).pos l
  have h1 : ∀ i, MatrixGaussNormLe r 1 (expMulMatrix ξ π β i - 1) := fun i => by
    simpa using matrixBound_sub hr.le (MB_one_translationMatrix hp hr.le i fun b => (hb i b).le) matrixBound_one₂
  refine ⟨?_, ?_, ?_⟩
  · refine matrixBound_list_prod hr.le _ (fun i => by positivity) _ fun i => ?_
    exact MB_pow_of_MB_pow_inv hr.le hR0 hR1 hq hRq (h1 i) (MB_translationMatrix_sub_one_pow hp hr hadd hes hind i (hb i) l (hy i)) (I i)
  · exact mc_prod hr.le _ fun i => mc_pow hr.le (mc_sub hr.le (matrixConvergesOn_expMulMatrix hes i (hb i)) mc_one) _
  · exact isMultiplicationMatrix_prod _ _ fun i => isMultiplicationMatrix_pow (isMultiplicationMatrix_sub (isMultiplicationMatrix_expMulMatrix hadd i) isMultiplicationMatrix_one) _

theorem monomialMulMatrix_sub_bound (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hr : 0 < r) {β0 β1 : (Fin h → ℤ_[p]) → CC} {δ : ℝ}
    (hb0 : ∀ i b, r * ‖β0 (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p) (hb1 : ∀ i b, r * ‖β1 (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p)
    (hd : ∀ i b, r * ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p)
    (hδ : ∀ i b, r * ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖ / expConvergenceRadius p ≤ δ) (hδ0 : 0 ≤ δ)
    (I : Fin h →₀ ℕ) : MatrixGaussNormLe r δ (monomialMulMatrix ξ π β1 I - monomialMulMatrix ξ π β0 I) := by
  have h1 : ∀ (β : (Fin h → ℤ_[p]) → CC), (∀ i b, r * ‖β (translateSubRepresentative ξ π i b)‖ ≤ expConvergenceRadius p) →
      ∀ i, MatrixGaussNormLe r 1 (expMulMatrix ξ π β i - 1) := fun β hb i => by
    simpa using matrixBound_sub hr.le (MB_one_translationMatrix hp hr.le i fun b => hb i b) matrixBound_one₂
  refine matrixBound_list_prod_sub hr.le hδ0 _ _ (fun i => by simpa using matrixBound_pow₂ hr.le zero_le_one (h1 β1 hb1 i) (I i))
    (fun i => by simpa using matrixBound_pow₂ hr.le zero_le_one (h1 β0 hb0 i) (I i)) fun i => ?_
  refine matrixBound_pow_sub_pow hr.le hδ0 (h1 β1 hb1 i) (h1 β0 hb0 i) ?_ (I i)
  rw [sub_sub_sub_cancel_right]
  exact MB_translationMatrix_sub hp hr.le i (hb0 i) (hd i) (hδ i) hδ0

theorem monomialMulMatrix_map_constantCoeff_eq (β0 β1 : (Fin h → ℤ_[p]) → CC) (I : Fin h →₀ ℕ) :
    (monomialMulMatrix ξ π β1 I).map PowerSeries.constantCoeff = (monomialMulMatrix ξ π β0 I).map PowerSeries.constantCoeff := by
  simp only [monomialMulMatrix, ← RingHom.mapMatrix_apply, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply, expMulMatrix_map_constantCoeff]
end

end
end AbsoluteGrothendieck.W72.Mult
