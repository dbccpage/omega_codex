import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.TrivialCharacterIndicator

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}

def eulerOnConvergentSeries (N : Matrix (Fin h) (Fin h) ℂ_[p]) (g : openDiscConvergentSubring p h) : openDiscConvergentSubring p h := ⟨LogarithmicVectorField p N g, discEuler_mem_H N g.2⟩
def convergentConnectionMatrix (H : IsCuspSplittingData p n act N U T δ ρ lam) : Matrix (Fin R) (Fin R) (openDiscConvergentSubring p h) :=
  Matrix.of fun i j => ⟨T i j, fun r hr => H.T_hol r hr i j⟩

theorem constantCoeff_EA_eq_zero (g : padicComplexPowerSeries p h) : MvPowerSeries.constantCoeff (LogarithmicVectorField p N g) = 0 := by
  simp [LogarithmicVectorField, cc_log]
theorem torsionEval_eulerOnConvergentSeries {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (g : openDiscConvergentSubring p h) : pjE hζ (eulerOnConvergentSeries N g) = 0 := by
  rw [torsionEval_apply, eulerOnConvergentSeries, shift_discEuler_comm N hζ g.2, constantCoeff_EA_eq_zero]

theorem boundaryRowMatrix_mul_cuspVectorMatrix (H : IsCuspSplittingData p n act N U T δ ρ lam) : boundaryRowMatrix δ * cuspVectorMatrix ρ = 0 := by
  ext1 a k
  have := congrArg pjZ (H.d_ρ k)
  rw [dZ, map_sum, map_zero] at this
  simp only [Matrix.mul_apply, boundaryRowMatrix, cuspVectorMatrix, Matrix.of_apply, Matrix.zero_apply, ← this, map_mul, mul_comm]
theorem boundaryRowMatrix_mul_convergentConnectionMatrix (H : IsCuspSplittingData p n act N U T δ ρ lam) : boundaryRowMatrix δ * convergentConnectionMatrix H = (boundaryRowMatrix δ).map (eulerOnConvergentSeries N) := by
  ext1 a r
  refine Subtype.ext ?_
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  exact (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans (H.d_th r)
theorem theta_cuspVectorMatrix_eq (H : IsCuspSplittingData p n act N U T δ ρ lam) : ∃ a : Fin f → Fin h → ℂ_[p],
    (cuspVectorMatrix ρ).map (eulerOnConvergentSeries N) + convergentConnectionMatrix H * cuspVectorMatrix ρ = cuspVectorMatrix ρ + cuspVectorMatrix ρ * diagonal fun k => ∑ j, convergentConstantHom (a k j) * convergentLogOneAddVariable j := by
  choose a ha using H.ρ_th
  refine ⟨a, Matrix.ext fun r k => Subtype.ext ?_⟩
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Subring.coe_add, Subring.coe_mul, AddSubmonoidClass.coe_finset_sum]
  refine (ha k r).trans ?_
  rw [add_mul, one_mul, mul_comm]
  rfl

theorem torsion_fibre_sq_sub_eq_mul_boundaryRowMatrix (H : IsCuspSplittingData p n act N U T δ ρ lam) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (L : Matrix (Fin f) (Fin R) ℂ_[p])
    (hL : (cuspVectorMatrix ρ).map (pjE hζ) * L * (cuspVectorMatrix ρ).map (pjE hζ) = (cuspVectorMatrix ρ).map (pjE hζ)) :
    ∃ c : Matrix (Fin R) Unit ℂ_[p], (1 - (cuspVectorMatrix ρ).map (pjE hζ) * L) *
      ((convergentConnectionMatrix H).map (pjE hζ) * (convergentConnectionMatrix H).map (pjE hζ) - (convergentConnectionMatrix H).map (pjE hζ)) = c * (boundaryRowMatrix δ).map (pjE hζ) := by
  obtain ⟨y, hy⟩ := H.jd ζ hζ
  obtain ⟨q, v, w, hw, hsp, hei⟩ := hy 0
  have e0 : ∀ {α β : Type} (M : Matrix α β (openDiscConvergentSubring p h)), (M.map (eulerOnConvergentSeries N)).map (pjE hζ) = 0 := fun M =>
    Matrix.ext fun _ _ => torsionEval_eulerOnConvergentSeries hζ _
  have dW := congrArg (·.map (pjE hζ)) (boundaryRowMatrix_mul_cuspVectorMatrix H)
  have dT := congrArg (·.map (pjE hζ)) (boundaryRowMatrix_mul_convergentConnectionMatrix H)
  obtain ⟨a, TW⟩ := theta_cuspVectorMatrix_eq H
  replace TW := congrArg (·.map (pjE hζ)) TW
  have e1 : (diagonal fun k => ∑ j, convergentConstantHom (a k j) * convergentLogOneAddVariable j : Matrix (Fin f) (Fin f) (openDiscConvergentSubring p h)).map (pjE hζ) = 0 := by
    rw [Matrix.diagonal_map (map_zero _)]; simp [torsionEval_convergentLogOneAddVariable]
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), e0, e1, Matrix.map_zero _ (map_zero _), zero_add,
    Matrix.mul_zero, add_zero] at dW dT TW
  have jz : ∀ u, VanishesToOrderModuloSpan p (Set.range ρ) ζ 0 u → ∃ z, (fun r => MvPowerSeries.constantCoeff (u r)) =
      (cuspVectorMatrix ρ).map (pjE hζ) *ᵥ z := by
    rintro u ⟨m, g, μ, hμ, hu⟩
    choose k hk using hμ
    refine ⟨∑ i, MvPowerSeries.constantCoeff (g i) • Pi.single (k i) 1, funext fun r => ?_⟩
    have := hu r 0 (by simp [multiIndexTotalDegree])
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, sub_eq_zero, map_sum] at this
    rw [this, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_single_one, map_mul, ← hk, vectorAtPoint, iA_eq_zA]
    rfl
  generalize hW0 : (cuspVectorMatrix ρ).map (pjE hζ) = W0 at *
  obtain ⟨D, hD⟩ : ∃ D, D = (convergentConnectionMatrix H).map (pjE hζ) -
    (Matrix.of fun r (_ : Unit) => MvPowerSeries.constantCoeff (y r)) * (boundaryRowMatrix δ).map (pjE hζ) := ⟨_, rfl⟩
  have DW : D * W0 = W0 := by rw [hD, Matrix.sub_mul, Matrix.mul_assoc, dW, TW, Matrix.mul_zero, sub_zero]
  have PW : ∀ z, (1 - W0 * L) *ᵥ (W0 *ᵥ z) = 0 := fun z => by
    rw [Matrix.mulVec_mulVec, Matrix.sub_mul, hL, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have ei : ∀ l, (1 - W0 * L) *ᵥ ((D * D - D) *ᵥ fun r => MvPowerSeries.constantCoeff (v l r)) = 0 := fun l => by
    obtain ⟨z, hz⟩ := jz _ (hei l)
    have e2 : (D *ᵥ fun r => MvPowerSeries.constantCoeff (v l r)) =
        (w l : ℂ_[p]) • (fun r => MvPowerSeries.constantCoeff (v l r)) + W0 *ᵥ z := by
      rw [← hz, hD]
      funext r
      have e3 : ∀ r, MvPowerSeries.constantCoeff (shift p ζ (iA p (th p (δ r))) - 1) =
          pjE hζ (pjZ (th p (δ r) - 1)) := fun r => by
        rw [map_sub, map_sub, map_sub, map_one, map_one, map_one, iA_eq_zA]; rfl
      have e4 : ∀ i j, pjE hζ (convergentConnectionMatrix H i j) = MvPowerSeries.constantCoeff (shift p ζ (T i j)) := fun _ _ => rfl
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, OpenSubgroupModule.SenOperatorOnVectors, dz, OpenSubgroupModule.lg, map_sub MvPowerSeries.constantCoeff
          (_ + _), map_sub MvPowerSeries.constantCoeff (_ - _), map_add, map_mul, map_sum,
        constantCoeff_EA_eq_zero, cc_log, e3, e4, boundaryRowMatrix, map_natCast, Finset.univ_unique, Finset.sum_singleton, sub_mul,
        Finset.sum_sub_distrib, mul_zero, Finset.sum_const_zero, zero_mul, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => show MvPowerSeries.constantCoeff (y r) * pjE hζ (pjZ (th p (δ i) - 1)) *
        MvPowerSeries.constantCoeff (v l i) = MvPowerSeries.constantCoeff (v l i) * pjE hζ (pjZ (th p (δ i) - 1)) *
        MvPowerSeries.constantCoeff (y r) by ring]
      ring
    rw [Matrix.sub_mulVec (D * D), ← Matrix.mulVec_mulVec, e2, Matrix.mulVec_add D, Matrix.mulVec_smul, e2,
      Matrix.mulVec_mulVec _ D, DW]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hw rfl l) with h0 | h0 <;> simp [h0, PW, -Matrix.mulVec_mulVec]
  have e5 : (1 - W0 * L) * (D * D - D) = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    obtain ⟨b, hb⟩ := hsp fun r => MvPowerSeries.C (x r)
    obtain ⟨z, hz⟩ := jz _ hb
    have e6 : x = ∑ l, b l • (fun r => MvPowerSeries.constantCoeff (v l r)) + W0 *ᵥ z := by
      rw [← hz]; funext r; simp
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← Matrix.mulVec_mulVec, e6, Matrix.mulVec_add,
      Matrix.mulVec_mulVec _ _ W0, Matrix.sub_mul, Matrix.mul_assoc, DW, DW, sub_self, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ei, smul_zero]
  generalize (Matrix.of fun r (_ : Unit) => MvPowerSeries.constantCoeff (y r)) = y0 at hD
  generalize (convergentConnectionMatrix H).map (pjE hζ) = T0 at *
  generalize (boundaryRowMatrix δ).map (pjE hζ) = d0 at *
  refine ⟨(1 - W0 * L) * (D * y0 - y0), ?_⟩
  have e7 : T0 * T0 - T0 = D * D - D + (D * y0 - y0) * d0 := by
    have : D * T0 = T0 * T0 := by rw [hD, sub_mul, Matrix.mul_assoc, dT, Matrix.mul_zero, sub_zero]
    rw [← this, Matrix.sub_mul, Matrix.mul_assoc, show y0 * d0 = T0 - D by rw [hD]; abel, mul_sub]
    abel
  rw [e7, mul_add, e5, zero_add, Matrix.mul_assoc]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
