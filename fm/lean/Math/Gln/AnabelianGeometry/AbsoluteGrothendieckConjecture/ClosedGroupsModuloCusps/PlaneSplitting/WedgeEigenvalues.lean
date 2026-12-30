import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneSplitting.WedgeEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GenericRadiusEigenvalues

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (GaussField₂ form Eqv)
open AbsoluteGrothendieck.T0 (PS LeafSeriesFractionField Gen WeightedEulerOperator EulerDerivationFractionField ik sK onL zA HolomorphicFunctions HLe PLe WtF Dat ex HasGaussNormLe)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions br GenericAtAllScales pr)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (wg Src)
open AbsoluteGrothendieck.L0 (IsHolomorphicOverRadius ThetaConnection)
open AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting AbsoluteGrothendieck.W71.Ch
open scoped Kronecker
noncomputable section

theorem wedgeOperator_congr {S : Type} [CommRing S] [IsDomain S] {R : ℕ} {T T' : Matrix (Fin R) (Fin R) S} {d ρ : Fin R → S}
    {ε : Fin R → Fin R → S} (c : S) (hρ : ρ ≠ 0) (h1 : ∀ v, d ⬝ᵥ v = 0 → ∃ e : S, T' *ᵥ v - T *ᵥ v = e • ρ)
    (h2 : T' *ᵥ ρ = T *ᵥ ρ) (hK : lgK d ρ ε) (i j : Fin R) : lgA T' c ε i j = lgA T c ε i j := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hρ
  obtain ⟨e, he⟩ := h1 (fun i => ε i k) (hK.2.2 k)
  have hp : ∀ i j, ρ k * ε i j = ε i k * ρ j - ε j k * ρ i := fun i j => by
    linear_combination hK.2.1 i j k - ρ j * hK.1 i k
  have key : ∀ U : Matrix (Fin R) (Fin R) S, ρ k * lgA U c ε i j =
      (U *ᵥ fun i => ε i k) i * ρ j - ε j k * (U *ᵥ ρ) i + (ε i k * (U *ᵥ ρ) j - (U *ᵥ fun i => ε i k) j * ρ i) +
        c * (ρ k * ε i j) := fun U => by
    simp only [lgA, mulVec, dotProduct, mul_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun l _ => by rw [mul_left_comm, hp]; ring
    · ring
  refine mul_left_cancel₀ hk ?_
  have e1 := congrFun he i
  have e2 := congrFun he j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  rw [key, key, h2]
  linear_combination ρ j * e1 - ρ i * e2

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem wedge_eigenvalue_near_on_line (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {r : ℝ} (hr : 0 < r) (ht : ∃ t : CC, ‖t‖ = r) (hg : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p)
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hd : (Matrix.of w).det ≠ 0)
    (hw : ∀ i r', IsHolomorphicOverRadius β r (w i r') ∧ ThetaConnection T (w i) r' = (1 + PowerSeries.C (x i) * PowerSeries.X) * w i r') {y : CC}
    {ε : Fin R → Fin R → PowerSeries CC} (h0 : ∃ i j, ε i j ≠ 0) (hh : ∀ i j, IsHolomorphicOverRadius β r (ε i j))
    (he : ∀ i j, PowerSeries.X * PowerSeries.derivative (R := CC) (ε i j) + lgA T (-2) ε i j =
      PowerSeries.C y * PowerSeries.X * ε i j) :
    ∃ i j a, r * ‖y - (x i + x j) - β a‖ ≤ expConvergenceRadius p := by
  let e : Fin (R * R) ≃ Fin R × Fin R := finProdFinEquiv.symm
  have hc := e1_cl hio hβ
  have c1 : ∀ u : Fin R × Fin R → PowerSeries CC, (fun q => u (e q)) ∘ e.symm = u := fun u => by ext1 i; simp
  have hT : ∀ (u : Fin R × Fin R → PowerSeries CC) q, ThetaConnection ((wedgeOperatorMatrix T (-1)).submatrix e e) (fun q => u (e q)) q =
      PowerSeries.X * PowerSeries.derivative (R := CC) (u (e q)) + lgA T (-1) (fun i j => u (i, j)) (e q).1 (e q).2 :=
    fun u q => by rw [ThetaConnection, submatrix_mulVec_equiv, c1, Function.comp, wedgeOperatorMatrix_mul]
  obtain ⟨q, a, ha⟩ := e1_eig_near (T := (wedgeOperatorMatrix T (-1)).submatrix e e) hio hβ hr ht hg
    (x := fun q => x (e q).1 + x (e q).2) (w := fun q q' => w (e q).1 (e q').1 * w (e q).2 (e q').2)
    (by
      have : (Matrix.of fun q q' => w (e q).1 (e q').1 * w (e q).2 (e q').2) =
          (Matrix.of w ⊗ₖ Matrix.of w).submatrix e e := rfl
      rw [this, det_submatrix_equiv_self, det_kronecker]
      exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd))
    (fun q q' => ⟨(hc.ops r hr _ _ (hw _ _).1 (hw _ _).1).2.1, by
      rw [hT fun b => w (e q).1 b.1 * w (e q).2 b.2]
      have e1 := (hw (e q).1 (e q').1).2
      have e2 := (hw (e q).2 (e q').2).2
      simp only [ThetaConnection, mulVec, dotProduct] at e1 e2
      simp only [lgA, Derivation.leibniz, smul_eq_mul, map_add]
      have s1 : ∑ l, T (e q').1 l * (w (e q).1 l * w (e q).2 (e q').2) =
          (∑ l, T (e q').1 l * w (e q).1 l) * w (e q).2 (e q').2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      have s2 : ∑ l, T (e q').2 l * (w (e q).1 (e q').1 * w (e q).2 l) =
          w (e q).1 (e q').1 * ∑ l, T (e q').2 l * w (e q).2 l := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      rw [s1, s2]
      linear_combination w (e q).2 (e q').2 * e1 + w (e q).1 (e q').1 * e2⟩)
    (y := y) (u := fun q => ε (e q).1 (e q).2)
    (by
      obtain ⟨i, j, hij⟩ := h0
      exact Function.ne_iff.2 ⟨e.symm (i, j), by simpa using hij⟩)
    (fun q => ⟨hh _ _, by
      rw [hT fun b => ε b.1 b.2]
      have := he (e q).1 (e q).2
      simp only [lgA] at this ⊢
      linear_combination this⟩)
  exact ⟨_, _, a, ha⟩

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.PlaneSplitting
