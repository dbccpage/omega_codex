import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.Eigensections
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.WedgeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.LevelDifferentialEquation


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem eigQ_iff_wedgeMap_eq_atEveryPrime {y : D.K} {w : Fin R → IteratedPowerSeries D.K} : IsPlaneEigenvectorModulo D.T D.cu y w ↔
    wedgeRightLinearMap D.cu (ThP D.T w) = wedgeRightLinearMap D.cu ((1 + kC y * PowerSeries.X : IteratedPowerSeries D.K) • w) := by
  rw [IsPlaneEigenvectorModulo, wedge_eq_wedgeMap, map_sub, sub_eq_zero]

theorem tateAlgebra_smul_eq_C_smul_atEveryPrime {n : ℕ} (f : TT D.K (D.ρ n)) (w : Fin R → IteratedPowerSeries D.K) :
    f • w = (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K) • w := by
  ext1 r; exact PowerSeries.smul_eq_C_mul _ _

def levelEigensectionsModuloAtEveryPrime (n : ℕ) (y : D.K) : Submodule (TT D.K (D.ρ n)) (Fin R → IteratedPowerSeries D.K) where
  carrier := {w | (∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧ IsPlaneEigenvectorModulo D.T D.cu y w ∧ D.d w = 0}
  zero_mem' := ⟨fun _ => zero_mem _, (eigQ_iff_wedgeMap_eq_atEveryPrime D).2 (by rw [fr_eig_Th (fr_eig_zero (y := y))]), fr_d_zero⟩
  add_mem' := fun {v w} hv hw => ⟨fun r => add_mem (hv.1 r) (hw.1 r), by
    have e : ThP D.T (v + w) = ThP D.T v + ThP D.T w := by
      funext i; simp only [ThP, Matrix.mulVec_add, Pi.add_apply, planeEulerOperator_add]; ring
    rw [eigQ_iff_wedgeMap_eq_atEveryPrime, e, smul_add, map_add, map_add, (eigQ_iff_wedgeMap_eq_atEveryPrime D).1 hv.2.1, (eigQ_iff_wedgeMap_eq_atEveryPrime D).1 hw.2.1], by
    have h1 := hv.2.2; have h2 := hw.2.2
    unfold ConstantClassModuloVectorDataAtEveryPrime.d at h1 h2 ⊢
    rw [fr_d_add, h1, h2, add_zero]⟩
  smul_mem' := fun f w hw => by
    rw [tateAlgebra_smul_eq_C_smul_atEveryPrime]
    refine ⟨fun r => mul_mem (fr_C_A_atEveryPrime D.toPBAtEveryPrime f) (hw.1 r), ?_, ?_⟩
    · have e : ThP D.T ((PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K) • w) =
          (PowerSeries.C (f : PowerSeries D.K) : IteratedPowerSeries D.K) • ThP D.T w := funext (fr_Th_C _ _)
      rw [eigQ_iff_wedgeMap_eq_atEveryPrime, e, smul_comm, map_smul, map_smul, (eigQ_iff_wedgeMap_eq_atEveryPrime D).1 hw.2.1]
    · have h1 := hw.2.2
      unfold ConstantClassModuloVectorDataAtEveryPrime.d at h1 ⊢
      rw [fr_d_smul, h1, mul_zero]

theorem hor_iff_mem_eigensections₂_atEveryPrime {n : ℕ} {w : Fin R → IteratedPowerSeries D.K} : D.IsHorizontalCycle₂ n ⊤ w ↔ w ∈ levelEigensectionsModuloAtEveryPrime D n D.x :=
  ⟨fun hw => ⟨fun r => (fr_mem_atEveryPrime _ _ _).2 (hw.1 r), hw.2.1, hw.2.2.1⟩, fun hw =>
    ⟨fun r => (fr_mem_atEveryPrime _ _ _).1 (hw.1 r), hw.2.1, hw.2.2, fun q =>
      (fr_mem_atEveryPrime _ _ _).1 (wedge_mem_subring (cu_mem_frA_atEveryPrime D n) hw.1 q)⟩⟩

theorem bP_mem_frA₂_atEveryPrime {n : ℕ} {v w : Fin R → IteratedPowerSeries D.K} (hv : ∀ r, v r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) (hw : ∀ r, w r ∈ frAAtEveryPrime D.toPBAtEveryPrime n) :
    bP D.Bm v w ∈ frAAtEveryPrime D.toPBAtEveryPrime n := by
  unfold bP Matrix.mulVec dotProduct
  exact sum_mem fun r _ => mul_mem (hv r) (sum_mem fun r' _ => mul_mem (fr_F_A_atEveryPrime _ (D.B_A n r r').1) (planeInvolution_mem_levelRing_atEveryPrime _ (hw r')))

theorem Ep_bP_of_mem_eigensections₂_atEveryPrime {n : ℕ} {y y' : D.K} {v w : Fin R → IteratedPowerSeries D.K} (hv : v ∈ levelEigensectionsModuloAtEveryPrime D n y) (hw : w ∈ levelEigensectionsModuloAtEveryPrime D n y') :
    PlaneEulerOperator (bP D.Bm v w) = (1 + kC (y - y') * PowerSeries.X) * bP D.Bm v w := by
  have h1 := D.D1 v w hv.2.2 hw.2.2
  have h3 : io2 (1 + kC y' * PowerSeries.X) = 1 - kC y' * PowerSeries.X := by
    have h4 : ∀ (A : Type) [CommRing A] (a : A), PowerSeries.rescale (-1 : A) (PowerSeries.C a) = PowerSeries.C a := by
      intro A _ a; ext i; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hi <;> simp [*]
    simp [io2, kC, h4, sub_eq_add_neg]
  rw [bP_congr_left_of_wedgeMap_eq_atEveryPrime D hw.2.2 ((eigQ_iff_wedgeMap_eq_atEveryPrime D).1 hv.2.1), bP_congr_right_of_wedgeMap_eq_atEveryPrime D hv.2.2 ((eigQ_iff_wedgeMap_eq_atEveryPrime D).1 hw.2.1), bP_smul_left_atEveryPrime,
    fr_b_smul, h3] at h1
  rw [map_sub]; linear_combination h1

theorem gram_exists_bP_eq_X_mul_C₂_atEveryPrime {n : ℕ} {v w : Fin R → IteratedPowerSeries D.K} (hv : v ∈ levelEigensectionsModuloAtEveryPrime D n D.x) (hw : w ∈ levelEigensectionsModuloAtEveryPrime D n D.x) :
    ∃ c : TT D.K (D.ρ n), bP D.Bm v w = PowerSeries.X * PowerSeries.C (c : PowerSeries D.K) := by
  have h1 := Ep_bP_of_mem_eigensections₂_atEveryPrime D hv hw
  rw [sub_self, map_zero, zero_mul, add_zero, one_mul] at h1
  obtain ⟨c, hc, e⟩ := eq_X_mul_C_of_planeEulerOperator_eq_self_atEveryPrime D.toPBAtEveryPrime ((fr_mem_atEveryPrime _ _ _).1 (bP_mem_frA₂_atEveryPrime D hv.1 hw.1)) h1
  exact ⟨⟨c, (fr_TT_iff (D.ρ_pos n) _).2 hc⟩, e⟩

theorem dd_res0_atEveryPrime (w : Fin R → IteratedPowerSeries D.K) : dd D.β D.δ (fun r => restrictYZero (w r)) = restrictYZero (D.d w) := by
  simp [dd, ConstantClassModuloVectorDataAtEveryPrime.d, dP, restrictYZero_planeExp]

theorem Th_res0_atEveryPrime (v : Fin R → IteratedPowerSeries D.K) :
    ThetaConnection (D.T.map restrictYZero) (fun r => restrictYZero (v r)) = fun r => restrictYZero (ThP D.T v r) := by
  funext i
  rw [ThP, map_add, restrictYZero_planeEulerOperator, RingHom.map_mulVec]; rfl

theorem wedge_cu0_Th_res0_sub_eq_zero_atEveryPrime {y : D.K} {w : Fin R → IteratedPowerSeries D.K} (hw : IsPlaneEigenvectorModulo D.T D.cu y w) :
    wg D.cu0 (ThetaConnection (D.T.map restrictYZero) (fun r => restrictYZero (w r)) -
      (1 + PowerSeries.C y * PowerSeries.X : PowerSeries D.K) • fun r => restrictYZero (w r)) = 0 := by
  have h1 := wedge_map_ringHom restrictYZero D.cu (ThP D.T w - (1 + kC y * PowerSeries.X : IteratedPowerSeries D.K) • w)
  rw [show wg D.cu _ = 0 from hw] at h1
  rw [Th_res0_atEveryPrime]
  refine Eq.trans (congrArg (wg _) (funext fun r => ?_)) (h1.trans (funext fun q => by simp))
  simp [restrictYZero_planeConst, fr_res_X]

theorem Th_res0_cu0_atEveryPrime : ThetaConnection (D.T.map restrictYZero) D.cu0 = D.cu0 := by
  unfold ConstantClassModuloVectorDataAtEveryPrime.cu0
  rw [Th_res0_atEveryPrime, D.cusp_eigen_or_tower]
  funext r
  simp [fr_res_C]

theorem io2_X_eq_neg₂_atEveryPrime : io2 (PowerSeries.X : IteratedPowerSeries D.K) = -PowerSeries.X := by simp [io2]

theorem sum_smul_eq_sum_C_smul_atEveryPrime {n k : ℕ} (f : Fin k → TT D.K (D.ρ n)) (e : Fin k → Fin R → IteratedPowerSeries D.K) :
    ∑ i, f i • e i = ∑ i, (PowerSeries.C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i := by
  simp only [tateAlgebra_smul_eq_C_smul_atEveryPrime]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
