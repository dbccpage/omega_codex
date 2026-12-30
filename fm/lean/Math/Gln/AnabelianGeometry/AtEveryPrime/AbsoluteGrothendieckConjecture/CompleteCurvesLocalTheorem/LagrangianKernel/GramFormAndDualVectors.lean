import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.GramFormAndDualVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.FirstOrderVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.RestrictedForm

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorDataAtEveryPrime p h R)

theorem mem_KY_iff_coeff_one_eq_zero_atEveryPrime (w : Fin (R * R) → PowerSeries D.K) :
    w ∈ D.WedgeVanishingKernel ↔ w ∈ D.Kx ∧ ∀ r, PowerSeries.coeff 1 (w r) = 0 := by
  refine ⟨fun hw => ?_, fun hw => Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun r => by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun r => by simp [hx.2 r, hy.2 r]⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun r => by simp [hx.2 r]⟩

theorem hol_of_mem_Kx_atEveryPrime {w : Fin (R * R) → PowerSeries D.K} (hw : w ∈ D.Kx) (q : Fin (R * R)) : Hol D.β (w q) := by
  have hU : ∀ r, Hol D.β (D.cu0 r) := fun r => by
    have key : ∀ s : Finset (Fin h → ℤ_[p]),
        Hol D.β (∑ a ∈ s, PowerSeries.C (padicIntToFieldAtEveryPrime D (D.nn r a)) * es (D.β a)) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hol_C_const_atEveryPrime D.toPBAtEveryPrime 0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hol_add_series_atEveryPrime _ (hol_mul_series_atEveryPrime _ (hol_C_const_atEveryPrime _ _) (hol_es_beta_atEveryPrime _ _)) ih
    have e : D.cu0 r = ∑ a ∈ D.S, PowerSeries.C (padicIntToFieldAtEveryPrime D (D.nn r a)) * es (D.β a) := by
      rw [ConstantClassModuloVectorDataAtEveryPrime.cu0, D.classVectorEqSum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PBAtEveryPrime.br, restrictYZero_planeExp]
      simp [restrictYZero, kC, padicIntToFieldAtEveryPrime]
    rw [e]
    exact key _
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [wg, sub_eq_add_neg]
    exact hol_add_series_atEveryPrime _ (hol_mul_series_atEveryPrime _ (hu.1 _) (hU _)) (neg_eq_C_mul_and_hol_neg_atEveryPrime _ (hol_mul_series_atEveryPrime _ (hu.1 _) (hU _))).2
  | zero => simpa using hol_C_const_atEveryPrime D.toPBAtEveryPrime 0
  | add x y _ _ hx hy => exact hol_add_series_atEveryPrime _ hx hy
  | smul a x _ hx => simpa [PowerSeries.smul_eq_C_mul] using hol_mul_series_atEveryPrime _ (hol_C_const_atEveryPrime D.toPBAtEveryPrime a) hx
variable {n : ℕ} {F' : Subfield D.K} {CE : ℝ} {e : Fin D.m → Fin R → IteratedPowerSeries D.K}
  {g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))} [FiniteDimensional D.K D.Kx]

def frameBasis₂AtEveryPrime (hf : D.Frame n F' CE e g) : Module.Basis (Fin D.m) D.K D.Kx :=
  basisOfLinearIndependentOfCardEqFinrank' (b := fun i => (⟨fun q => restrictYZero (wg D.cu (e i) q), (hf.1 i).2⟩ : D.Kx))
    (LinearIndependent.of_comp D.Kx.subtype hf.2.1) (Fintype.card_fin _)

theorem frameBasis_apply_eq_res0_wedge_atEveryPrime (hf : D.Frame n F' CE e g) (i : Fin D.m) :
    (frameBasis₂AtEveryPrime D hf i : Fin (R * R) → PowerSeries D.K) = fun q => restrictYZero (wg D.cu (e i) q) :=
  congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i)

theorem frame_gram_constantCoeff_eq_co_bP_atEveryPrime (hf : D.Frame n F' CE e g) :
    IsUnit (Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K)).det ∧
      ∀ i k, co (bP D.Bm (e i) (e k)) 1 0 = PowerSeries.constantCoeff (g i k : PowerSeries D.K) := by
  refine ⟨?_, fun i k => ?_⟩
  · have := hf.2.2.1.map ((PowerSeries.constantCoeff (R := D.K)).comp (TT D.K (D.ρ n)).subtype)
    rw [RingHom.map_det] at this
    exact this
  · rw [hf.2.2.2.1, co_X_mul_succ, planeCoeff_C]; simp

theorem exists_bilinForm_Kx_eq_co_bP_atEveryPrime (hf : D.Frame n F' CE e g) : ∃ B : LinearMap.BilinForm D.K D.Kx, B.Nondegenerate ∧
    (∀ w : D.Kx, ∃ v, IsPlaneEigenvectorModulo D.T D.cu D.x v ∧ D.d v = 0 ∧ ∀ q, restrictYZero (wg D.cu v q) = w.1 q) ∧
    ∀ (w w' : D.Kx) v v', D.d v = 0 → D.d v' = 0 → (∀ q, restrictYZero (wg D.cu v q) = w.1 q) →
      (∀ q, restrictYZero (wg D.cu v' q) = w'.1 q) → B w w' = co (bP D.Bm v v') 1 0 := by
  classical
  obtain ⟨hu, hg⟩ := frame_gram_constantCoeff_eq_co_bP_atEveryPrime D hf
  let l : D.Kx → Fin R → IteratedPowerSeries D.K := fun w => ∑ k, (kC ((frameBasis₂AtEveryPrime D hf).repr w k) : IteratedPowerSeries D.K) • e k
  have l1 : ∀ w, D.d (l w) = 0 := fun w => by
    have h0 : ∀ k, ∑ r, e k r * (ex (D.β (D.δ r)) (D.γ (D.δ r)) - 1) = 0 := fun k => (hf.1 k).1.2.2.1
    simp only [l, ConstantClassModuloVectorDataAtEveryPrime.d, dP, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]
  have l2 : ∀ w q, restrictYZero (wg D.cu (l w) q) = w.1 q := fun w q => by
    conv_rhs => rw [← (frameBasis₂AtEveryPrime D hf).sum_repr w]
    simp only [l, wedge_sum_right, wedge_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Submodule.coe_sum, Submodule.coe_smul, frameBasis_apply_eq_res0_wedge_atEveryPrime, PowerSeries.smul_eq_C_mul]
    simp [restrictYZero, kC]
  have l3 : ∀ w u, co (bP D.Bm (l w) u) 1 0 = ∑ k, (frameBasis₂AtEveryPrime D hf).repr w k * co (bP D.Bm (e k) u) 1 0 := fun w u => by
    simp only [l, bP, sum_dotProduct, smul_dotProduct, smul_eq_mul, planeCoeff_finset_sum, doubleCoeff_const_mul]
  have l4 : ∀ (w : D.Kx) v u, D.d u = 0 → (∀ q, restrictYZero (wg D.cu v q) = w.1 q) →
      co (bP D.Bm v u) 1 0 = co (bP D.Bm (l w) u) 1 0 := fun w v u hu hv => by
    have := co_bP_eq_zero_of_res0_wedge_eq_zero_atEveryPrime D (v := v - l w) hu fun q => by rw [wedge_sub_right₂, Pi.sub_apply, map_sub, hv, l2, sub_self]
    rwa [bP, sub_dotProduct, co_sub_plane, sub_eq_zero] at this
  refine ⟨Matrix.toBilin (frameBasis₂AtEveryPrime D hf) _, (Matrix.nondegenerate_toBilin_iff _).2
    (Matrix.nondegenerate_of_det_ne_zero hu.ne_zero),
    fun w => ⟨l w, eigQ_sum_kC_smul (fun k => (hf.1 k).1.2.1) _, l1 w, l2 w⟩, fun w w' v v' hv hv' a a' => ?_⟩
  rw [l4 w v v' hv' a, l3, Matrix.toBilin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : D.d (e i) = 0 := (hf.1 i).1.2.2.1
  rw [co_bP_one_zero_symm_atEveryPrime D hi hv', l4 w' v' _ hi a', l3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [co_bP_one_zero_symm_atEveryPrime D (hf.1 k).1.2.2.1 hi, hg, Matrix.of_apply]
  ring

omit [FiniteDimensional D.K D.Kx] in
theorem exists_linear_forms_ker_eq_KY_atEveryPrime : ∃ Y : Fin R → Module.Dual D.K D.Kx, (∀ (w : D.Kx) v, (∀ q, restrictYZero (wg D.cu v q) = w.1 q) →
    ∀ r, Y r w = ∑ r', co (D.T r r') 0 0 * co (v r') 0 0) ∧
    ∀ (w : D.Kx) v, IsPlaneEigenvectorModulo D.T D.cu D.x v → (∀ q, restrictYZero (wg D.cu v q) = w.1 q) → ((∀ r, Y r w = 0) ↔ w.1 ∈ D.WedgeVanishingKernel) := by
  obtain ⟨a0, e1, -⟩ := co_cu_first_order_eigenvectors_atEveryPrime D
  obtain ⟨c0, -, -⟩ := co_cu_first_order_eq_sum_atEveryPrime D
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
  have hj' : co (D.cu j) 1 0 ≠ 0 := hj
  let Y : Fin R → Module.Dual D.K D.Kx := fun r =>
    { toFun := fun w => (co (D.cu j) 1 0)⁻¹ *
        ∑ r', co (D.T r r') 0 0 * PowerSeries.coeff 1 (w.1 (finProdFinEquiv (r', j)))
      map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a b => by simp [Finset.mul_sum, mul_left_comm a] }
  have hY : ∀ (w : D.Kx) v, (∀ q, restrictYZero (wg D.cu v q) = w.1 q) →
      ∀ r, Y r w = ∑ r', co (D.T r r') 0 0 * co (v r') 0 0 := fun w v hv r => by
    have e2 : ∑ r', co (D.T r r') 0 0 * co (D.cu r') 1 0 = 0 := congrFun e1 r
    simp only [Y, LinearMap.coe_mk, AddHom.coe_mk, ← hv, coeff_restrictYZero, co_wedge_first_order c0]
    rw [inv_mul_eq_iff_eq_mul₀ hj', ← sub_zero (co (D.cu j) 1 0 * _), ← mul_zero (co (v j) 0 0), ← e2, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r' _ => by rw [wedge_finProdFinEquiv₂]; ring
  refine ⟨Y, hY, fun w v he hv => ⟨fun h0 => (mem_KY_iff_coeff_one_eq_zero_atEveryPrime D _).2 ⟨w.2, fun q => ?_⟩, fun h0 r => ?_⟩⟩
  · have h2 := (wedge_first_order_co_origin_eq_zero c0 he).1
    rw [show D.T.map (fun f => co f 0 0) *ᵥ (fun r => co (v r) 0 0) = 0 from
      funext fun r => (hY w v hv r).symm.trans (h0 r), zero_sub, wedge_neg_right, neg_eq_zero] at h2
    rw [← hv, coeff_restrictYZero, (co_wedge_first_order c0 v q).2.1, h2]
    rfl
  · simp [Y, ((mem_KY_iff_coeff_one_eq_zero_atEveryPrime D _).1 h0).2]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
