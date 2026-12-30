import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.HalfDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.GramFormAndDualVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line AbsoluteGrothendieck.ConstantClassPlane.Top Matrix

noncomputable section

theorem lagrangianKernel_of_inv_bk_line_atEveryPrime (p : ℕ) [Fact p.Prime] (hI : invariantFrameExists₂AtEveryPrime p) (hB : frameNormAndGramInverseAtEveryPrime p) (hL : originBoundsWeightOnePartAtEveryPrime p) :
    kernelIsLagrangianAtEveryPrime p := by
  classical
  intro h R D
  have := finiteDimensional_Kx₂_atEveryPrime D
  obtain ⟨CE, n0, h0⟩ := hI h R D
  obtain ⟨C, n1, h1⟩ := hB h R D CE
  obtain ⟨C', n2, h2⟩ := hL h R D C CE
  obtain ⟨e0, g0, hf0, -⟩ := h0 n0 le_rfl
  obtain ⟨B, hnd, hl, hBv⟩ := exists_bilinForm_Kx_eq_co_bP_atEveryPrime D hf0
  obtain ⟨Y, hY, hYK⟩ := exists_linear_forms_ker_eq_KY_atEveryPrime D
  have hsy : ∀ w w', B w w' = B w' w := fun w w' => by
    obtain ⟨u, -, a, b⟩ := hl w
    obtain ⟨u', -, a', b'⟩ := hl w'
    rw [hBv w w' u u' a a' b b', hBv w' w u' u a' a b' b, co_bP_one_zero_symm_atEveryPrime D a a']
  have hK : ∀ w : D.Kx, (∀ r, Y r w = 0) ↔ w.1 ∈ D.WedgeVanishingKernel := fun w => by
    obtain ⟨u, a, -, b⟩ := hl w
    exact hYK w u a b
  let v : Fin R → D.Kx := fun r => (B.toDual hnd).symm (Y r)
  have hv : ∀ r (w : D.Kx), B w (v r) = Y r w :=
    fun r w => by rw [hsy]; exact LinearMap.BilinForm.apply_toDual_symm_apply (Y r) w
  have key : ∀ n, max (max n0 n1) n2 ≤ n → ∀ r0, (∀ r, ‖Y r (v r0)‖ * (p : ℝ) ^ n ≤ C') ∧
      ((∀ q, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ (v r0).1 q = PowerSeries.X * v') →
        (∀ q, PowerSeries.coeff 1 ((v r0).1 q) = 0) →
        ∀ q, ‖PowerSeries.coeff 2 ((v r0).1 q)‖ * (p : ℝ) ^ n ≤ C') := by
    intro n hn r0
    obtain ⟨e, g, hf, hs⟩ := h0 n (le_of_max_le_left (le_of_max_le_left hn))
    obtain ⟨V, q, ht⟩ := h1 n (le_of_max_le_right (le_of_max_le_left hn)) e g hf hs
    obtain ⟨hu, hg⟩ := frame_gram_constantCoeff_eq_co_bP_atEveryPrime D hf
    set Ym : Matrix (Fin D.m) (Fin R) D.K := Matrix.of fun i r => ∑ r', co (D.T r r') 0 0 * co (e i r') 0 0 with hYm
    set gm : Matrix (Fin D.m) (Fin D.m) D.K :=
      Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K) with hgm
    obtain ⟨ha, hb⟩ := h2 n (le_of_max_le_right hn) e g V q hf ht Ym gm (fun _ _ => rfl) (fun _ _ => rfl)
    have hbas : ∀ i q, restrictYZero (wg D.cu (e i) q) = (frameBasis₂AtEveryPrime D hf i).1 q := fun i q =>
      (congrFun (frameBasis_apply_eq_res0_wedge_atEveryPrime D hf i) q).symm
    have hYb : ∀ i r, Y r (frameBasis₂AtEveryPrime D hf i) = Ym i r := fun i r => hY _ _ (hbas i) r
    have hv' : v r0 = ∑ k, (Ymᵀ * gm⁻¹) r0 k • frameBasis₂AtEveryPrime D hf k := by
      rw [← sub_eq_zero]
      refine hnd.2 _ fun w => ?_
      have : LinearMap.flip B (v r0 - ∑ k, (Ymᵀ * gm⁻¹) r0 k • frameBasis₂AtEveryPrime D hf k) = 0 := by
        refine (frameBasis₂AtEveryPrime D hf).ext fun i => ?_
        have hB' : ∀ k, B (frameBasis₂AtEveryPrime D hf i) (frameBasis₂AtEveryPrime D hf k) = gm k i := fun k => by
          rw [hsy, hBv _ _ _ _ (hf.1 k).1.2.2.1 (hf.1 i).1.2.2.1 (hbas k) (hbas i), hg]
          rfl
        rw [LinearMap.flip_apply, map_sub, map_sum, hv, hYb]
        simp only [map_smul, smul_eq_mul, hB', LinearMap.zero_apply]
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul_cancel_right _ _ hu, sub_eq_zero]
        rfl
      exact LinearMap.congr_fun this w
    refine ⟨fun r => ?_, hb r0 _ fun q => ?_⟩
    · have := ha r0 r
      rw [Matrix.mul_apply] at this
      rw [hv', map_sum]
      simpa only [map_smul, smul_eq_mul, hYb] using this
    · rw [hv']
      simp only [Submodule.coe_sum, Submodule.coe_smul, hbas, Finset.sum_apply, Pi.smul_apply,
        PowerSeries.smul_eq_C_mul]
  have hvY : ∀ r0, (v r0).1 ∈ D.WedgeVanishingKernel := fun r0 =>
    (hK _).1 fun r => norm_eq_zero.mp (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).1 r)
  let P : Submodule D.K D.Kx := D.WedgeVanishingKernel.comap D.Kx.subtype
  have hP : Module.finrank D.K P = Module.finrank D.K D.WedgeVanishingKernel :=
    (Submodule.comapSubtypeEquivOfLe fun w hw => ((mem_KY_iff_coeff_one_eq_zero_atEveryPrime D w).mp hw).1).finrank_eq
  have hiso : ∀ w ∈ P, ∀ w' ∈ P, B w w' = 0 := fun w hw w' hw' => by
    obtain ⟨u, -, a, b⟩ := hl w
    obtain ⟨u', -, a', b'⟩ := hl w'
    rw [hBv w w' u u' a a' b b']
    exact co_bP_eq_zero_of_co_wedge_eq_zero_atEveryPrime D a a' (fun q => by rw [← coeff_restrictYZero, b, ((mem_KY_iff_coeff_one_eq_zero_atEveryPrime D w.1).1 hw).2])
      fun q => by rw [← coeff_restrictYZero, b', ((mem_KY_iff_coeff_one_eq_zero_atEveryPrime D w'.1).1 hw').2]
  have hPP : B.orthogonal P = P := by
    refine le_antisymm (fun w hw => (hK w).1 fun r => ?_) fun w hw w' hw' => hiso w' hw' w hw
    have : B (v r) w = 0 := hw (v r) (hvY r)
    rwa [hsy, hv] at this
  have hd := LinearMap.BilinForm.finrank_orthogonal hnd P
  have hle := Submodule.finrank_le P
  rw [hPP, hP] at hd
  rw [hP] at hle
  refine ⟨by unfold ConstantClassModuloVectorDataAtEveryPrime.m; omega, fun hs => ?_⟩
  have hv0 : ∀ r0, v r0 = 0 := fun r0 => by
    obtain ⟨-, -, -, -, -, hX, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
    obtain ⟨u, a, -, b⟩ := hl (v r0)
    have c1 := ((mem_KY_iff_coeff_one_eq_zero_atEveryPrime D _).1 (hvY r0)).2
    refine Subtype.ext (funext fun q => (b q).symm.trans (res0_wedge_eq_zero_of_eigQ_atEveryPrime D a (fun q => ?_) (fun q => ?_) q))
    · rw [← coeff_restrictYZero, b, c1]
    · rw [← coeff_restrictYZero, b]
      refine norm_eq_zero.mp (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).2 (fun q' => ?_) c1 q)
      obtain ⟨v', a', b'⟩ := hX _ (hol_of_mem_Kx_atEveryPrime D (v r0).2 q') fun ψ hψ => hs _ (hvY r0) ψ hψ q'
      exact ⟨v', a' _ (D.r_pos n), b'⟩
  have hall : ∀ w : D.Kx, w ∈ P := fun w => (hK w).1 fun r => (hv r w).symm.trans (by rw [hv0, map_zero])
  have hz : ∀ w : D.Kx, w = 0 := fun w => hnd.1 w fun w' => hiso w (hall w) w' (hall w')
  have : Subsingleton D.Kx := ⟨fun a b => by rw [hz a, hz b]⟩
  exact Module.finrank_zero_of_subsingleton

theorem lagrangianKernel_of_almostOrthonormalBasis_atEveryPrime (p : ℕ) [Fact p.Prime] (h1 : Gfx_Cut) (h2 : TateAlgebraModuleAlmostOrthonormalBasisLattice) (hI : invariantFrameExists₂AtEveryPrime p) (hB : frameNormAndGramInverseAtEveryPrime p) :
    kernelIsLagrangianAtEveryPrime p := lagrangianKernel_of_inv_bk_line_atEveryPrime p hI hB (originBounds_of_almostOrthonormalBasis_atEveryPrime p h1 h2)

theorem lagrangianKernel_of_inv_bk_atEveryPrime (p : ℕ) [Fact p.Prime] : invariantFrameExists₂AtEveryPrime p → frameNormAndGramInverseAtEveryPrime p → kernelIsLagrangianAtEveryPrime p :=
  lagrangianKernel_of_almostOrthonormalBasis_atEveryPrime p GaussPointExistence₂.gaussPoint_exists AlmostOrthonormalBasisLattice.tateModuleAlmostOrthonormalBasis_holds

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
