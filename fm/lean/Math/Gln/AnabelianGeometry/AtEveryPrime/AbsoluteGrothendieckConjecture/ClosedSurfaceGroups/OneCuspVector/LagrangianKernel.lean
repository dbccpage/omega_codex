import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.LagrangianKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.FirstOrderVanishing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem m_eq_two_mul_finrank_KY_atEveryPrime (hI : invariantFrameExistsAtEveryPrime p) (hB : frameNormAndGramInverseBoundAtEveryPrime p) (hL : originAndTorsionPointBoundsAtEveryPrime p) (h R : ℕ) (D : PDcAtEveryPrime p h R) :
    D.m = 2 * Module.finrank D.K D.OneCuspConstantCoeffKernel ∧
    ((∀ w ∈ D.OneCuspConstantCoeffKernel, D.OnCuspLine w) → D.m = 0) := by
  have := finiteDimensional_Kx_atEveryPrime D
  obtain ⟨CE, n0, h0⟩ := hI h R D
  obtain ⟨C, n1, h1⟩ := hB h R D CE
  obtain ⟨ψ, hψ, k0, hk0⟩ := exists_torsion_char_val_cusp_ne_zero_atEveryPrime D
  obtain ⟨C', n2, h2⟩ := hL h R D CE C ψ hψ
  obtain ⟨n', e0, g0, hf0, -⟩ := h0 n0 le_rfl
  have hnd := gramForm_Kx_nondegenerate_atEveryPrime D hf0
  let Y : Fin R → Module.Dual D.K D.Kx := fun r =>
    { toFun := fun w => PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  let v : Fin R → D.Kx := fun r => ((gramLinearCoeffFormAtEveryPrime D).toDual hnd).symm (Y r)
  have hv : ∀ r (w : D.Kx), gramLinearCoeffFormAtEveryPrime D w (v r) = PowerSeries.constantCoeff ((w : Fin R → PowerSeries D.K) r) :=
    fun r w => by rw [gramForm_Kx_symm_atEveryPrime]; exact LinearMap.BilinForm.apply_toDual_symm_apply (Y r) w
  have hH : ∀ (w : D.Kx) r, Hol D.β ((w : Fin R → PowerSeries D.K) r) := fun w => by
    obtain ⟨xs, ws, hB⟩ := D.eb
    exact (((hB.2.2.2.2 D.x).2.1 _).1 (Kx_le_eig_atEveryPrime D w.2)).1
  have key : ∀ n, max (max n0 n1) n2 ≤ n → ∀ r0,
      (∀ r, ‖PowerSeries.constantCoeff ((v r0 : Fin R → PowerSeries D.K) r)‖ * (p : ℝ) ^ n ≤ C') ∧
      ∀ c : D.K, (∀ k r, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ restrictYZero (D.cu k) * (v r0 : Fin R → PowerSeries D.K) r -
          (v r0 : Fin R → PowerSeries D.K) k * restrictYZero (D.cu r) = PowerSeries.X * v') →
        (∀ r, val D.β ψ ((v r0 : Fin R → PowerSeries D.K) r) = c * val D.β ψ (restrictYZero (D.cu r))) →
        ∀ k r, ‖val D.β ψ (restrictYZero (D.cu k)) *
          (val D.β ψ (PowerSeries.derivative (R := D.K) ((v r0 : Fin R → PowerSeries D.K) r)) -
            D.x * val D.β ψ ((v r0 : Fin R → PowerSeries D.K) r) -
            c * val D.β ψ (PowerSeries.derivative (R := D.K) (restrictYZero (D.cu r))))‖ * (p : ℝ) ^ n ≤ C' := by
    intro n hn r0
    obtain ⟨n', e, g, hf, hs⟩ := h0 n (le_of_max_le_left (le_of_max_le_left hn))
    obtain ⟨V, q, ht⟩ := h1 n (le_of_max_le_right (le_of_max_le_left hn)) n' e g hf hs
    obtain ⟨ha, hb⟩ := h2 n (le_of_max_le_right hn) n' e g V q hf ht (Matrix.of fun i r => co (e i r) 0 0)
      (Matrix.of fun i k => PowerSeries.constantCoeff (g i k : PowerSeries D.K)) (fun _ _ => rfl) (fun _ _ => rfl)
    have hd := dual_vector_eq_sum_res0_frame_atEveryPrime D hf r0 (v r0) (hv r0)
    refine ⟨fun r => ?_, fun c => hb r0 _ c hd (hH _)⟩
    have := ha r0 r
    rw [Matrix.mul_apply] at this
    rw [hd r, map_sum]
    convert this using 4 with k
    rw [map_mul, PowerSeries.constantCoeff_C, constantCoeff_restrictYZero]
    rfl
  have hvY : ∀ r0, (v r0 : Fin R → PowerSeries D.K) ∈ D.OneCuspConstantCoeffKernel := fun r0 =>
    (mem_KY_iff_atEveryPrime D _).mpr ⟨(v r0).2, fun r => norm_eq_zero.mp
      (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).1 r)⟩
  let P : Submodule D.K D.Kx := D.OneCuspConstantCoeffKernel.comap D.Kx.subtype
  have hP : Module.finrank D.K P = Module.finrank D.K D.OneCuspConstantCoeffKernel :=
    (Submodule.comapSubtypeEquivOfLe fun w hw => ((mem_KY_iff_atEveryPrime D w).mp hw).1).finrank_eq
  have hiso : ∀ w ∈ P, ∀ w' ∈ P, gramLinearCoeffFormAtEveryPrime D w w' = 0 := fun w hw w' hw' => by
    rw [gramForm_apply_eq_coeff_one_atEveryPrime, D.kernelPairCondition w w.2 w' w'.2 ((mem_KY_iff_atEveryPrime D _).mp hw).2 ((mem_KY_iff_atEveryPrime D _).mp hw').2, map_zero]
  have hPP : (gramLinearCoeffFormAtEveryPrime D).orthogonal P = P := by
    refine le_antisymm (fun w hw => ?_) fun w hw w' hw' => hiso w' hw' w hw
    refine (mem_KY_iff_atEveryPrime D _).mpr ⟨w.2, fun r => ?_⟩
    have : gramLinearCoeffFormAtEveryPrime D (v r) w = 0 := hw (v r) (hvY r)
    rw [gramForm_Kx_symm_atEveryPrime, hv] at this
    exact this
  have hd := LinearMap.BilinForm.finrank_orthogonal hnd P
  have hle := Submodule.finrank_le P
  rw [hPP, hP] at hd
  rw [hP] at hle
  refine ⟨by unfold PDcAtEveryPrime.m; omega, fun hs => ?_⟩
  have hv0 : ∀ r0, v r0 = 0 := fun r0 => by
    obtain ⟨c, hc⟩ := hs _ (hvY r0) ψ hψ
    obtain ⟨-, hF, -, -, -, hX, -⟩ := D.hFun D.K D.io h D.β D.io_norm D.β_lin
    have hU := fun r => hol_res0_of_A_atEveryPrime D.toPBAtEveryPrime fun n => (D.cuspVectorBounded n r).1
    have hl : ∀ k r, ∃ v', Hol D.β v' ∧ restrictYZero (D.cu k) * (v r0 : Fin R → PowerSeries D.K) r -
        (v r0 : Fin R → PowerSeries D.K) k * restrictYZero (D.cu r) = PowerSeries.X * v' := fun k r => by
      have a1 := hol_mul_series_atEveryPrime D.toPBAtEveryPrime (hU k) (hH (v r0) r)
      have a2 := hol_mul_series_atEveryPrime D.toPBAtEveryPrime (hH (v r0) k) (hU r)
      have a3 := neg_eq_C_mul_and_hol_neg_atEveryPrime D.toPBAtEveryPrime a2
      rw [sub_eq_add_neg]
      refine hX _ (hol_add_series_atEveryPrime D.toPBAtEveryPrime a1 a3.2) fun ψ' hψ' => ?_
      obtain ⟨c', hc'⟩ := hs _ (hvY r0) ψ' hψ'
      obtain ⟨-, -, hm, hC, -⟩ := hF ψ' hψ'
      rw [(hm _ _ a1 a3.2).1, a3.1, (hm _ _ (hol_C_const_atEveryPrime D.toPBAtEveryPrime _) a2).2, hC, (hm _ _ (hU k) (hH (v r0) r)).2,
        (hm _ _ (hH (v r0) k) (hU r)).2, hc', hc']
      ring
    refine Subtype.ext (eigensection_first_order_cusp_multiple_atEveryPrime D hψ (v r0).2 c hc fun r => (mul_eq_zero.1 (norm_eq_zero.mp
      (eq_zero_of_mul_prime_pow_le (norm_nonneg _) fun n hn => (key n hn r0).2 c (fun k r' => ?_) hc k0 r))).resolve_left hk0)
    obtain ⟨v', a, b⟩ := hl k r'
    exact ⟨v', a _ (D.r_pos n), b⟩
  have hall : ∀ w : D.Kx, w ∈ P := fun w => (mem_KY_iff_atEveryPrime D _).mpr ⟨w.2, fun r => (hv r w).symm.trans (by rw [hv0, map_zero])⟩
  have : Subsingleton D.Kx := ⟨fun a b => by
    rw [hnd.1 a fun w => hiso a (hall a) w (hall w), hnd.1 b fun w => hiso b (hall b) w (hall w)]⟩
  exact Module.finrank_zero_of_subsingleton

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
