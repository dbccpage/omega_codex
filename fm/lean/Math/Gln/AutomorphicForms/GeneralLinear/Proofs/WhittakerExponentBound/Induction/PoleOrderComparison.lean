import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.RationalField.PoleOrderComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPoleOrdersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.QuadraticPoleOrdersProof (dc_eq_resC_dc)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → GammaMultiplicativity.St_core → WhittakerExponentBound.GodementJacquetFunctionalEquationAtP → WhittakerExponentBound.CharacterValuesInfinite → WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → WhittakerExponentBound.InducedParametersPoleOrders := by
  intro hq hup hcore hgY hzinf hLK hIv k K _ _ _ _ _ _ _ _ _ p M V T V' T' fd fd' f b Y o o' hV hV' hT hT' hcop hOver hPf hYS ho ho' z hz
  let YK : RealIsobaricSum K := ⟨1, ![f], fun _ => 0⟩
  have hYK : ∀ u ∉ V' ∪ T', YK.HasIsobaricSatakeParameters u (b u) := fun u hu => by
    refine ⟨![b u], fun i => ?_, ?_⟩
    · fin_cases i
      exact hPf u hu
    · rw [Fin.sum_univ_one]
      simp [YK]
  have hoK : ∀ i, ∀ u ∈ V', HasRationalZetaIntegral u (YK.f i) ((![o] : Fin 1 → Pl K → ℂ → ℤ) i u) := fun i u hu => by
    fin_cases i
    exact ho u hu
  obtain ⟨PK_, QK_, AK, BK, jK, hPK0, hQK0, hformK, hK⟩ := hgY K p M V' T' fd' YK b _ hV' hT' hcop hYK hoK
  obtain ⟨Pk, Qk, Ak, Bk, jk, hPk0, hQk0, hformk, hk⟩ := hgY k p M V T fd Y (ind K b) o' hV hT hcop hYS ho'
  have hq1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hV.1.one_lt
  obtain ⟨hZinf, hZn⟩ := hzinf M p (max jK jk) hT.1 hV.1.two_le hcop
  have hroot := hcore (p : ℝ) (Pk * QK_) (Qk * PK_) 1 1 Ak AK (fun s => Bk (1 - s)) (fun s => BK (1 - s)) _ hq1 (mul_ne_zero hPk0 hQK0) (mul_ne_zero hQk0 hPK0)
    one_ne_zero one_ne_zero hZinf (fun ζ ⟨j, _, χ, _, hζ⟩ => by rw [hζ]; exact hZn j χ) (fun ζ ⟨j, hj, χ, hχ, hζ⟩ => by
      obtain ⟨ZK, cK, bK, σK, hdK, hK0, hcK, hGK⟩ := hK j ((le_max_left _ _).trans hj) χ hχ
      obtain ⟨Zk, ck, bk, σk, hdk, hk0, hck, hGk⟩ := hk j ((le_max_right _ _).trans hj) χ hχ
      rw [← hζ] at hGK hGk
      have hboth : ∀ s : ℂ, max σK σk < s.re → ∃ L L' : ℂ, QK_.eval (ζ * (p : ℂ) ^ (-s)) * ZK s = PK_.eval (ζ * (p : ℂ) ^ (-s)) * AK s * L ∧ ZK (1 - s) = cK * exp (bK * s) * BK s * L' ∧
          Qk.eval (ζ * (p : ℂ) ^ (-s)) * Zk s = Pk.eval (ζ * (p : ℂ) ^ (-s)) * Ak s * L ∧ Zk (1 - s) = ck * exp (bk * s) * Bk s * L' := by
        intro s hs
        obtain ⟨L, L', h1, h2, h3, h4⟩ := hGK s (lt_of_le_of_lt (le_max_left _ _) hs)
        obtain ⟨L₂, L₂', g1, g2, g3, g4⟩ := hGk s (lt_of_le_of_lt (le_max_right _ _) hs)
        rw [dc_eq_resC_dc (k := k) hup χ] at h1
        have e1 := (hLK k K _ _ b _ s L hOver h1).unique g1
        have h2' : LR (V' ∪ T') (iv b) (characterBaseChange K fun u : Pl k => (DeepCharacters.dc χ u)⁻¹) s L' := by
          have : (characterBaseChange K fun u : Pl k => (DeepCharacters.dc χ u)⁻¹) = fun u : Pl K => (DeepCharacters.dc χ u)⁻¹ := by
            funext w'
            have e0 := congrFun (dc_eq_resC_dc (k := k) (K := K) hup χ) w'
            rw [e0]; unfold characterBaseChange; rw [inv_pow]
          rw [this]; exact h2
        have h5 := hLK k K _ _ (iv b) _ s L' hOver h2'
        rw [← hIv k K b] at h5
        have e2 := h5.unique g2
        exact ⟨L, L', h3, h4, by rw [e1]; exact g3, by rw [e2]; exact g4⟩
      refine ⟨max σK σk, fun _ => 1, ZK, ZK, Zk, fun _ => 1, 1, 1, cK / ck * exp (bK - bk), cK / ck * exp (bK - bk), 0, 0, -(bK - bk), -(bK - bk), hdK, hdK, hdk,
        differentiable_const _, differentiable_const _, hK0, hK0, hk0, one_ne_zero, one_ne_zero, mul_ne_zero (div_ne_zero hcK hck) (exp_ne_zero _),
        mul_ne_zero (div_ne_zero hcK hck) (exp_ne_zero _), fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨L, L', a1, _, a3, _⟩ := hboth s hs
        rw [Complex.ofReal_natCast]
        simp only [Polynomial.eval_mul, zero_mul, Complex.exp_zero, one_mul, mul_one]
        refine ⟨by linear_combination (Pk.eval (ζ * (p : ℂ) ^ (-s)) * Ak s) * a1 - (PK_.eval (ζ * (p : ℂ) ^ (-s)) * AK s) * a3,
          by linear_combination (Pk.eval (ζ * (p : ℂ) ^ (-s)) * Ak s) * a1 - (PK_.eval (ζ * (p : ℂ) ^ (-s)) * AK s) * a3, fun _ hU hQ hA => ?_⟩
        rw [hA, mul_zero, zero_mul] at a3
        rcases mul_eq_zero.1 a3 with h | h
        · exact hQ (by rw [h, zero_mul])
        · exact hU h
      · have hs' : max σK σk < (1 - s).re := by
          simp only [Complex.sub_re, Complex.one_re]; linarith
        obtain ⟨L, L', _, a2, _, a4⟩ := hboth (1 - s) hs'
        rw [sub_sub_cancel] at a2 a4
        simp only [Polynomial.eval_one, mul_one]
        have hexp : cK / ck * exp (bK - bk) * exp (-(bK - bk) * s) * (ck * exp (bk * (1 - s))) = cK * exp (bK * (1 - s)) := by
          have : exp (bK - bk) * exp (-(bK - bk) * s) * exp (bk * (1 - s)) = exp (bK * (1 - s)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
          calc _ = cK / ck * ck * (exp (bK - bk) * exp (-(bK - bk) * s) * exp (bk * (1 - s))) := by ring
            _ = _ := by rw [this, div_mul_cancel₀ _ hck]
        have hmain : ZK s * Bk (1 - s) = cK / ck * exp (bK - bk) * exp (-(bK - bk) * s) * Zk s * BK (1 - s) := by
          rw [a2, a4]
          linear_combination (-(Bk (1 - s) * BK (1 - s) * L')) * hexp
        refine ⟨hmain, hmain, fun hU hB => ?_⟩
        rw [hB, mul_zero, zero_mul] at a4
        exact hU a4)
  have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hr := hroot z⁻¹ hz'
  rw [one_mul, one_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hPk0 hQK0), Polynomial.rootMultiplicity_mul (mul_ne_zero hQk0 hPK0)] at hr
  have e1 := hformK z hz
  have e2 := hformk z hz
  rw [Fin.sum_univ_one] at e1
  simp only [YK, Real.rpow_zero, Complex.ofReal_one, mul_one, Matrix.cons_val_zero] at e1
  have e3 : ∑ w ∈ V', o w (z ^ fd' w) = (QK_.rootMultiplicity z⁻¹ : ℤ) - PK_.rootMultiplicity z⁻¹ := e1
  rw [e2, e3]
  omega

end GeneralLinearForms.Proofs₂.InducedPoleOrdersProof
