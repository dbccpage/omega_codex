import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.HeckeCharacterOnUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)
open GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.Proofs₂.IdeleNormTwist (nrm tw tw_char localComponent_normTwist)
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 (localCharacter_mul₅ cu_zpow_eq_zpow val_one)

variable {k : Type} [Field k] [NumberField k]

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → ConverseTheoremPreliminaries.UnitaryCharacterExtension₂ → LocalCharacterExtendsOfCancellation := by
  intro hB hq _ hX k _ _ v ξ N t T L' hN hξ t0 ht hvT hT
  have hb := hB.bas k
  have L := hB.ln k
  obtain ⟨χ, hχ, hu⟩ := step0 hb hX v ξ N t T L' hN hξ t0 ht hvT hT
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  have e : ‖ϖ.val‖ = (q v)⁻¹ := by rw [((hb.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
  have q2 := (hq k).1 v
  have l0 : Real.log ‖ϖ.val‖ ≠ 0 := by
    rw [e, Real.log_inv, neg_ne_zero]
    exact (Real.log_pos (by linarith)).ne'
  have n1 : ‖cu χ v ϖ‖ = 1 := hχ.abs _
  have c0 : cu χ v ϖ ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  set c : ℂ := ((ξ ϖ : ℂˣ) : ℂ) / cu χ v ϖ with hc
  have nc : ‖c‖ = 1 := by rw [hc, norm_div, n1, nrm ξ N hN hξ, div_one]
  have hce : exp ((Complex.arg c : ℂ) * I) = c := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rwa [nc, Complex.ofReal_one, one_mul] at this
  let τ : ℝ := Complex.arg c / Real.log ‖ϖ.val‖
  let θ : (Ad k)ˣ →* ℂ := χ * tw L τ
  have hθ : ∀ x, cu θ v x = cu χ v x * cu (tw L τ) v x := fun x => rfl
  have h1 : cu θ v ϖ = ((ξ ϖ : ℂˣ) : ℂ) := by
    rw [hθ, localComponent_normTwist, div_mul_cancel₀ _ l0, hce, hc, mul_div_cancel₀ _ c0]
  have h2 : ∀ y : (v.adicCompletion k)ˣ, Valued.v y.val = 1 → cu θ v y = ((ξ y : ℂˣ) : ℂ) := fun y hy => by
    rw [hθ, localComponent_normTwist, hu y hy, (val_one hb y.val).1 hy]; simp
  refine ⟨θ, ⟨hχ.cont.mul (tw_char L τ).cont, fun z => ?_, fun x => ?_⟩, fun x => ?_⟩
  · show ‖χ z * tw L τ z‖ = 1
    rw [norm_mul, hχ.abs, (tw_char L τ).abs, one_mul]
  · show χ _ * tw L τ _ = 1
    rw [hχ.triv, (tw_char L τ).triv, one_mul]
  · have x0 : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).mpr x.ne_zero
    set j : ℤ := WithZero.log (Valued.v x.val) with hj
    have hx : Valued.v x.val = WithZero.exp j := (WithZero.exp_log x0).symm
    have hy : Valued.v ((ϖ ^ j * x : (v.adicCompletion k)ˣ)).val = 1 := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hϖ, hx, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have hxe : x = ϖ ^ (-j) * (ϖ ^ j * x) := by rw [← mul_assoc, ← _root_.zpow_add]; simp
    generalize ϖ ^ j * x = y at hy hxe
    rw [hxe, localCharacter_mul₅, cu_zpow_eq_zpow, h1, h2 _ hy, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]

end GeneralLinearForms.Proofs₂.HeckeCharacterExtension₅
