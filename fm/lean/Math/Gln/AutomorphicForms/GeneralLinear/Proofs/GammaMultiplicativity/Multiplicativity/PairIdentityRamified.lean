import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedMultiplicativity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.PairIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.PairIdentity (q_gt)

namespace GeneralLinearForms.Proofs₂.PairIdentityRamified

theorem main : LocalOperatorPreservesFactorisation → RamifiedIsobaricSumCharacters → St_pair → IdentityOfEqualOrders → RamifiedIsobaricIdentityParameters := by
  intro haaT hyX hpair hpidn
  intro k _ _ _ _ v m c S ϖ f af e fj e1 B z' Ξ w' κ' o_f o_1 P Q t₀ μd μv V β z Φ w κ hm hv hUn hϖ hCD hS hGf hG1 hGC ht0 hCut hSw' hβ hAA hFk hSw hw1
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  obtain ⟨hAA', hFk'⟩ := haaT k v (m + 1) c S (shiftedPowerSystem e 0 z) Φ w κ μd hv hAA hFk hw1
  obtain ⟨Y, o'', hYS, hYG, hYsum⟩ := hyX k v S af e (m + 1) B fj e1 z z' o_f o_1 hS hGf hG1
  obtain ⟨PΓ, QΓ, ρ, hPΓ, hQΓ, hρ, hrel, hdiv⟩ := hpair k v m c S (shiftedPowerSystem e 0 z) (af + pw z') ϖ _ Ξ (act μd w) w' κ κ' t₀ μv V Y o'' hm hv hUn hϖ hAA' hCD.aa hFk' hCD.fk ht0 hSw hSw' hCut hYS hYG
  have hsq : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(q v) := Real.sqrt_pos.mpr hq0
    exact_mod_cast this.ne'
  have hqc : ∀ a : ℝ, (((q v) ^ a : ℝ) : ℂ) ≠ 0 := fun a => by
    have : (0 : ℝ) < (q v) ^ a := Real.rpow_pos_of_pos hq0 a
    exact_mod_cast this.ne'
  have hTor : β ∈ Tor (m + 1) := fun j => by rw [hβ j]; exact hqc _
  refine hpidn (m + 1) ((√(q v) : ℝ) : ℂ)⁻¹ _ P Q PΓ QΓ β ρ (inv_ne_zero hsq) (fun j => (hGC j).1) (fun j => (hGC j).2.1) hPΓ hQΓ hTor hρ
    (fun x hx hxn => by
      have := hrel x hx hxn
      have e : (x * ((√(q v) : ℝ) : ℂ))⁻¹ = ((√(q v) : ℝ) : ℂ)⁻¹ / x := by
        rw [mul_inv, div_eq_mul_inv, mul_comm]
      rw [e] at this
      exact this) ?_
  intro t ht
  rw [hdiv t ht, hYsum t]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : t / β j = t * (((q v) ^ z j : ℝ) : ℂ) := by
    rw [hβ j, Real.rpow_neg hq0.le, Complex.ofReal_inv, div_inv_eq_mul]
  rw [(hGC j).2.2 _ (div_ne_zero ht (hTor j)), hd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_add hq0, Complex.ofReal_mul, mul_assoc]

end GeneralLinearForms.Proofs₂.PairIdentityRamified
