import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CompactSupportIntegrals

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrderRatio
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanConverse

variable (𝕜 : Type) [RCLike 𝕜]

theorem wt0 : wt 𝕜 0 = 0 := by unfold wt; split_ifs <;> simp

theorem differentiable_invLFactor_add (i : ℤ) (z : ℂ) : Differentiable ℂ fun s : ℂ => iL 𝕜 (i, s + z) := by
  unfold iL
  by_cases h : dd 𝕜 = 1
  · simp only [if_pos h]
    exact differentiable_Gammaℝ_inv.comp ((differentiable_id.add_const z).add_const _)
  · simp only [if_neg h]
    exact differentiable_Gammaℂ_inv.comp ((differentiable_id.add_const z).add_const _)

theorem differentiable_iL_one_sub_add (i : ℤ) (z : ℂ) : Differentiable ℂ fun s : ℂ => iL 𝕜 (i, 1 - (s + z)) := by
  have e : (fun s : ℂ => iL 𝕜 (i, 1 - (s + z))) = fun s : ℂ => iL 𝕜 (i, -s + (1 - z)) := by
    funext s; congr 2; ring
  rw [e]
  exact (differentiable_invLFactor_add 𝕜 i (1 - z)).comp (differentiable_id.neg : Differentiable ℂ fun s : ℂ => -s)

theorem differentiable_pL (L : Multiset CharacterEntry) : Differentiable ℂ (pL 𝕜 L) := by
  induction L using Multiset.induction_on with
  | empty => unfold pL; simp
  | cons x L ih =>
    have e : pL 𝕜 (x ::ₘ L) = fun s => iL 𝕜 (x.1, s + x.2) * pL 𝕜 L s := by
      funext s; unfold pL; rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e]; exact (differentiable_invLFactor_add 𝕜 _ _).mul ih

theorem differentiable_pRr (L : Multiset CharacterEntry) : Differentiable ℂ (reducedGammaFactorProd 𝕜 L) := by
  induction L using Multiset.induction_on with
  | empty => unfold reducedGammaFactorProd; simp
  | cons x L ih =>
    have e : reducedGammaFactorProd 𝕜 (x ::ₘ L) = fun s => iR 𝕜 (x.1, s + x.2) * reducedGammaFactorProd 𝕜 L s := by
      funext s; unfold reducedGammaFactorProd; rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e]
    refine Differentiable.mul ?_ ih
    show Differentiable ℂ fun s : ℂ => I ^ (-(wt 𝕜 x.1 : ℤ)) * iL 𝕜 (-x.1, 1 - (s + x.2))
    exact (differentiable_iL_one_sub_add 𝕜 (-x.1) x.2).const_mul _

def ExpSquareProduct (L : Multiset CharacterEntry) (s : ℂ) : ℂ := (L.map fun x => exp ((s + x.2) ^ 2)).prod

theorem Ex_ne (L : Multiset CharacterEntry) (s : ℂ) : ExpSquareProduct L s ≠ 0 := by
  unfold ExpSquareProduct
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
  exact exp_ne_zero _ hx

theorem leftFactor_eq_expSquareProduct_mul (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft 𝕜 L s = ExpSquareProduct L s * pL 𝕜 L s := by
  unfold GaussianGammaProductLeft ExpSquareProduct pL; rw [← Multiset.prod_map_mul]

theorem rightFactor_eq_expSquareProduct_mul_reducedGamma (L : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight 𝕜 L s = ExpSquareProduct L s * reducedGammaFactorProd 𝕜 L s := by
  unfold GaussianGammaProductRight ExpSquareProduct reducedGammaFactorProd; rw [← Multiset.prod_map_mul]

theorem invLFactor_ne_zero_of_im_pos (s : ℂ) (hs : 0 < s.im) : iL 𝕜 ((0 : ℤ), s) ≠ 0 := by
  unfold iL
  simp only [wt0, Nat.cast_zero, add_zero, zero_div]
  split_ifs
  · refine inv_ne_zero fun h => ?_
    obtain ⟨m, hm⟩ := Gammaℝ_eq_zero_iff.1 h
    rw [hm] at hs; simp at hs
  · refine inv_ne_zero ?_
    rw [Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero fun m hm => ?_)
    · rw [Ne, cpow_eq_zero_iff]; intro h
      have : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
      exact this h.1
    · rw [hm] at hs; simp at hs

end GeneralLinearForms.Proofs₂.PoleOrderRatio
