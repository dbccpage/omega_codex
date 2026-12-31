import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinRecursion.ConjugateCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MellinTransform.ReciprocalGamma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MellinTransformRecursion (cc_ne character_basicParameter_eq conj_character_eq cj conj_holExponent_conjParameter)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def sh (n : ℕ) : CharacterEntry := (0, ((n : ℂ) - 1) / 2 - n)

theorem character_shift_eq_modulus_div (t : 𝕜ˣ) : ch (sh n) t = ((md t.val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) / (md t.val : ℂ) ^ n := by
  have hp : 0 < md t.val := by unfold md; exact pow_pos (norm_pos_iff.2 t.ne_zero) _
  have h1 : (md t.val : ℂ) = exp (Real.log (md t.val)) := by rw [← ofReal_exp, Real.exp_log hp]
  simp only [ArchimedeanWhittaker.ch, sh, zpow_zero, one_mul]
  rw [Real.rpow_def_of_pos hp, ofReal_exp]
  conv_rhs => rw [h1]
  rw [← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem rA_add_e1_add_sh (x : CharacterEntry) : rA 𝕜 (x + e1 𝕜 + sh n) + ((n : ℂ) - 1) / 2 = rA 𝕜 x := by
  simp only [rA, e1, sh, Prod.snd_add, Prod.fst_add]
  rcases MellinContinuation.realDim_eq_one_or_two 𝕜 with h | h <;> rw [h] <;> push_cast <;> ring

theorem extendByZero_div_modulus_eq_of_forall {A B : GL (Fin n) 𝕜 → ℂ} (h : ∀ y, A y / (md (dt y).val : ℂ) ^ n = B y) :
    (fun m : Mx n 𝕜 => ex0 A m / (md (of m).det : ℂ) ^ n) = ex0 B := by
  funext m
  unfold ex0
  split_ifs with hm
  · exact h hm.unit
  · simp

theorem extendByZero_const_mul (c : ℂ) (A : GL (Fin n) 𝕜 → ℂ) (m : Mx n 𝕜) : ex0 (fun y => c * A y) m = c * ex0 A m := by
  unfold ex0
  split_ifs <;> simp

theorem core [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hpd : PartialDerivativeRulesOnGroup) (hchd : DetCharacterShiftsDiagonalOperators) (hcapA : TwistedCapelliIdentityOnGroup) (hibp : ArchimedeanModels.DetDerivIntegrationByParts) (μ : Measure 𝕜)
    (F : GL (Fin n) 𝕜 → ℂ) (hF : SmoothAt (MonoidHom.id _) F) (l : Multiset ℂ) (hc : ∀ u y, capelli (MonoidHom.id _) u F y = (l.map (u + ·)).prod * F y)
    (β β' : Mx n 𝕜 → ℂ) (x : CharacterEntry) (hμ : μ.IsAddHaarMeasure) (hβ : Cpt β) (hβs : ContDiff ℝ (⊤ : ℕ∞) β)
    (hβ' : ∀ y : GL (Fin n) 𝕜, β' y.val = partialDerivDet (fun y => β y.val) y) :
    GeneralLinearIntegral μ (fun y => β' y.val * F y * ch (x + e1 𝕜) (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      (-1) ^ n * (l.map (rA 𝕜 x + ·)).prod * GeneralLinearIntegral μ (fun y => β y.val * F y * ch x (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ)) := by
  have hadd : ∀ (a b : CharacterEntry) (t : 𝕜ˣ), ch (a + b) t = ch a t * ch b t := (hch 𝕜).2.2.2.2.1
  set f : GL (Fin n) 𝕜 → ℂ := fun y => ch (x + e1 𝕜 + sh n) (dt y) * F y with hf
  have hfs : SmoothAt (MonoidHom.id _) f := ((hpd 𝕜 n _ (hchd 𝕜 n (x + e1 𝕜 + sh n)).1).2.2.1 F hF).1
  have hp : ∀ g, partialDerivDet f g = (l.map (rA 𝕜 x + ·)).prod * (F g * ch (x + sh n) (dt g)) := by
    intro g
    have h := hcapA 𝕜 n F (x + e1 𝕜 + sh n) g hF
    rw [rA_add_e1_add_sh, hc] at h
    have hne : cc g.val.det ≠ 0 := cc_ne (dt g)
    have e : ch (x + e1 𝕜 + sh n) (dt g) = cc g.val.det * ch (x + sh n) (dt g) := by
      rw [hadd, hadd, hadd, character_basicParameter_eq]
      show _ * cc g.val.det * _ = _
      ring
    rw [e] at h
    apply mul_left_cancel₀ hne
    rw [← h]; ring
  unfold GeneralLinearIntegral
  push_cast
  rw [extendByZero_div_modulus_eq_of_forall (B := fun g => partialDerivDet (fun y => β y.val) g * f g), extendByZero_div_modulus_eq_of_forall (B := fun g => β g.val * (F g * ch (x + sh n) (dt g))),
    hibp 𝕜 μ n β f hμ hβ hβs hfs, mul_assoc]
  · congr 1
    rw [← integral_const_mul]
    congr 1
    funext m
    rw [← extendByZero_const_mul]
    congr 1
    funext g
    rw [hp]; ring
  · intro y
    rw [hadd, character_shift_eq_modulus_div]; ring
  · intro y
    rw [hβ', hf]
    simp only
    rw [hadd _ (sh n), character_shift_eq_modulus_div]; ring

end GeneralLinearForms.Proofs₂.CapelliZetaIntegral
