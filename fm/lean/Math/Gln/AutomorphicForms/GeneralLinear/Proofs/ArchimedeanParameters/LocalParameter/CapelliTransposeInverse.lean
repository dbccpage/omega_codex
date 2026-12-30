import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.DixmierMalliavin.SmoothCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterListDuality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem transpose_inv_mul {R : Type} [CommRing R] {n : ℕ} (a b : GL (Fin n) R) : transposeInverse₃ (a * b) = transposeInverse₃ a * transposeInverse₃ b := by
  apply Units.ext
  show (b.inv * a.inv)ᵀ = a.invᵀ * b.invᵀ
  rw [transpose_mul]

theorem transpose_inv_one_of_commRing {R : Type} [CommRing R] {n : ℕ} : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  apply Units.ext
  show ((1 : GL (Fin n) R).inv)ᵀ = 1
  simp

theorem transpose_inv_transpose_inv {R : Type} [CommRing R] {n : ℕ} (a : GL (Fin n) R) : transposeInverse₃ (transposeInverse₃ a) = a := by
  apply Units.ext
  show (a.valᵀ)ᵀ = a.val
  rw [transpose_transpose]

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem transposeInv_exp_smul (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) :
    transposeInverse₃ (Matrix.isUnit_exp ((t : 𝕜) • X)).unit = (Matrix.isUnit_exp (((-t : ℝ) : 𝕜) • Xᵀ)).unit := by
  apply Units.ext
  show (((Matrix.isUnit_exp ((t : 𝕜) • X)).unit⁻¹ : GL (Fin n) 𝕜).val)ᵀ = _
  rw [Matrix.coe_units_inv, IsUnit.unit_spec, IsUnit.unit_spec, ← Matrix.exp_neg, ← Matrix.exp_transpose]
  congr 1
  simp [transpose_smul]

section gen
variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (θ : H → H) (hm : ∀ a b, θ (a * b) = θ a * θ b) (hj : ∀ x, θ (j x) = j (transposeInverse₃ x))
include hm hj

theorem lie_t (X : Matrix (Fin n) (Fin n) 𝕜) (F : H → ℂ) (x : H) : lie j X (fun y => F (θ y)) x = -lie j Xᵀ F (θ x) := by
  unfold lie
  simp only [hm, hj, transposeInv_exp_smul]
  have := deriv_comp_neg (fun t : ℝ => F (θ x * j (Matrix.isUnit_exp ((t : 𝕜) • Xᵀ)).unit)) 0
  rw [neg_zero] at this
  exact this

theorem smoothAt_comp_theta (F : H → ℂ) (h : SmoothAt j F) : SmoothAt j fun y => F (θ y) := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := h (θ g)
  refine ⟨fun x => Φ fun a b => (Matrix.of x)⁻¹ b a, ?_, fun y => ?_⟩
  · refine h1.comp (contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_) fun x hx => ?_
    · exact GeneralLinearForms.Proofs₂.DixmierMalliavinGeneralLinear.contDiffOn_inv_apply (fun x : Fin n → Fin n → 𝕜 => Matrix.of x) (fun p q => contDiff_apply_apply ℝ 𝕜 p q) _ (fun x hx => hx) b a
    · show (Matrix.of fun a b => (Matrix.of x)⁻¹ b a).det ≠ 0
      have e : (Matrix.of fun a b => (Matrix.of x)⁻¹ b a) = ((Matrix.of x)⁻¹)ᵀ := rfl
      have hx' : (Matrix.of x).det ≠ 0 := hx
      rw [e, det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hx'
  · show F (θ (g * j y)) = _
    rw [hm, hj, h2]
    congr 1
    funext a b
    show ((y⁻¹ : GL (Fin n) 𝕜).val)ᵀ a b = _
    rw [Matrix.coe_units_inv]
    rfl
end gen

theorem lie_c {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (s : ℂ) (F : H → ℂ) (x : H) : lie j X (fun y => s * F y) x = s * lie j X F x := by
  unfold lie
  exact deriv_const_mul_field s

abbrev J : GL (Fin n) 𝕜 →* GL (Fin n) 𝕜 := MonoidHom.id _

theorem dE_comp_transpose_inv (a b : Fin n) (s : ℂ) (F : GL (Fin n) 𝕜 → ℂ) (x : GL (Fin n) 𝕜) : elementaryLieDerivative J a b (fun y => s * F (transposeInverse₃ y)) x = -s * elementaryLieDerivative J b a F (transposeInverse₃ x) := by
  unfold elementaryLieDerivative
  rw [lie_c J _ s (fun y => F (transposeInverse₃ y)), lie_c J _ s (fun y => F (transposeInverse₃ y)), lie_t J transposeInverse₃ transpose_inv_mul (fun _ => rfl), lie_t J transposeInverse₃ transpose_inv_mul (fun _ => rfl), transpose_single, transpose_single]
  ring

theorem fold_t (α β : Fin n → Fin n) (P : Fin n → Prop) [DecidablePred P] (c : Fin n → ℂ) (F : GL (Fin n) 𝕜 → ℂ) (l : List (Fin n)) :
    l.foldr (fun b f x => elementaryLieDerivative J (α b) (β b) f x + if P b then c b * f x else 0) (fun x => F (transposeInverse₃ x)) =
      fun x => (-1) ^ l.length * l.foldr (fun b f x => elementaryLieDerivative J (β b) (α b) f x + if P b then (-c b) * f x else 0) F (transposeInverse₃ x) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldr_cons, ih, List.length_cons]
    funext x
    rw [dE_comp_transpose_inv]
    split_ifs <;> ring

theorem cap_t (capR : ArchimedeanModels.CapelliOperatorRowDeterminant) (F : GL (Fin n) 𝕜 → ℂ) (hF : SmoothAt J F) (u : ℂ) (x : GL (Fin n) 𝕜) :
    capelli J u (fun y => F (transposeInverse₃ y)) x = (-1) ^ n * capelli J (-u) F (transposeInverse₃ x) := by
  rw [capR 𝕜 n F (-u) (transposeInverse₃ x) hF]
  unfold capelli
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fold_t (fun b => σ b) (fun b => b) (fun b => σ b = b) (fun b => u + ((n : ℂ) - 1) / 2 - b.val)]
  simp only [List.length_finRange]
  have e : (fun (b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) (x : GL (Fin n) 𝕜) => elementaryLieDerivative J b (σ b) f x + if σ b = b then -(u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) =
      fun a h y => elementaryLieDerivative J a (σ a) h y + if σ a = a then (-u - ((n : ℂ) - 1) / 2 + a.val) * h y else 0 := by
    funext b f x
    congr 2
    ring
  rw [e]
  ring

end GeneralLinearForms.Proofs₂.ParameterListDuality
