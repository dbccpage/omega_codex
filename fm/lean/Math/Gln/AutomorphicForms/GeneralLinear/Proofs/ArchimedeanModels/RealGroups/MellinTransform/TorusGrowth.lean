import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.FirstRow

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinTransformConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance GeneralLinearForms.Proofs₂.MellinContinuation GeneralLinearForms.Proofs₂.MellinTransformRecursion

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def MaxNormInvNorm (t : 𝕜ˣ) : ℝ := max ‖t.val‖ ‖t.val‖⁻¹

theorem Cm_one (t : 𝕜ˣ) : 1 ≤ MaxNormInvNorm t := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  unfold MaxNormInvNorm
  rcases le_total 1 ‖t.val‖ with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ hp).2 h)

theorem Bn_Cm_a1 (t : 𝕜ˣ) : HasEntriesBoundedBy (MaxNormInvNorm t) (a1 t : GL (Fin (1 + l)) 𝕜) := by
  have h1 := Cm_one t
  have ha : ‖t.val‖ ≤ MaxNormInvNorm t := le_max_left _ _
  have hb : ‖t.val‖⁻¹ ≤ MaxNormInvNorm t := le_max_right _ _
  have h01 : ∀ (a b : Fin l), ‖(1 : Matrix (Fin l) (Fin l) 𝕜) a b‖ ≤ MaxNormInvNorm t := by
    intro a b
    rw [one_apply]; split_ifs <;> simp <;> linarith
  intro a b
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  constructor
  · show ‖(reindex finSumFinEquiv finSumFinEquiv (fromBlocks (dg fun _ : Fin 1 => t).val 0 0 (1 : GL (Fin l) 𝕜).val)) _ _‖ ≤ _
    rcases x with x | x <;> rcases y with y | y
    · simp [dg, Subsingleton.elim x y, ha]
    · simp; linarith
    · simp; linarith
    · simpa using h01 x y
  · show ‖(reindex finSumFinEquiv finSumFinEquiv (fromBlocks (dg fun _ : Fin 1 => t).inv 0 0 (1 : GL (Fin l) 𝕜).inv)) _ _‖ ≤ _
    rcases x with x | x <;> rcases y with y | y
    · simp [dg, Subsingleton.elim x y, hb]
    · simp; linarith
    · simp; linarith
    · simpa using h01 x y

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

def E2 (hl : 0 < l) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (v : X) : X := (-I) • vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, true) v + vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) v

def it (hl : 0 < l) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) : ℕ → X → X
  | 0, v => v
  | M + 1, v => it hl R M (E2 hl R v)

theorem E2_mem (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (v : X) (hv : v ∈ 𝒱) : E2 hl R v ∈ 𝒱 :=
  𝒱.add_mem (𝒱.smul_mem _ (hR.fl v hv _)) (hR.fl v hv _)

theorem iterate_mem_smoothVectorSpace (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (M : ℕ) : ∀ v ∈ 𝒱, it hl R M v ∈ 𝒱 := by
  induction M with
  | zero => intro v hv; exact hv
  | succ M ih => intro v hv; exact ih _ (E2_mem hl hR v hv)

theorem E2_nrm (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (v : X) (hv : v ∈ 𝒱) (N : ℕ) (B : ℝ) (h : 𝔑 (N + 1) v B) : 𝔑 N (E2 hl R v) (2 * B) := by
  have := hR.nl _ (hR.fl v hv (i0, ArchimedeanModels.lw ⟨0, hl⟩, true)) _ (hR.fl v hv (i0, ArchimedeanModels.lw ⟨0, hl⟩, false)) (-I) N B B (hR.nd v hv N B _ h) (hR.nd v hv N B _ h)
  have e : ‖(-I : ℂ)‖ * B + B = 2 * B := by simp; ring
  rw [e] at this
  exact this

theorem it_bound_two_pow_mul (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (N M : ℕ) : ∀ v ∈ 𝒱, ∀ B, 𝔑 (N + M) v B → 𝔑 N (it hl R M v) (2 ^ M * B) := by
  induction M with
  | zero => intro v _ B h; simpa [it] using h
  | succ M ih =>
    intro v hv B h
    have := ih _ (E2_mem hl hR v hv) _ (E2_nrm hl hR v hv (N + M) B h)
    rw [pow_succ, mul_assoc]
    exact this

theorem E2_rel (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) (v : X) (hv : v ∈ 𝒱) (t : 𝕜ˣ) :
    ℓ (R (a1 t) (E2 hl R v)) = cst 𝕜 * cc t.val * ℓ (R (a1 t) v) := by
  unfold E2
  simp only [map_smul, map_add, smul_eq_mul]
  rw [fld_row hl R 𝒱 𝔑 ℓ hR hc ty v hv, fld_row hl R 𝒱 𝔑 ℓ hR hc ty v hv]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, re_I, cc, cst]
  push_cast
  ring

theorem whittaker_torus_iterate_eq_pow_mul (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) (t : 𝕜ˣ) (M : ℕ) :
    ∀ v ∈ 𝒱, ℓ (R (a1 t) (it hl R M v)) = (cst 𝕜 * cc t.val) ^ M * ℓ (R (a1 t) v) := by
  induction M with
  | zero => intro v _; simp [it]
  | succ M ih =>
    intro v hv
    show ℓ (R (a1 t) (it hl R M (E2 hl R v))) = _
    rw [ih _ (E2_mem hl hR v hv), E2_rel hl hR ℓ hc ty v hv, pow_succ]
    ring

theorem cst_norm : 1 ≤ ‖cst 𝕜‖ := by
  have h1 : 1 ≤ dd 𝕜 := by rcases realDim_eq_one_or_two 𝕜 with h | h <;> omega
  have h2 : (1 : ℝ) ≤ dd 𝕜 := by exact_mod_cast h1
  unfold cst
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_gt_three]

theorem bound (hrp : FunctionalCoefficientsSmooth) (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) :
    ∃ (r N : ℕ) (A : ℝ), ∀ (M : ℕ), ∀ v ∈ 𝒱, ∀ B, 𝔑 (N + M) v B → ∀ t : 𝕜ˣ, ‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * ‖t.val‖ ^ M ≤ A * (2 ^ M * B) * MaxNormInvNorm t ^ r := by
  obtain ⟨r, N, A, h⟩ := (hrp 𝕜 (1 + l) X R 𝒱 𝔑 ℓ z hR hc).2
  refine ⟨r, N, A, fun M v hv B hB t => ?_⟩
  have h1 := h _ (iterate_mem_smoothVectorSpace hl hR M v hv) _ (it_bound_two_pow_mul hl hR N M v hv B hB) (a1 t) (MaxNormInvNorm t) (Cm_one t) (Bn_Cm_a1 t)
  refine le_trans ?_ h1
  unfold TwistedWhittakerCoefficient
  rw [whittaker_torus_iterate_eq_pow_mul hl hR ℓ hc ty t M v hv, norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, RealOrComplexCharacters.cc_norm, mul_pow]
  have h2 : 1 ≤ ‖cst 𝕜‖ ^ M := one_le_pow₀ cst_norm
  have h3 : 0 ≤ ‖ℓ (R (a1 t) v)‖ * ‖mp (a1 t : GL (Fin (1 + l)) 𝕜).val.det z‖ * ‖t.val‖ ^ M := by positivity
  nlinarith

end GeneralLinearForms.Proofs₂.MellinTransformConvergence
