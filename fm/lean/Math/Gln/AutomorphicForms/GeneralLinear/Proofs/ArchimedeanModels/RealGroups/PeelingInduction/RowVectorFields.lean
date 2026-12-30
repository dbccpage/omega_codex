import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.UnipotentRow
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.BlockDeterminant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def wv (b : Fin l) (c : 𝕜) : Fin 1 → Fin l → 𝕜 := fun _ b' => if b' = b then c else 0

theorem Xm_wv_eq_single (b : Fin l) (c : 𝕜) : UpperRowMatrix₃ (wv b c) = single i0 (ArchimedeanModels.lw b) c := by
  rw [Xm_eq_sum_single, Finset.sum_eq_single b]
  · simp [wv]
  · intro b' _ h; simp [wv, h]
  · simp

theorem exp_single_eq_rowUnipotent (b : Fin l) (c : 𝕜) (t : ℝ) : ex (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c) t = hi (wv b ((t : 𝕜) * c)) := by
  apply Units.ext
  have hne : (ArchimedeanModels.lw b : Fin (1 + l)) ≠ i0 := by
    intro h; have := congrArg Fin.val h; simp [ArchimedeanModels.lw, i0] at this
  rw [ex, IsUnit.unit_spec, InfinitesimalCharacterLowerRank.exp_sq0 _ (by rw [smul_mul_smul_comm, single_mul_single_of_ne _ _ _ _ hne, smul_zero]), hi_val, Xm_wv_eq_single, smul_single]
  rfl

theorem uni_hi (u : Fin 1 → Fin l → 𝕜) : Uni (hi u) := by
  intro a b hab
  rw [hi_val, Matrix.add_apply, one_apply]
  have : UpperRowMatrix₃ u a b = 0 := by
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
    rcases x with x | x
    · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
      rcases y with y | y
      · simp only [finSumFinEquiv_apply_left, Xm_castAdd_castAdd]
      · exfalso
        have := Fin.le_def.1 hab
        simp at this
    · simp only [finSumFinEquiv_apply_right, Xm_natAdd_eq_zero]
  rw [this, add_zero]

theorem hasDerivAt_addChar_mul (x : 𝕜) : HasDerivAt (fun τ : ℝ => ek ((τ : 𝕜) * x)) (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ)) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ))).cexp
  have h2 := h.comp_ofReal
  have e : (fun τ : ℝ => ek ((τ : 𝕜) * x)) = fun y : ℝ => cexp (id (y : ℂ) * (2 * Real.pi * I * dd 𝕜 * (RCLike.re x : ℝ))) := by
    ext τ
    unfold ek
    congr 1
    rw [RCLike.re_ofReal_mul]
    push_cast
    simp only [id]
    ring
  rw [e]
  simpa using h2

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem apply_a1_mul_hi_eq_ek_mul (hl : 0 < l) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (ℓ : X →ₗ[ℂ] ℂ)
    (tr : ∀ v ∈ 𝒱, ∀ g, R g v ∈ 𝒱) (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v)
    (v : X) (hv : v ∈ 𝒱) (t : 𝕜ˣ) (w : Fin 1 → Fin l → 𝕜) :
    ℓ (R (a1 t * hi w) v) = ek (t.val * w 0 ⟨0, hl⟩) * ℓ (R (a1 t) v) := by
  rw [a1_hi, map_mul]
  show ℓ (R (hi (t.val • w)) (R (a1 t) v)) = _
  rw [ty _ (tr v hv _) _ (uni_hi _), sup_hi hl]
  rfl

theorem fld_row (hl : 0 < l) (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ)
    (hR : SmoothVectorSpace R 𝒱 𝔑) (hc : Ctv 𝔑 𝒱 ℓ) (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v)
    (v : X) (hv : v ∈ 𝒱) (t : 𝕜ˣ) (b : Fin l) (ε : Bool) :
    ℓ (R (a1 t) (vectorDerivative R (i0, ArchimedeanModels.lw b, ε) v)) =
      (if (⟨0, hl⟩ : Fin l) = b then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (t.val * (if ε then (RCLike.I : 𝕜) else 1)) : ℝ) else 0) * ℓ (R (a1 t) v) := by
  rw [← ((hR.smoothAtAndDerivativeEq ℓ hc v hv).2 _ _)]
  set c : 𝕜 := if ε then (RCLike.I : 𝕜) else 1 with hcd
  have e : (fun τ : ℝ => ℓ (R (a1 t * (MonoidHom.id _) (Matrix.isUnit_exp ((τ : 𝕜) • single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c)).unit) v)) =
      fun τ : ℝ => ek ((τ : 𝕜) * (if (⟨0, hl⟩ : Fin l) = b then t.val * c else 0)) * ℓ (R (a1 t) v) := by
    ext τ
    have := exp_single_eq_rowUnipotent b c τ
    unfold ex at this
    rw [MonoidHom.id_apply, this, apply_a1_mul_hi_eq_ek_mul hl R 𝒱 ℓ hR.tr ty v hv]
    congr 2
    simp only [wv]
    split_ifs <;> ring
  show deriv (fun τ : ℝ => ℓ (R (a1 t * (MonoidHom.id _) (Matrix.isUnit_exp ((τ : 𝕜) • single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c)).unit) v)) 0 = _
  rw [e, ((hasDerivAt_addChar_mul _).mul_const _).deriv]
  congr 1
  split_ifs <;> simp

end GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
