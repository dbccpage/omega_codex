import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralEquivariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma single_rw (j : Fin n) (z : 𝕜) : (single (0 : Fin (n + 1)) j.succ z : Matrix _ _ 𝕜) = rwM (Pi.single j z) := by
  ext a b
  unfold rwM
  rw [of_apply, Matrix.single_apply]
  by_cases ha : a = 0
  · subst ha
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [Fin.succ_ne_zero]
    · by_cases hi : j = i
      · subst hi; simp
      · have : j.succ ≠ i.succ := fun e => hi (Fin.succ_injective _ e)
        simp [this, Pi.single_apply, Ne.symm hi]
  · simp [ha, Ne.symm ha]

theorem main : LieDerivativeRules → InducedSpaceStability → WhittakerTypeLieAction → RestrictionOfDerivative → St_res → FirstRowIntegralConvergence → FirstRowIntegrationByParts → FirstRowIntegralWhittakerType := by
  intro _ hk1d htypL hrE hres hJc hJp0 𝕜 _ _ _ μ n c M l hSD hC hT hD J hJ F hF a b z hab
  have hli : li (single a b z) F ∈ NormalisedPrincipalSeries (n := n + 1) M := (hk1d 𝕜 (n + 1) M F F hF hF).2.1 _
  obtain ⟨hint, -⟩ := hJc 𝕜 μ n c M l hSD hC hD
  rw [hJ _ hli, hJ F hF]
  have hp0 := hJp0 𝕜 μ n c M l hSD hC hD F hF
  obtain ⟨b', rfl⟩ : ∃ b', b = Fin.succ b' := ⟨b.pred (fun e => by subst e; exact absurd hab (Fin.not_lt_zero _)), (Fin.succ_pred _ _).symm⟩
  refine Fin.cases (motive := fun a => a < b'.succ → li (single a b'.succ z) F ∈ NormalisedPrincipalSeries (n := n + 1) M →
      FirstRowIntegral μ c l (li (single a b'.succ z) F) = (if a.val + 1 = b'.succ.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * z) : ℝ) else 0) * FirstRowIntegral μ c l F) ?_ (fun a' => ?_) a hab hli
  · intro _ _
    have := hp0 (fun _ => 1) b' z (Or.inr rfl)
    simp only [one_mul] at this
    unfold FirstRowIntegral
    rw [single_rw, this]
    by_cases h0 : b'.val = 0
    · have h1 : (0 : Fin (n + 1)).val + 1 = b'.succ.val := by simp [h0]
      rw [if_pos h0, if_pos h1, integral_const_mul]; ring
    · have h1 : ¬ (0 : Fin (n + 1)).val + 1 = b'.succ.val := by simp; omega
      rw [if_neg h0, if_neg h1, zero_mul]
  · intro hab' hli'
    have hab'' : a' < b' := Fin.succ_lt_succ_iff.mp hab'
    have hTL := (htypL 𝕜 n c M l hC).1 hT
    have h2 := hp0 (fun x => x a') b' z (Or.inl ⟨a', hab''.ne, rfl⟩)
    have hb0 : b'.val ≠ 0 := by have : a'.val < b'.val := hab''; omega
    rw [if_neg hb0] at h2
    set κ : ℂ := (if a'.val + 1 = b'.val then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * z) : ℝ) else 0) with hκ
    have hpt : ∀ x : Fin n → 𝕜, l (JacquetFunctionals.res (li (rwM (Pi.single b' (x a' * z))) F) x) * ek (-(c * sup 0 (ur x))) =
        l (JacquetFunctionals.res (li (single a'.succ b'.succ z) F) x) * ek (-(c * sup 0 (ur x))) - κ * (l (JacquetFunctionals.res F x) * ek (-(c * sup 0 (ur x)))) := by
      intro x
      rw [(hrE 𝕜 n F x hF.1).2 a' b' z hab'', map_add, hTL _ ((hres 𝕜 n M x).1 F hF) a' b' z hab'']
      ring
    simp only [hpt] at h2
    rw [integral_sub (hint _ hli') ((hint F hF).const_mul κ), integral_const_mul, sub_eq_zero] at h2
    unfold FirstRowIntegral
    rw [h2]
    have : (a'.succ.val + 1 = b'.succ.val) ↔ (a'.val + 1 = b'.val) := by simp
    simp only [hκ, this]

end GeneralLinearForms.Proofs₂.JacquetIntegralEquivariance
