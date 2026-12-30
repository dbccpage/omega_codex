import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeTranslation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicFlatSections
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ExpFamily (lam : GL (Fin n) 𝕜 → ℂ) (s : ℂ) : GL (Fin n) 𝕜 → ℂ := fun g => exp (s * lam g)

variable {lam : GL (Fin n) 𝕜 → ℂ}

theorem Sm_Ex_of_Sm (h : Sm lam) (s : ℂ) : Sm (ExpFamily lam s) := by
  refine smooth_of_forall_exists_representative fun g0 => ?_
  obtain ⟨Φ, H⟩ := rep_of h g0
  refine ⟨fun x => exp (s * Φ x), (contDiffOn_const.mul H.sm).cexp, fun h => ?_⟩
  show exp (s * lam (g0 * h)) = _
  rw [H.eq h]

theorem li_Ex_eq_mul (h : Sm lam) (s : ℂ) (X : Matrix (Fin n) (Fin n) 𝕜) : li X (ExpFamily lam s) = fun g => s * li X lam g * ExpFamily lam s g := by
  funext x
  obtain ⟨Φ, H⟩ := rep_one h
  have h1 := H.chain (curve1 x X)
  have h2 := (h1.const_mul s).cexp
  rw [lieDeriv_eq_deriv, lieDeriv_eq_deriv, h1.deriv]
  refine h2.deriv.trans ?_
  rw [oneParameterCurve_zero, mul_one]
  show _ = _ * exp (s * lam x)
  ring

theorem fld_mul (k1b : LieDerivativeRules) (h : Sm lam) (s : ℂ) {u : GL (Fin n) 𝕜 → ℂ} (hu : Sm u) (q : Fin n × Fin n × Bool) :
    fld q (u * ExpFamily lam s) = (s • (fld q lam * u) + fld q u) * ExpFamily lam s := by
  have := (k1b 𝕜 n u (ExpFamily lam s) hu (Sm_Ex_of_Sm h s) (single q.1 q.2.1 (if q.2.2 then RCLike.I else 1))).2.2.2.2
  show li _ _ = (s • (li _ _ * u) + li _ _) * _
  rw [this, li_Ex_eq_mul h]
  funext g
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hol_mul (k1 : St_k1) (k1b : LieDerivativeRules) (hs : JacquetFunctionals.St_hs) (h : Sm lam) (w : List (Fin n × Fin n × Bool)) (H : ℂ → GL (Fin n) 𝕜 → ℂ) (hH : HS H) :
    (∀ x, Differentiable ℂ fun s => wordDerivative w (H s * ExpFamily lam s) x) ∧ Continuous fun p : ℂ × GL (Fin n) 𝕜 => wordDerivative w (H p.1 * ExpFamily lam p.1) p.2 := by
  induction w using List.reverseRecOn generalizing H with
  | nil =>
    have hc : Continuous lam := (k1 𝕜 n lam lam h h).1
    refine ⟨fun x => ?_, ?_⟩
    · have h1 : Differentiable ℂ fun s => H s x := (hH.1 []).1 x
      show Differentiable ℂ fun s => H s x * exp (s * lam x)
      fun_prop
    · have h1 : Continuous fun p : ℂ × GL (Fin n) 𝕜 => H p.1 p.2 := (hH.1 []).2
      show Continuous fun p : ℂ × GL (Fin n) 𝕜 => H p.1 p.2 * exp (p.1 * lam p.2)
      fun_prop
  | append_singleton w q ih =>
    simp only [wordDeriv_concat₂, fld_mul k1b h _ (hH.2 _)]
    have a1 := hs 𝕜 n H H (fun _ => 0) hH hH (differentiable_const _)
    exact ih _ (hs 𝕜 n _ _ (fun s => s) (a1.2.2.2.2 (fld q lam) (Sm_fld_of_Sm₂ h q)) (a1.2.1 _) differentiable_id).1

theorem hs_const (k1 : St_k1) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : HS fun _ : ℂ => f :=
  ⟨fun w => ⟨fun _ => differentiable_const _, (k1 𝕜 n _ _ (Sm_wdk_of_Sm hf w) hf).1.comp continuous_snd⟩, fun _ => hf⟩

theorem hs_flat (k1 : St_k1) (k1b : LieDerivativeRules) (hs : JacquetFunctionals.St_hs) (h : Sm lam) {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) : HS fun s => f * ExpFamily lam s :=
  ⟨fun w => hol_mul k1 k1b hs h w _ (hs_const k1 hf), fun s => smooth_mul_of_smooth hf (Sm_Ex_of_Sm h s)⟩

end GeneralLinearForms.Proofs₂.HolomorphicFlatSections
