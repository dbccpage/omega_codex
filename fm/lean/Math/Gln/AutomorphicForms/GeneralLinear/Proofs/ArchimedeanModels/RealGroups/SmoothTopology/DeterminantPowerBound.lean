import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerMellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.CharacterBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SmoothDeterminantTwist
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem smooth_mul₃ {f f' : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (hf' : Sm f') : Sm fun g => f g * f' g := by
  intro g
  obtain ⟨Φ, h1, h2⟩ := hf g
  obtain ⟨Φ', h1', h2'⟩ := hf' g
  exact ⟨fun x => Φ x * Φ' x, h1.mul h1', fun h => congrArg₂ (· * ·) (h2 h) (h2' h)⟩

theorem has_lie {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => f (g * ex X t)) (lie (MonoidHom.id _) X f g) 0 := by
  obtain ⟨Φ, h1, h2⟩ := hf g
  have d1 : DifferentiableAt ℝ Φ (vl (ex X 0)) := dat U_open h1 (mem_U _)
  have d2 : DifferentiableAt ℝ (fun t : ℝ => Φ (vl (ex X t))) 0 :=
    DifferentiableAt.comp (g := Φ) (f := fun t : ℝ => vl (ex X t)) 0 d1 (ex_deriv X).differentiableAt
  have e : (fun t : ℝ => f (g * ex X t)) = fun t : ℝ => Φ (vl (ex X t)) := by
    ext t; exact h2 (ex X t)
  rw [← e] at d2
  exact d2.hasDerivAt

theorem has_mp (X : Matrix (Fin n) (Fin n) 𝕜) (g : GL (Fin n) 𝕜) (z : ℂ) :
    HasDerivAt (fun t : ℝ => mp (g * ex X t).val.det z) (mp g.val.det z * (z * (dd 𝕜 * RCLike.re X.trace : ℝ))) 0 := by
  have hd : HasDerivAt (fun u : ℝ => (ex X u).val.det) X.trace 0 :=
    GeneralLinearForms.Proofs₂.CellWordDerivatives.det_d (E := fun u : ℝ => (ex X u).val) (by rw [ex_zero]; rfl) (fun a b => exp_entry X a b)
  have h0 : (ex X 0).val.det = 1 := by rw [ex_zero]; simp
  have hc : g.val.det ≠ 0 := by
    have : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
    exact this.ne_zero
  have := GeneralLinearForms.Proofs₂.CellWordDerivatives.mp_d hd h0 hc z
  simpa only [Units.val_mul, det_mul] using this

theorem tr_re (p : Fin n × Fin n × Bool) :
    (RCLike.re (single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1)).trace : ℝ) = if p.1 = p.2.1 ∧ p.2.2 = false then 1 else 0 := by
  obtain ⟨a, b, ε⟩ := p
  by_cases h : a = b
  · subst h
    cases ε <;> simp [Matrix.trace_single_eq_same]
  · simp [Matrix.trace_single_eq_of_ne _ _ _ h, h]

theorem mp_pow (z : ℂ) : ∃ q : ℕ, ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖mp g.val.det z‖ ≤ (n.factorial : ℝ) ^ q * C ^ (n * q) := by
  refine ⟨⌈‖z‖ * dd 𝕜⌉₊, fun g C hC hg => ?_⟩
  set c : ℝ := n.factorial * C ^ n with hc
  have c1 : 1 ≤ c := by
    have a1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
    have a2 : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hC
    nlinarith
  have e : g.val.det * g.inv.det = 1 := by rw [← det_mul, g.val_inv, det_one]
  have t0 : g.val.det ≠ 0 := left_ne_zero_of_mul_eq_one e
  have d1 : ‖g.val.det‖ ≤ c := GeneralLinearForms.Proofs₂.CellWordDerivatives.det_bd fun a b => (hg a b).1
  have d2 : ‖g.val.det‖⁻¹ ≤ c := by
    have : ‖g.val.det‖⁻¹ = ‖g.inv.det‖ := by
      rw [← norm_inv]; congr 1; exact inv_eq_of_mul_eq_one_right e
    rw [this]; exact GeneralLinearForms.Proofs₂.CellWordDerivatives.det_bd fun a b => (hg a b).2
  refine (GeneralLinearForms.Proofs₂.CellWordDerivatives.mp_bd t0 d1 d2 z).trans ?_
  have c0 : 0 < c := by linarith
  have : Real.exp (‖z‖ * (dd 𝕜 * Real.log c)) = c ^ (‖z‖ * dd 𝕜 : ℝ) := by
    rw [Real.rpow_def_of_pos c0]; congr 1; ring
  rw [this, pow_mul, ← mul_pow, ← hc, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le c1 (Nat.le_ceil _)

end GeneralLinearForms.Proofs₂.SmoothDeterminantTwist
