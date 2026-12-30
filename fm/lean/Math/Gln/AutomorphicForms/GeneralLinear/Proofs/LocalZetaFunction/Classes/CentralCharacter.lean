import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassCentralCharacter
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet

theorem unit_of {H : Type} [Group H] (φ : H → ℂ) (w : H) (c : ℂ) (C : ℝ) (hb : ∀ y, ‖φ y‖ ≤ C) (y₀ : H) (h0 : φ y₀ ≠ 0) (h : ∀ y, φ (y * w) = c * φ y) : ‖c‖ = 1 := by
  have hp : ∀ (N : ℕ) y, φ (y * w ^ N) = c ^ N * φ y := by
    intro N
    induction N with
    | zero => intro y; simp
    | succ N ih => intro y; rw [pow_succ, ← mul_assoc, h, ih, pow_succ]; ring
  have n0 : 0 < ‖φ y₀‖ := norm_pos_iff.2 h0
  have hC : 0 < C := lt_of_lt_of_le n0 (hb y₀)
  refine le_antisymm ?_ ?_
  · by_contra hc
    push_neg at hc
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C / ‖φ y₀‖) hc
    have := hb (y₀ * w ^ N)
    rw [hp, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ n0] at hN
    linarith
  · by_contra hc
    push_neg at hc
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos n0 hC) hc
    have h1 := hp N (y₀ * (w ^ N)⁻¹)
    rw [inv_mul_cancel_right] at h1
    have h2 := hb (y₀ * (w ^ N)⁻¹)
    have h3 := congrArg norm h1
    rw [norm_mul, norm_pow] at h3
    rw [lt_div_iff₀ hC] at hN
    have : ‖c‖ ^ N * ‖φ (y₀ * (w ^ N)⁻¹)‖ ≤ ‖c‖ ^ N * C := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith

section mats
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem scalar_central_GL (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]
end mats

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cusp → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → St_cau := by
  intro _ _ _ _ _ _ _ _ _ _ _ k _ _ _ f φ S hCl
  obtain ⟨h, -, -⟩ := hCl
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h.ne
  have hy₀' : φ y₀ ≠ 0 := hy₀
  obtain ⟨C, hC⟩ := h.bdd
  choose c hc using h.cen
  refine ⟨c, fun z => unit_of φ (blockScalarDiagonal f.n z) (c z) C hC y₀ hy₀' (fun y => by rw [← scalar_central_GL]; exact hc z y), fun ψ hψ => ?_⟩
  refine Submodule.span_induction (p := fun ψ _ => Au c ψ) ?_ ?_ ?_ ?_ hψ
  · rintro ψ ⟨y, -, rfl⟩
    refine ⟨⟨h.cont.comp (continuous_id.mul continuous_const), C, fun g => hC _⟩, fun γ g _ => ?_, fun z g => ?_⟩
    · show φ (rat γ * g * y) = φ (g * y)
      rw [mul_assoc]; exact h.inv γ _
    · show φ (blockScalarDiagonal f.n z * g * y) = c z * φ (g * y)
      rw [mul_assoc]; exact hc z _
  · exact ⟨⟨continuous_const, 0, fun g => by simp⟩, fun _ _ _ => rfl, fun z g => by simp⟩
  · rintro a b _ _ ⟨⟨a1, Ca, a2⟩, a3, a4⟩ ⟨⟨b1, Cb, b2⟩, b3, b4⟩
    refine ⟨⟨a1.add b1, Ca + Cb, fun g => le_trans (norm_add_le _ _) (add_le_add (a2 g) (b2 g))⟩, fun γ g hγ => ?_, fun z g => ?_⟩
    · show a _ + b _ = a _ + b _
      rw [a3 γ g hγ, b3 γ g hγ]
    · show a _ + b _ = c z * (a _ + b _)
      rw [a4, b4, mul_add]
  · rintro r a _ ⟨⟨a1, Ca, a2⟩, a3, a4⟩
    refine ⟨⟨continuous_const.mul a1, ‖r‖ * Ca, fun g => ?_⟩, fun γ g hγ => ?_, fun z g => ?_⟩
    · show ‖r * a g‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (a2 g) (norm_nonneg _)
    · show r * a _ = r * a _
      rw [a3 γ g hγ]
    · show r * a _ = c z * (r * a _)
      rw [a4]; ring

end GeneralLinearForms.Proofs₂.ClassCentralCharacter
