import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PolynomialVectors.NonzeroMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

def conv {n : ℕ} (β : Mx n ℝ → ℂ) (f : GL (Fin n) ℝ → ℂ) : GL (Fin n) ℝ → ℂ :=
  fun g => ∫ x, ex0 (fun y => f (g * (MonoidHom.id (GL (Fin n) ℝ)) y)) x * β x ∂muM volume n n

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r1 → ConverseTheoremPreliminaries.St_r2 → St_ext → ContinuousFunctionalCoefficients → ConvolutionDerivativeBound → St_den := by
  intro hwl hr1 hr2 hext hcv hsm n c l hbd hl hex
  obtain ⟨f0, hf0, hlf0⟩ := hex
  obtain ⟨-, hspan, hsg, hpoly⟩ := hext n c
  obtain ⟨N, C, hC⟩ := id hl
  have hcontV : ∀ f ∈ SmoothRealPrincipalSeries n c, Continuous f := fun f hf => (hr1 n f hf.2).1
  have hone : ∀ f : GL (Fin n) ℝ → ℂ, (fun x => f (x * 1)) = f := fun f => funext fun x => by rw [mul_one]
  have hid : ∀ F : GL (Fin n) ℝ → ℂ, (fun y => F (1 * (MonoidHom.id (GL (Fin n) ℝ)) y)) = F :=
    fun F => funext fun y => by simp
  have hL := (hcv n c l hbd hl f0 hf0).1
  have hL1 : l (fun x => f0 (x * 1)) ≠ 0 := by rw [hone]; exact hlf0
  obtain ⟨β, hβ, hβs, hβne⟩ := bump _ hL hL1
  have hc0 : Cnv volume (MonoidHom.id _) β f0 (conv β f0) := fun g => rfl
  obtain ⟨-, hc0'⟩ := (hcv n c l hbd hl f0 hf0).2 (conv β f0) β hβ hc0
  have hlf0' : l (conv β f0) ≠ 0 := by
    have := hc0' 1
    simp only [MonoidHom.id_apply, one_mul] at this
    rw [hone] at this
    rw [this]; exact hβne
  obtain ⟨A, hA⟩ := hsm n c β N hbd hβ hβs
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = ‖l (conv β f0)‖ / (2 * (|C * A| + 1)) := ⟨_, rfl⟩
  have hn0 : 0 < ‖l (conv β f0)‖ := norm_pos_iff.mpr hlf0'
  have hδ : 0 < δ := by rw [hδd]; positivity
  obtain ⟨P, hP⟩ := stoneWeierstrass_entryPolynomials n f0 (hcontV f0 hf0) {o | transposeInverse₃ o = o} (hr2 n).1 δ hδ
  have hQn := avg_near hwl (fun i => (c i).1) P f0 (hsg f0 hf0) δ (fun o ho => hP o ho)
  obtain ⟨p, hp, hpQ⟩ := hpoly (avg (fun i => (c i).1) P) (signAverage_signType _ P)
  refine ⟨p, ⟨hp, _, hpQ⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  have hcp : Cnv volume (MonoidHom.id _) β p (conv β p) := fun g => rfl
  obtain ⟨-, hcp'⟩ := (hcv n c l hbd hl p hp).2 (conv β p) β hβ hcp
  have hlp : l (conv β p) = 0 := by
    have := hcp' 1
    simp only [MonoidHom.id_apply, one_mul] at this
    rw [hone] at this
    rw [this]
    have hz : (fun y => l (fun x => p (x * y))) = fun _ => 0 := funext fun y => hcon _
    rw [hz]
    simp [ex0]
  have hu : p - f0 ∈ SmoothRealPrincipalSeries n c := by
    rw [← hspan]
    exact Submodule.sub_mem _ (Submodule.subset_span hp) (Submodule.subset_span hf0)
  have hcu := convolution_sub β hβ f0 p (conv β f0) (conv β p) (hcontV f0 hf0) (hcontV p hp) hc0 hcp
  have hPB : HasOrthogonalDerivativeBound 0 (p - f0) δ := by
    intro w hw x hx
    have : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst this
    show ‖p x - f0 x‖ ≤ δ
    rw [hpQ x hx, norm_sub_rev]
    exact (hQn x hx).le
  have hPBN := hA (p - f0) hu _ δ hcu hPB
  have hu' := ((hcv n c l hbd hl (p - f0) hu).2 _ β hβ hcu).1
  have hb := hC _ hu' (A * δ) hPBN
  rw [map_sub, hlp, zero_sub, norm_neg] at hb
  have h1 : C * (A * δ) ≤ |C * A| * δ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le
  have h2 : δ * (2 * (|C * A| + 1)) = ‖l (conv β f0)‖ := by
    rw [hδd]; field_simp
  have h3 : 0 ≤ |C * A| := abs_nonneg _
  nlinarith

end GeneralLinearForms.GodementJacquet.PolynomialVectorDensity
