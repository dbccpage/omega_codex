import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.Statement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

theorem one_le_finprod {α : Type*} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a := by
  by_cases hf : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hf.toFinset) (by simp)]
    have := Finset.prod_le_prod₀ (s := hf.toFinset) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun a _ => h a)
    simpa using this
  · rw [finprod_of_infinite_mulSupport hf]

theorem lq_pos {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) : (0 : ℝ) < ((LocalCorrespondence.lf v).q : ℝ) := by
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem epsShape : ArtinGaloisProofs.TensorFunctionalEquation.EpsShape := by
  intro hP k _ _ f g hf hg a ε r φ ψ η D Φ hL hφ hψ hT hD hΦ
  set M := ((|discr k| : ℤ) : ℝ) ^ η.n * ∏ᶠ v, RamanujanSelberg.q v ^ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (disc_one k _)
    (one_le_finprod _ fun v => one_le_pow₀ (q_one v))
  have hMpos : 0 < M := by linarith
  refine ⟨hMpos, ?_⟩
  obtain ⟨hcof, habs⟩ := hP.1.epsAbs a ε r hL k f g η D Φ hf hg (Or.inr ⟨φ, ψ, hφ, hψ, hT⟩) hD hΦ
  have hmono := hP.2.2.2.2.2.2.2.1.2.1 a ε r hL
  choose b fv hb hbf using fun v => (hmono (LocalCorrespondence.lf v) (D v) η.n (η.fin v) (Φ v) (hΦ v)).1
  have hSf := Filter.eventually_cofinite.1 hcof
  set S := hSf.toFinset
  have hE : ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = ∏ v ∈ S, (η.fin v).eps ε (Φ v) (D v).ψ s := by
    intro s
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra hvS
    apply hv
    have : ¬ ¬ (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) = 0 ∧ ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s = 1) := by
      intro h; exact hvS (hSf.mem_toFinset.2 h)
    exact (not_not.1 this).2 s
  set B : ℂ := ∏ v ∈ S, b v
  set Lg : ℝ := ∑ v ∈ S, (fv v : ℝ) * Real.log ((LocalCorrespondence.lf v).q : ℝ)
  have hq0 : ∀ v : RamanujanSelberg.Pl k, ((LocalCorrespondence.lf v).q : ℂ) ≠ 0 := fun v => by
    have := lq_pos v; exact_mod_cast this.ne'
  have hform : ∀ s, ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = B * Complex.exp (-(Lg : ℂ) * s) := by
    intro s
    rw [hE s, Finset.prod_congr rfl (fun v _ => hbf v s), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_congr rfl (fun v _ => Complex.cpow_def_of_ne_zero (hq0 v) _), ← Complex.exp_sum]
    congr 1
    have hl : ∀ v : RamanujanSelberg.Pl k, Complex.log ((LocalCorrespondence.lf v).q : ℂ) = ((Real.log ((LocalCorrespondence.lf v).q : ℝ) : ℝ) : ℂ) := fun v => by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (le_of_lt (lq_pos v))]
    simp only [hl, Lg]
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hnorm : ∀ s : ℂ, ‖B‖ * Real.exp (-Lg * s.re) = M ^ (1 / 2 - s.re) := by
    intro s
    rw [← habs s, hform s, norm_mul, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re]
  have h0 := hnorm 0
  have h1 := hnorm 1
  simp only [Complex.zero_re, mul_zero, Real.exp_zero, mul_one, Complex.one_re] at h0 h1
  have hB : ‖B‖ = M ^ (1 / 2 : ℝ) := by rw [h0]; norm_num
  have hBpos : 0 < ‖B‖ := by rw [hB]; exact Real.rpow_pos_of_pos hMpos _
  have hL : Lg = Real.log M := by
    have h2 : Real.exp (-Lg) = M ^ (-1 : ℝ) := by
      have : M ^ (1 / 2 - 1 : ℝ) = M ^ (1 / 2 : ℝ) * M ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hMpos]; norm_num
      rw [this, ← hB] at h1
      have := mul_left_cancel₀ hBpos.ne' h1
      simpa using this
    rw [Real.rpow_neg_one, ← Real.exp_log hMpos, ← Real.exp_neg] at h2
    have := Real.exp_injective h2
    linarith
  refine ⟨B * (M : ℂ) ^ (-(1 / 2 : ℂ)), ?_, fun u => ?_⟩
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hMpos, hB]
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    rw [hre, ← Real.rpow_add hMpos]; norm_num
  · rw [hform, mul_assoc]
    congr 1
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    rw [Complex.cpow_def_of_ne_zero hMc, Complex.cpow_def_of_ne_zero hMc, ← Complex.exp_add,
      ← Complex.ofReal_log hMpos.le, ← hL]
    congr 1
    ring
end ArtinGaloisProofs.TensorFunctionalEquation
