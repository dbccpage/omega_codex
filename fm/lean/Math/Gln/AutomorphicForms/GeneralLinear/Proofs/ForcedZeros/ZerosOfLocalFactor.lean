import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZerosOfLocalFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

theorem pts (Q : ℝ) (hQ : 2 ≤ Q) (α : ℂ) (hα : α ≠ 0) (j : ℕ) :
    α * conj α * (Q : ℂ) ^ (-((2 * (Real.log ‖α‖ / Real.log Q) : ℝ) + 2 * Real.pi * j / Real.log Q * I : ℂ)) = 1 := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hl : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlc : (Real.log Q : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  rw [Complex.cpow_def_of_ne_zero hQc, ← Complex.ofReal_log hQ0.le]
  have e1 : (Real.log Q : ℂ) * (-((2 * (Real.log ‖α‖ / Real.log Q) : ℝ) + 2 * Real.pi * j / Real.log Q * I : ℂ))
      = ((-(2 * Real.log ‖α‖) : ℝ) : ℂ) + ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast; field_simp; ring
  rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.ofReal_exp, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  have : Real.exp (-(2 * Real.log ‖α‖)) = (‖α‖ ^ 2)⁻¹ := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn, sq]
  rw [this, mul_inv_cancel₀ (by positivity)]; simp

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_herm → RankinSelbergIntegrals.St_G3 → WhittakerRays.RayIndependentOfCharacter → ForcedZeros.ConjugateFormRay → ForcedZeros.St_z2 → WhittakerRays.St_half := by
  intro hq herm hG hrc hcj hz k _ _ _ _ v f α hR
  by_contra hlt
  have hge : 1 / 2 ≤ ht v α := not_lt.mp hlt
  have hα : α ≠ 0 := hR.1
  obtain ⟨φ, ⟨hc, hsame, -⟩, -⟩ := hR.2
  have hE : ∀ᶠ w in cofinite, ∃ a, Sat w f.φ a := hsame.mono fun w ⟨a, h, _⟩ => ⟨a, h⟩
  have hfin : {w | ¬ ∃ a, Sat w f.φ a}.Finite := hE
  obtain ⟨g, -, hg, hgR⟩ := hcj k v 1 f α hR
  have hgR' : Ray v g (conj α) := (hrc k v (-1) g (conj α) (by simp)).mp hgR
  obtain ⟨S₀, hS₀⟩ := hz k v f g α (conj α) hR hgR'
  set S : Finset (Pl k) := insert v (hfin.toFinset ∪ S₀) with hS
  have hex : ∀ w, ∃ a : Multiset ℂ, w ∉ S → Sat w f.φ a := by
    intro w
    by_cases h : ∃ a, Sat w f.φ a
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd (by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hfin.mem_toFinset.mpr h))) h'⟩
  choose a ha using hex
  have hPa : Par f S a := fun w hw => ha w hw
  have hPb : Par g S fun w => (a w).map (·⁻¹) := by
    intro w hw
    have h1 := hg w _ (ha w hw)
    have h2 := herm k f w _ (ha w hw)
    have : (a w).map (·⁻¹) = (a w).map conj := by
      conv_lhs => rw [← h2]
      rw [Multiset.map_map]; simp
    show Sat w g.φ ((a w).map (·⁻¹))
    rw [this]; exact h1
  obtain ⟨H, hd, hnz, hcase⟩ := hG k f f S a a hPa hPa
  obtain ⟨u', hu'⟩ := hS₀ S (fun x hx => by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) a _ (by simp [hS]) hPa hPb
  rcases hcase with ⟨u, -, hEu⟩ | ⟨hno, -⟩
  · have hq2 := (hq k).1 v
    have hl : 0 < Real.log (q v) := Real.log_pos (by linarith)
    have key : ∀ j : ℕ, ((2 * (Real.log ‖α‖ / Real.log (q v)) : ℝ) + 2 * Real.pi * j / Real.log (q v) * I : ℂ) = 1 + u' * I := by
      intro j
      by_contra hne
      have hre : ((2 * (Real.log ‖α‖ / Real.log (q v)) : ℝ) + 2 * Real.pi * j / Real.log (q v) * I : ℂ).re
          = 2 * ht v α := by
        have : (2 * Real.pi * j / Real.log (q v) * I : ℂ) = ((2 * Real.pi * j / Real.log (q v) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this]; simp [ht]
      refine hnz _ (by rw [hre]; linarith) (hu' H u hd hEu _ (by rw [hre]; linarith) hne ?_)
      exact pts (q v) hq2 α hα j
    have h01 := (key 0).trans (key 1).symm
    have him := congrArg Complex.im h01
    have e : ∀ j : ℕ, ((2 * (Real.log ‖α‖ / Real.log (q v)) : ℝ) + 2 * Real.pi * j / Real.log (q v) * I : ℂ).im
        = 2 * Real.pi * j / Real.log (q v) := by
      intro j
      have : (2 * Real.pi * j / Real.log (q v) * I : ℂ) = ((2 * Real.pi * j / Real.log (q v) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this]; simp
    rw [e, e] at him
    have : 0 < 2 * Real.pi * ((1 : ℕ) : ℝ) / Real.log (q v) := by have := Real.pi_pos; positivity
    rw [← him] at this
    simp at this
  · exact hno ⟨0, fun w _ => by simp [qs]⟩

end GeneralLinearForms.Proofs₂.ZerosOfLocalFactor
