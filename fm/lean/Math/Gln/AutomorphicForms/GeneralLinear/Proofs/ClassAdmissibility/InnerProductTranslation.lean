import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.FormsOfClass

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.InnerProductTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k]

theorem char_eq (wa : AdelicAnalysis.CharacterWeakApproximation) {η η' : (Ad k)ˣ →* ℂ} (h : IsChar η) (h' : IsChar η') (he : ∀ᶠ v in cofinite, ∃ e : ℂ, ‖e‖ = 1 ∧ IsUnramifiedWithValueAt η v e ∧ IsUnramifiedWithValueAt η' v e) : η = η' := by
  let χ : (Ad k)ˣ →* ℂ := η * ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ).comp η'
  have hχ : ∀ z, χ z = η z * conj (η' z) := fun z => rfl
  have c : IsChar χ := ⟨by
      have : (χ : (Ad k)ˣ → ℂ) = fun z => η z * conj (η' z) := funext hχ
      rw [this]; exact h.cont.mul (Complex.continuous_conj.comp h'.cont), fun z => by rw [hχ, norm_mul, RCLike.norm_conj, h.abs, h'.abs, one_mul], fun x => by rw [hχ, h.triv, h'.triv]; simp⟩
  have fin : {v : Pl k | ¬ ∃ e : ℂ, ‖e‖ = 1 ∧ IsUnramifiedWithValueAt η v e ∧ IsUnramifiedWithValueAt η' v e}.Finite := he
  have := wa k χ fin.toFinset c fun v hv t j ht => by
    have hv' : ∃ e : ℂ, ‖e‖ = 1 ∧ IsUnramifiedWithValueAt η v e ∧ IsUnramifiedWithValueAt η' v e := by
      by_contra hn; exact hv (fin.mem_toFinset.2 hn)
    obtain ⟨e, e1, c1, c2⟩ := hv'
    rw [hχ, c1 t j ht, c2 t j ht, map_zpow₀, ← mul_zpow, Complex.mul_conj, Complex.normSq_eq_norm_sq, e1]
    simp
  ext z
  have e := DFunLike.congr_fun this z
  rw [hχ] at e
  have n1 : η' z * conj (η' z) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h'.abs]; simp
  have : η z = η z * (η' z * conj (η' z)) := by rw [n1, mul_one]
  rw [this, mul_left_comm, e]
  simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → AdelicAnalysis.CharacterWeakApproximation → ReductionTheory.St_sl → ReductionTheory.St_right → ConverseTheoremPreliminaries.SliceMeasureIntegration → KernelsHeckeCharacters.St_sa2 → ClassInnerProductProperties := by
  intro _ _ _ _ _ hchar _ _ _ _ wa sl _ _ _ k _ _ _ _ f φ ψ hφ hψ
  obtain ⟨B, hsl⟩ := sl k f.n f.pos
  have cen : ∀ χ : G k f.n → ℂ, InCuspidalClass f χ → ∃ η, IsChar η ∧ (∀ z g, χ (blockScalarDiagonal f.n z * g) = η z * χ g) ∧ ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ ‖a.prod‖ = 1 ∧ IsUnramifiedWithValueAt η v a.prod := fun χ hχ => by
    obtain ⟨hc, hs, -⟩ := hχ
    obtain ⟨η, h1, h2, h3⟩ := (hchar k).1 ⟨f.n, f.pos, χ, hc⟩
    refine ⟨η, h1, h2, ?_⟩
    filter_upwards [hs] with v ⟨a, a1, a2⟩
    exact ⟨a, a1, (h3 v a a2).2, (h3 v a a2).1⟩
  obtain ⟨ηf, f1, -, f3⟩ := (hchar k).1 f
  have same : ∀ χ : G k f.n → ℂ, InCuspidalClass f χ → ∀ z g, χ (blockScalarDiagonal f.n z * g) = ηf z * χ g := fun χ hχ => by
    obtain ⟨η, h1, h2, h3⟩ := cen χ hχ
    have : η = ηf := char_eq wa h1 f1 (by
      filter_upwards [h3] with v ⟨a, a1, a2, a3⟩
      exact ⟨a.prod, a2, a3, (f3 v a a1).1⟩)
    rw [← this]; exact h2
  have n1 : ∀ z, ηf z * conj (ηf z) = 1 := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, f1.abs]; simp
  have pip : ∀ F F' : G k f.n → ℂ, per 0 (fun g => F g * conj (F' g)) = ip F F' := fun F F' => by
    unfold per ip mu0; simp
  have prod : ∀ (a b : G k f.n → ℂ) (y y' : G k f.n), InCuspidalClass f a → InCuspidalClass f b → ∃ C, Measurable (fun g => a (g * y) * conj (b (g * y'))) ∧ IsInvariantRationalUnipotentFromRow f.n (fun g => a (g * y) * conj (b (g * y'))) ∧
      (∀ g, ‖a (g * y) * conj (b (g * y'))‖ ≤ C) ∧ ∀ x g, a (blockScalarDiagonal f.n (zr k x) * g * y) * conj (b (blockScalarDiagonal f.n (zr k x) * g * y')) = exp (-(f.n * (0 : ℝ) * x) * I) * (a (g * y) * conj (b (g * y'))) := fun a b y y' ha hb => by
    obtain ⟨Ca, hCa⟩ := ha.1.bdd
    obtain ⟨Cb, hCb⟩ := hb.1.bdd
    refine ⟨Ca * Cb, ?_, fun γ g _ => ?_, fun g => ?_, fun x g => ?_⟩
    · exact ((ha.1.cont.comp (continuous_id.mul continuous_const)).mul (Complex.continuous_conj.comp (hb.1.cont.comp (continuous_id.mul continuous_const)))).measurable
    · beta_reduce
      rw [mul_assoc, mul_assoc, cl_inv ha γ _ (fun _ _ h => absurd h (by omega)), cl_inv hb γ _ (fun _ _ h => absurd h (by omega))]
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) ((norm_nonneg _).trans (hCa 1))
    · rw [mul_assoc, mul_assoc, same a ha, same b hb, map_mul]
      have := n1 (zr k x)
      simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      linear_combination (a (g * y) * conj (b (g * y'))) * this
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · obtain ⟨C, m, i, bd, eq⟩ := prod φ ψ y 1 hφ hψ
    simp only [mul_one] at m i bd eq
    exact (hsl 0 C _ m i bd eq).2.1
  · obtain ⟨C, m, i, bd, eq⟩ := prod φ ψ 1 y⁻¹ hφ hψ
    simp only [mul_one] at m i bd eq
    have := (hsl 0 C _ m i bd eq).2.2.1 y
    simp only [mul_inv_cancel_right, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at this
    rw [← pip, ← pip]
    exact this
  · obtain ⟨u, hu⟩ := (hchar k).2 ηf f1
    obtain ⟨C, hC⟩ := hφ.1.bdd
    have nn : (f.n : ℂ) ≠ 0 := by exact_mod_cast f.pos.ne'
    have := (hsl (u / f.n) C φ hφ.1.cont.measurable (cl_inv hφ) hC fun x g => by
      rw [same φ hφ, hu]
      congr 2
      push_cast
      field_simp).2.2.2.2 hφ.1.cont hφ.1.ne
    rw [pip] at this
    intro e
    rw [e] at this
    simp at this

end GeneralLinearForms.Proofs₂.InnerProductTranslation
