import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Transvections.Commutators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementaryConjugateGeneration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

open GeneralLinearForms.Proofs₂.DifferenceOfSumsFirstPart

theorem transvection_maximalCompact (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) (i j : Fin n) (h : i ≠ j) (c : u.adicCompletion k) (hc : ‖c‖ ≤ 1) :
    tv i j h c ∈ KO u n := by
  have key : ∀ c : u.adicCompletion k, ‖c‖ ≤ 1 → ∀ a b, ‖transvection i j c a b‖ ≤ 1 := fun c hc a b => by
    rw [transvection, Matrix.add_apply]
    refine GeneralLinearForms.Proofs₂.LinearEquationInLattice.add_le B u _ _ ?_ ?_
    · rw [one_apply]; split_ifs <;> simp
    · rw [single_apply]; split_ifs <;> simp [hc]
  exact (C.ko u _).2 fun a b => ⟨key c hc a b, key (-c) (by rwa [norm_neg]) a b⟩

theorem firstTransvection_eq_transvection {R : Type} [Field R] (h : (0 : Fin (n + 3)) ≠ 1) (t : R) : x01 (n + 3) t = tv 0 1 h t := by
  apply Units.ext
  rw [elementaryUnipotent_val]
  show 1 + ElementaryNilpotent _ t = transvection 0 1 t
  rw [transvection]
  congr 1
  ext a b
  rw [Nn_apply, single_apply]
  by_cases h : a.val = 0 ∧ b.val = 1
  · rw [if_pos h, if_pos ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩]
  · rw [if_neg h, if_neg fun h' => h ⟨by rw [← h'.1]; rfl, by rw [← h'.2]; rfl⟩]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SymmetricFunctions.LocalIwasawaDecomposition₃ → ArchimedeanConverse.GluingContentIndependence := by
  intro hB hC _ k _ _ u n ϖ S hn hϖ hK hd x t
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  have B := hB k
  have C := hC k (n + 3)
  obtain ⟨w1, w0⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif B hϖ
  have g := grow S (fun c => ‖c‖ ≤ 1) (by simp) ϖ.val⁻¹ (fun i j h c hc => hK (transvection_maximalCompact B C u i j h c hc)) (fun j h c hc => by
    have hj : ¬ j.val < 1 := fun h' => h (Fin.ext (by rw [Fin.val_zero]; omega))
    have e : tv 0 j h (ϖ.val⁻¹ * c) = (blockScalarDiagonal 1 ϖ)⁻¹ * tv 0 j h c * blockScalarDiagonal 1 ϖ := by
      rw [conj_diag (blockScalarDiagonal 1 ϖ) (fun a => if a.val < 1 then ϖ.val else 1) rfl
        (fun i => by split_ifs; exacts [ϖ.ne_zero, one_ne_zero])]
      congr 1
      simp [hj]
    rw [e]
    exact hd _ (transvection_maximalCompact B C u 0 j h c hc))
  have all : ∀ i j h c, tv i j h c ∈ S := fun i j h c => by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (‖c‖ + 1)⁻¹ by positivity) w1
    have h1 : ‖ϖ.val ^ m * c‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      calc _ ≤ (‖c‖ + 1)⁻¹ * (‖c‖ + 1) := mul_le_mul hm.le (by linarith) (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have := g m i j h _ h1
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ϖ.ne_zero, one_pow, one_mul] at this
  have h01 : (0 : Fin (n + 3)) ≠ 1 := fun h => by simp [Fin.ext_iff] at h
  refine (Subgroup.closure_le S).2 ?_ (conj_mem x _ (Subgroup.subset_closure ⟨0, 1, h01, t, firstTransvection_eq_transvection h01 t⟩))
  rintro g ⟨i, j, h, c, rfl⟩
  exact all i j h c

end GeneralLinearForms.Proofs₂.ElementaryConjugateGeneration
