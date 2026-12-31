import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.CosetDeterminant

open Matrix MeasureTheory Complex
open scoped Classical Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
open GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] [IsUltrametricDist K] {m : ℕ}

theorem core (μ : Measure K) (Q c : ℝ) (hQ : 1 < Q) (hc : c ≠ 0)
    (hlin : ∀ g : GL (Fin (m + 1)) K, (muM μ (m + 1) (m + 1)).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal (‖g.val.det‖⁻¹ ^ (m + 1)) • muM μ (m + 1) (m + 1))
    (R : ℕ → Finset (GL (Fin (m + 1)) K))
    (hR1 : ∀ j (x : GL (Fin (m + 1)) K), IsIntegralLastRowNear c (of.symm x.val) → ‖x.val.det‖ = (Q ^ j)⁻¹ → ∃! x₀, x₀ ∈ R j ∧ of.symm (x₀⁻¹ * x).val ∈ (LastRowLevelSet c : Set (Mx (m + 1) K)))
    (hR2 : ∀ j, ∀ x₀ ∈ R j, IsIntegralLastRowNear c (of.symm x₀.val) ∧ ‖x₀.val.det‖ = (Q ^ j)⁻¹)
    (hdet : ∀ t : K, t ≠ 0 → ‖t‖ ≤ 1 → ∃ j : ℕ, ‖t‖ = (Q ^ j)⁻¹)
    (f : GL (Fin (m + 1)) K → ℂ) (hfK : ∀ x κ : GL (Fin (m + 1)) K, of.symm κ.val ∈ (LastRowLevelSet c : Set (Mx (m + 1) K)) → f (x * κ) = f x) (e : ℂ)
    (hint : Integrable (fun x : Mx (m + 1) K => ex0 f x * (if IsIntegralLastRowNear c x then 1 else 0) * cexp (e * Real.log ‖(of x).det‖)) (muM μ (m + 1) (m + 1))) :
    HasSum (fun j => ∑ x₀ ∈ R j, (((Q ^ j)⁻¹ ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet c) : ℝ) : ℂ) * (f x₀ * cexp (e * Real.log (Q ^ j)⁻¹)))
      (∫ x : Mx (m + 1) K, ex0 f x * (if IsIntegralLastRowNear c x then 1 else 0) * cexp (e * Real.log ‖(of x).det‖) ∂muM μ (m + 1) (m + 1)) := by
  have hinj : ∀ j j' : ℕ, (Q ^ j)⁻¹ = (Q ^ j')⁻¹ → j = j' := fun j j' h => pow_right_injective₀ (by linarith) hQ.ne' (inv_injective h)
  refine sum_sig R (fun j x₀ => (((Q ^ j)⁻¹ ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet c) : ℝ) : ℂ) * (f x₀ * cexp (e * Real.log (Q ^ j)⁻¹))) _ ?_
  refine int_pieces (muM μ (m + 1) (m + 1)) _ hint (fun i : (Σ j : ℕ, {x // x ∈ R j}) => AA c i.2.1) (fun i => measurableSet_AA hc _) ?_
    (fun i => f i.2.1 * cexp (e * Real.log (Q ^ i.1)⁻¹)) (fun i => (Q ^ i.1)⁻¹ ^ (m + 1) * (muM μ (m + 1) (m + 1)).real (LastRowLevelSet c)) ?_ ?_ ?_
  · rintro ⟨j, x₀, h₀⟩ ⟨j', x₁, h₁⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    obtain ⟨κ, hκ, e1⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx
    obtain ⟨κ', hκ', e2⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx'
    have e3 : x₀ * κ = x₁ * κ' := Units.ext (e1.symm.trans e2)
    have d1 := norm_det_mul_of_mem_lastRowLevelSet (x₀ := x₀) hκ
    have d2 := norm_det_mul_of_mem_lastRowLevelSet (x₀ := x₁) hκ'
    rw [(hR2 j x₀ h₀).2] at d1
    rw [(hR2 j' x₁ h₁).2, ← e3, d1] at d2
    obtain rfl := hinj _ _ d2
    have hP : IsIntegralLastRowNear c (of.symm (x₀ * κ).val) := PO_matrix_mul (hR2 j x₀ h₀).1 hκ.1
    obtain ⟨y, -, hy⟩ := hR1 j (x₀ * κ) hP d1
    have a1 := hy x₀ ⟨h₀, by rw [inv_mul_cancel_left]; exact hκ⟩
    have a2 := hy x₁ ⟨h₁, by rw [e3, inv_mul_cancel_left]; exact hκ'⟩
    obtain rfl : x₀ = x₁ := a1.trans a2.symm
    rfl
  · rintro ⟨j, x₀, h₀⟩
    change (muM μ (m + 1) (m + 1)).real (AA c x₀) = _
    rw [measureReal_AA_eq_norm_det_pow_mul μ hc x₀ (hlin _), (hR2 j x₀ h₀).2]
  · rintro ⟨j, x₀, h₀⟩ x hx
    obtain ⟨κ, hκ, e1⟩ := exists_lastRowLevelSet_factor_of_mem_coset hx
    have hP : IsIntegralLastRowNear c x := by
      have : IsIntegralLastRowNear c (of.symm (x₀ * κ).val) := PO_matrix_mul (hR2 j x₀ h₀).1 hκ.1
      rw [← e1] at this; exact this
    change ex0 f x * (if IsIntegralLastRowNear c x then 1 else 0) * cexp (e * Real.log ‖(of x).det‖) = f x₀ * cexp (e * Real.log (Q ^ j)⁻¹)
    rw [extendByZero_apply_val f e1, hfK _ _ hκ, if_pos hP, e1, norm_det_mul_of_mem_lastRowLevelSet hκ, (hR2 j x₀ h₀).2, mul_one]
  · intro x hx
    by_contra hF
    apply hx
    have h1 : ex0 f x ≠ 0 := fun h => hF (by rw [h]; simp)
    have h2 : IsIntegralLastRowNear c x := by
      by_contra h; exact hF (by rw [if_neg h]; simp)
    have hu : IsUnit (of x) := by
      by_contra h; exact h1 (by unfold ex0; rw [dif_neg h])
    have hy : hu.unit.val = of x := IsUnit.unit_spec hu
    have hd : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    obtain ⟨j, hj⟩ := hdet _ hd (norm_det_le _ h2.1)
    obtain ⟨x₀, ⟨h₀, hk⟩, -⟩ := hR1 j hu.unit (by rw [hy]; exact h2) (by rw [hy]; exact hj)
    refine Set.mem_iUnion.2 ⟨⟨j, x₀, h₀⟩, ?_⟩
    change of.symm (x₀⁻¹.val * of x) ∈ LastRowLevelSet c
    rw [← hy, ← Units.val_mul]; exact hk

end GeneralLinearForms.Proofs₂.LocalEigenvectorZetaIntegral
