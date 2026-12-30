import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.InnerProductFunctional

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → St_keyS → ExistsLeftInvariantLocalFunction := by
  intro hq _ _ hbas hcmp _ _ _ hmat _ _ _ _ _ _ _ _ _ hclsp _ _ hipT hkey k _ _ _ _ v ϖ f ψ₀ ξ c hϖ h0 hξV hξ hiw hc hadj
  have Bs := hbas k
  have C := hcmp k f.n
  have hm := hmat (v.adicCompletion k) f.n
  have q2 := (hq k).1 v
  have nϖ : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((Bs.nrm v ϖ.val).2.1 1).1 hϖ
    rwa [_root_.zpow_neg, zpow_one] at this
  have n1 : ‖ϖ.val‖ < 1 := by rw [nϖ]; exact inv_lt_one_of_one_lt₀ (by linarith)
  set ρ := rho (v := v) C ψ₀ with hρ
  set L := lam (v := v) hclsp hipT h0 hξ with hL
  let N : ℕ → ℂ := fun i => (q v : ℂ) ^ (i * (f.n - i))
  have N0 : ∀ i, N i ≠ 0 := fun i => pow_ne_zero _ (by exact_mod_cast (by linarith : q v ≠ 0))
  have key : ∀ i, 0 < i → i ≤ f.n → ∀ x, Good x → N i * L (ρ (dgH (ta ϖ i)) x) = c i * L x := by
    intro i i0 i1 x hx
    obtain ⟨t0, t1, t2⟩ := lev_ex hclsp h0 C x
    have := hkey k v ϖ f ψ₀ ξ x.1 i (c i) t0 hϖ i1 h0 hξ hiw (hadj i i0 i1) x.2 t1 t2 hx
    rw [partialScalar_eq_diagonal₂] at this
    exact this
  have P : ∀ s : Finset ℕ, s ⊆ Finset.Ioo 0 f.n → ∀ x, Good x → Good (ρ (dgH (∏ i ∈ s, ta ϖ i)) x) ∧ L (ρ (dgH (∏ i ∈ s, ta ϖ i)) x) = (∏ i ∈ s, c i / N i) * L x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ x hx; simpa using hx
    | insert i s hi ih =>
      intro hs x hx
      obtain ⟨g1, g2⟩ := ih (fun j hj => hs (Finset.mem_insert_of_mem hj)) x hx
      have hi' := Finset.mem_Ioo.1 (hs (Finset.mem_insert_self i s))
      rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, map_mul, Module.End.mul_apply]
      refine ⟨lowerInvariant_dominant_diagonal C hm _ (fun a b hab => (rtH_ta_le_one_and_eq_norm n1.le i hab).1) g1, ?_⟩
      have := key i hi'.1 hi'.2.le _ g1
      rw [g2] at this
      rw [mul_assoc, div_mul_eq_mul_div, ← this, mul_div_cancel_left₀ _ (N0 i)]
  have hb : (∏ i ∈ Finset.Ioo 0 f.n, c i / N i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi =>
    div_ne_zero (hc i (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2.le) (N0 i)
  obtain ⟨Φ, Φ1, Φ2, Φ3⟩ := pure ρ dgH L Good (IwahoriSet₃ v f.n) (be f.n ϖ) _ hb (innerFunctional_iwahoriSet_invariant hclsp hipT h0 hξ hiw C) (P _ subset_rfl)
    (fun x => by
      obtain ⟨t0, t1, t2⟩ := lev_ex hclsp h0 C x
      exact good_ex C hm _ (norm_nonneg _) n1 (fun a b hab => rootNormHom_dominant_le_norm n1.le hab) x t1 t2)
  have sm : ∀ m : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ, m.sum (fun x a => a * Φ (ρ x ⟨ξ, hξV⟩)) = Φ (m.sum fun x a => a • ρ x ⟨ξ, hξV⟩) := by
    intro m
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
  refine ⟨fun h => Φ (ρ h ⟨ξ, hξV⟩), fun y g hy => ?_, fun d g hd => ?_, fun i i0 i1 g => ?_, fun m hm0 => ?_, fun m hmI => ?_⟩
  · show Φ (ρ (y * g) _) = _
    rw [map_mul, Module.End.mul_apply]
    exact Φ2 y (up_ev C hm _ (norm_nonneg _) n1 (fun a b hab => rootNormHom_dominant_le_norm n1.le hab) hy) _
  · show Φ (ρ (dg d * g) _) = _
    rw [map_mul, Module.End.mul_apply]
    refine Φ2 _ (Eventually.of_forall fun j => ?_) _
    rw [← diagonalHom_apply₂, ← map_pow, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
    exact diagonal_mem_iwahoriSet_of_norm_eq_one C d hd
  · show N i * Φ (ρ (blockScalarDiagonal i ϖ * g) _) = _
    rw [map_mul, Module.End.mul_apply, partialScalar_eq_diagonal₂]
    exact Φ3 _ _ _ (key i i0 i1) _
  · rw [sm m]
    have : (m.sum fun x a => a • ρ x ⟨ξ, hξV⟩) = 0 := Subtype.ext (by rw [sum_coe]; funext g; exact hm0 g)
    rw [this, map_zero]
  · rw [sm m, Φ1 _ (lowerInvariant_of_iwahoriFixed Bs (by rw [sum_coe]; exact hmI))]
    show ip (m.sum fun x a => a • ρ x ⟨ξ, hξV⟩).1 ξ = _
    rw [sum_coe]

end GeneralLinearForms.Proofs₂.EigenfunctionalExtension
