import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.HeckeOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms

theorem core (hbas : AdelicAnalysis.St_bas) (hcmp : AdelicAnalysis.St_cmp) (hadm1 : WhittakerRays.LevelVectorsFiniteDimensional) (hadm2 : WhittakerRays.LevelAnnihilatorDependsOnClass) (hclneS : ClassNonemptyWithParameters) (hclsp : ClassClosedUnderSpan) (hemk : LevelSatakePreservedOffSet) (hlevj : LevelIffLocalLevel) (hjev : CommutingJointEigenvector)
    (heM : ClassAdmissibility.St_eM) (huI1 : IwahoriForms.IwahoriOperatorPreservesFixed) (huI2 : IwahoriForms.IwahoriOperatorsCommute₂)
    (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (S : Finset (Pl k)) (d : Form k) (a : Sys k) (hv : v ∈ S) (hPar : Par d S a)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (c : ℕ → ℂ) (ψ' : G k d.n → ℂ) (hCl : InCuspidalClass d ψ') (hI : IsIwahoriFixed v ψ') (hU : ∀ i, 0 < i → i ≤ d.n → IwahoriHeckeOperator₆ v ϖ i ψ' = c i • ψ') :
    ∃ ψ₀ M, InCuspidalClass d ψ₀ ∧ IsModulus₂ S M ∧ Lev Set.univ M ψ₀ ∧ (∀ u ∉ S, Sat u ψ₀ (a u)) ∧ IsIwahoriFixed v ψ₀ ∧ ∀ i, 0 < i → i ≤ d.n → IwahoriHeckeOperator₆ v ϖ i ψ₀ = c i • ψ₀ := by
  have Bs := hbas k
  have C := hcmp k d.n
  obtain ⟨φ₁, M, hCl1, hMd, hMS, hLev, hSat⟩ := hclneS k d S a hPar
  have hM := hMS v hv
  let V : Submodule ℂ (G k d.n → ℂ) := spn {v} φ₁ ⊓ IwahoriFixedSubspace v d.n
  have hfd : FiniteDimensional ℂ V := by
    have h1 := hadm1 k d φ₁ {v} M hCl1
    rw [Finset.coe_singleton] at h1
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {ψ | ψ ∈ spn {v} φ₁ ∧ Lev {v} M ψ}) fun x hx => ?_
    exact Submodule.subset_span ⟨hx.1, level_of_iwahori_fixed hlevj Bs hM hx.2⟩
  let T : Fin d.n → Module.End ℂ (G k d.n → ℂ) := fun i => UoL v d.n ϖ (i.val + 1)
  have hiI : ∀ i, ∀ x ∈ IwahoriFixedSubspace v d.n, T i x ∈ IwahoriFixedSubspace v d.n := fun i x hx => by
    show IsIwahoriFixed v (UoL v d.n ϖ (i.val + 1) x)
    rw [iwahoriHeckeLinear_apply]; exact (huI1 k v d.n ϖ (i.val + 1) x hϖ i.2 hx).1
  have hi : ∀ i, ∀ x ∈ V, T i x ∈ V := fun i x hx => ⟨apply_mem_spn_of_Rp v φ₁ (isRightTranslateSum_iwahoriHeckeLinear C v ϖ _) hx.1, hiI i x hx.2⟩
  have hc : ∀ i j, ∀ x ∈ V, T i (T j x) = T j (T i x) := fun i j x hx => by
    show UoL v d.n ϖ _ (UoL v d.n ϖ _ x) = UoL v d.n ϖ _ (UoL v d.n ϖ _ x)
    simp only [iwahoriHeckeLinear_apply]
    exact huI2 k v d.n ϖ _ _ x hϖ i.2 j.2 hx.2
  rcases pure hjev T V hi hc (fun i => c (i.val + 1)) with ⟨x, hx, hx0, hTx⟩ | ⟨r, hev, hkill⟩
  · obtain ⟨h1, h2⟩ := hemk k v d.n S M a φ₁ x hv hLev hSat ⟨hx.1, level_of_iwahori_fixed hlevj Bs hM hx.2⟩
    refine ⟨x, M, hclsp k d φ₁ x {v} hCl1 hx.1 hx0, hMd, h1, h2, hx.2, fun i hi0 hin => ?_⟩
    have := hTx ⟨i - 1, by omega⟩
    have e : i - 1 + 1 = i := by omega
    simp only [T, e, iwahoriHeckeLinear_apply] at this
    exact this
  · exfalso
    obtain ⟨ε, a', ha', hεJ, hεI, hεs⟩ := eI hlevj heM Bs C v M hM
    obtain ⟨E, hE, hEa⟩ := exists_isRightTranslateSum_eq_act (Q := (OnG v d.n).toSubmonoid) ε fun y hy => J_le C v (hεJ y hy)
    let P : Module.End ℂ (G k d.n → ℂ) := ((List.finRange d.n).map fun i => aeval (T i) (r i)).prod
    have hP : IsRightTranslateSum (OnG v d.n).toSubmonoid P := isRightTranslateSum_list_prod _ fun A hA => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
      exact Rp_aeval_of_Rp (isRightTranslateSum_iwahoriHeckeLinear C v ϖ _) _
    obtain ⟨μ, hμ1, hμ2⟩ := isRightTranslateSum_mul hP hE
    have hμ : ∀ F, act μ F = P (act ε F) := fun F => by rw [← hμ2, Module.End.mul_apply, hEa]
    have h0 := hadm2 k v d φ₁ ψ' M μ hCl1 hCl hμ1
      (fun F hF => by
        rw [hμ]; exact level_of_iwahori_fixed hlevj Bs hM (prod_mem T (IwahoriFixedSubspace v d.n) hiI r _ (hεI F hF)))
      (fun φ' h1 h2 => by
        rw [hμ]; refine hkill _ ⟨?_, hεI φ' h2⟩
        rw [← hEa]; exact apply_mem_spn_of_Rp v φ₁ hE h1)
      (level_of_iwahori_fixed hlevj Bs hM hI)
    obtain ⟨hcf, -⟩ := hCl
    have hne : ψ' ≠ 0 := hcf.ne
    rw [hμ, hεs ψ' hI, map_smul] at h0
    have h3 : P ψ' = ((List.finRange d.n).map fun i => (r i).eval (c (i.val + 1))).prod • ψ' := by
      refine prod_eig (fun i => aeval (T i) (r i)) _ ψ' (fun i => ?_) _
      refine Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
      show UoL v d.n ϖ _ ψ' = _
      rw [iwahoriHeckeLinear_apply]; exact hU _ (Nat.succ_pos _) i.2
    rw [h3, smul_smul] at h0
    refine (smul_eq_zero.1 h0).elim (fun h => ?_) hne
    refine (mul_eq_zero.1 h).elim ha' fun h => ?_
    obtain ⟨i, -, hi'⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
    exact hev i hi'

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
