import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Sesquilinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaLinearCombination
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_mapDomain_eq_linearCombination {H H' : Type} [Group H] [Group H'] (j : H →* H') (ν : H →₀ ℂ) (F : H' → ℂ) (g : H') : WhittakerRays.act (ν.mapDomain j) F g = Finsupp.linearCombination ℂ (fun y => F (g * j y)) ν := by
  unfold WhittakerRays.act
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro y a b; ring), Finsupp.linearCombination_apply]
  rfl

theorem main : AdelicAnalysis.St_bas → WhittakerRays.LevelAnnihilatorDependsOnClass → St_o2E → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → St_bit → St_o2s := by
  intro _ hadm2 ho2E hfsum hiolev hlevj hcmp _ _ _ _ _ hmod hmodv hbit k _ _ _ _ v μ _ f o A hg hA φ hCl Ψ hΨ
  obtain ⟨hcf, hsame, M₁, -, hLev₁⟩ := id hCl
  have hf : Eigen f := hsame.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨tΨ, htΨ0, htΨ1, hBi⟩ := hbit k v f.n Ψ hΨ
  obtain ⟨Ma, -, hMa⟩ := hmodv k v tΨ htΨ0 htΨ1.le
  obtain ⟨-, M₀, -, -, hM₀, -⟩ := hmod k {v} M₁ Ma
  obtain ⟨M, φ₀, hle, hlt, ht0, hCl₀, h⟩ := ho2E k v μ f o A M₀ hf hg hA
  have hΨB : IsCongruenceBiInvariant v (pv v M.val) Ψ := hBi _ (((hle v).trans (hM₀ v).2).trans (by rw [hMa]))
  obtain ⟨e₁, he₁⟩ := h Ψ hΨ hΨB
  refine ⟨e₁, fun e he => ?_⟩
  have hLvφ : Lev {v} M φ := by
    intro y g hy
    refine hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun u => ⟨(hy.2.2 u).1, fun a b => ?_⟩⟩
    by_cases hu : u = v
    · subst hu; exact ((hy.2.2 u).2 a b).trans ((hle u).trans (hM₀ u).1)
    · rw [hy.2.1 u (by simpa using hu)]; simp
  choose m _ hm using fun e' : ℤ => hfsum k v f.n μ (pv v M.val) e' ht0 Ψ hΨ
  set ν : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ := ∑ i ∈ Finset.range (A.card + 1), ((eulerPolynomial₃ A).coeff i * qe v f.n 0 (-(i : ℤ))) • m (e - i) with hν
  have hact : ∀ F : G k f.n → ℂ, Lev {v} M F → WhittakerRays.act (ν.mapDomain (finitePlaceEmbedding v)) F = TA v μ A Ψ e F := by
    intro F hF
    have hLj := (hlevj k v f.n M F).1 hF
    funext g
    rw [act_mapDomain_eq_linearCombination, hν, map_sum]
    unfold TA
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.linearCombination_apply, Pi.smul_apply, hm (e - i) (G k f.n) (finitePlaceEmbedding v) F hLj g]
    rfl
  have hlevT : ∀ F : G k f.n → ℂ, Lev {v} M (TA v μ A Ψ e F) := by
    intro F
    have h1 : ∀ e' : ℤ, Lev {v} M (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' Ψ) F) := by
      intro e'
      refine (hlevj k v f.n M _).2 (hiolev k v f.n μ (pv v M.val) (G k f.n) (finitePlaceEmbedding v) F (restrictToDetValuation e' Ψ) hlt.le ?_)
      intro κ hκ z
      unfold restrictToDetValuation
      have hd : Valued.v (of (of.symm (κ.val * of z))).det = Valued.v (of z).det := by
        rw [Equiv.apply_symm_apply, Matrix.det_mul, map_mul, valued_det_of_mem_maximalCompact hκ.1, one_mul]
      rw [hd, (hΨB κ hκ z).1]
    intro y g hy
    unfold TA
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, h1 _ y g hy]
  have := hadm2 k v f φ₀ φ M (ν.mapDomain (finitePlaceEmbedding v)) hCl₀ hCl (by
      intro y hy
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y'
      exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩)
    (fun F hF => by rw [hact F hF]; exact hlevT F) (fun φ' hφ' hL' => by rw [hact φ' hL']; exact he₁ e he φ' ⟨hφ', hL'⟩) hLvφ
  rw [← hact φ hLvφ]; exact this

end GeneralLinearForms.Proofs₂.LocalZetaLinearCombination
