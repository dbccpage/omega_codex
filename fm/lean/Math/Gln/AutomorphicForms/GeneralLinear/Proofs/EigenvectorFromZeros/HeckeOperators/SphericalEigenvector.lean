import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.EigenvectorSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem main : AdelicBasicFactsHold → WhittakerRays.LevelVectorsFiniteDimensional → WhittakerRays.LevelAnnihilatorDependsOnClass → SymmetricFunctions.St_cos → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.CommutingJointEigenvector → LocalZetaFunction.LevelIffLocalLevel → DoubleCosetFiniteUnion → HeckeGeneratorCommutesWithAll → FixedVectorInSphericalHeckeSpan → SphericalFormNonzeroSatake := by
  intro K adm1 adm2 _ hcm clsp jev levj H hcmG avK k _ _ _ _ u f φ hCl hFx
  obtain ⟨hc, -, -⟩ := id hCl
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.unif_ex u
  have hV : spn {u} φ ⊓ FxS u ≤ Submodule.span ℂ {ψ | ψ ∈ spn {u} φ ∧ Lev (({u} : Finset (Pl k)) : Set (Pl k)) 1 ψ} := fun ψ h =>
    Submodule.subset_span ⟨h.1, by rw [Finset.coe_singleton]; exact (lev_iff K levj u ψ).2 h.2⟩
  have := adm1 k f φ {u} 1 hCl
  have : FiniteDimensional ℂ (spn {u} φ ⊓ FxS u : Submodule ℂ (G k f.n → ℂ)) := Submodule.finiteDimensional_of_le hV
  have : Nontrivial (spn {u} φ ⊓ FxS u : Submodule ℂ (G k f.n → ℂ)) :=
    ⟨⟨⟨φ, self_mem _ _, hFx⟩, 0, fun e => hc.ne (congrArg Subtype.val e)⟩⟩
  have st : ∀ i : ℕ, ∀ ψ ∈ spn {u} φ ⊓ FxS u, hk H u (blockScalarDiagonal (min i f.n) ϖ) ψ ∈ spn {u} φ ⊓ FxS u := fun i ψ h =>
    ⟨hk_mem K.cmp H u _ h.1, by rw [hk_eq]; exact (hcm k f.n u ϖ _ ψ hϖ (min_le_right _ _) h.2).1⟩
  obtain ⟨x, hx, c, hxc⟩ := jev (spn {u} φ ⊓ FxS u : Submodule ℂ (G k f.n → ℂ)) ℕ (fun i => (hk H u (blockScalarDiagonal (min i f.n) ϖ)).restrict (st i)) (fun a b => by
    refine LinearMap.ext fun y => Subtype.ext ?_
    show hk H u _ (hk H u _ y.1) = hk H u _ (hk H u _ y.1)
    simp only [hk_eq]
    exact (hcm k f.n u ϖ _ y.1 hϖ (min_le_right _ _) y.2.2).2.2 _ (min_le_right _ _))
  have hψ0 : x.1 ≠ 0 := fun e => hx (Subtype.ext e)
  have hClψ := clsp k f φ x.1 {u} hCl x.2.1 hψ0
  have eig : ∀ i ≤ f.n, hecke u (blockScalarDiagonal i ϖ) φ = c i • φ := fun i hi => by
    have he : hk H u (blockScalarDiagonal i ϖ) x.1 = c i • x.1 := by
      have : hk H u (blockScalarDiagonal (min i f.n) ϖ) x.1 = c i • x.1 := congrArg Subtype.val (hxc i)
      rw [min_eq_left hi] at this
      exact this
    have := adm2 k u f x.1 φ 1 (mu H u (blockScalarDiagonal i ϖ) (c i)) hClψ hCl (mu_on K.cmp H u _ _)
      (fun F hF => by
        rw [lev_iff K levj] at hF ⊢
        rw [act_mu, hk_eq]
        exact (FxS u).sub_mem (hcm k f.n u ϖ i F hϖ hi hF).1 ((FxS u).smul_mem _ hF))
      (fun φ' h h' => by
        rw [act_mu]
        exact kill H hcmG avK u hϖ hi x.2.2 he h ((lev_iff K levj u φ').1 h'))
      ((lev_iff K levj u φ).2 hFx)
    rw [act_mu, hk_eq] at this
    exact sub_eq_zero.1 this
  have hq : (√(q u) : ℂ) ≠ 0 := by
    have := (K.q1 k).1 u
    exact_mod_cast (Real.sqrt_pos.2 (by linarith)).ne'
  have c0 : c 0 = 1 := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hc.ne
    have := congrFun (eig 0 (Nat.zero_le _)) g
    rw [hecke_zero u ϖ φ hFx g, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hg (by rw [one_mul]; exact this)).symm
  obtain ⟨β, hcard, hβ⟩ := GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.ex_esymm f.n (fun i => c i / (√(q u) : ℂ) ^ (i * (f.n - i))) (by simp [c0])
  have hS : Sat u φ β := ⟨hcard, hFx, fun ϖ' hϖ' i hi g => by
    rw [(hcm k f.n u ϖ i φ hϖ hi hFx).2.1 ϖ' hϖ', eig i hi, hβ i hi, Pi.smul_apply, smul_eq_mul]
    field_simp⟩
  exact ⟨β, hS, GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hc.ne hS⟩

end GeneralLinearForms.Proofs₂.SphericalHeckeEigenvector
