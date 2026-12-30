import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulResolutionInvariants
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.RadicalAnnihilation
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosQ ArtinAllFieldsLemmas.CoefficientFunctionModel ArtinAllFieldsLemmas.KoszulResolutionInvariants
open AutomorphicCohomology.PolynomialFormStatements (PolynomialForms dP)

set_option backward.isDefEq.respectTransparency false in
theorem ArtinAllFieldsProofs.P3_11.cutNCohKosL_holds : ArtinAllFieldsProofs.P3_11.CutNCohKosL := by
  unfold ArtinAllFieldsProofs.P3_11.CutNCohKosL
  intro hK hPD hI hR
  unfold ArtinAllFieldsProofs.P3_11.NCohKos
  intro T Q M 𝒬 ℳ κ δ _ _ _ _ _ _ _ _ _ _ ι ι' π σ p K W ad u U W' a a' i hA hW' ha
  classical
  let v : Q → κ → ℝ := fun g => if h : g * (σ (π g))⁻¹ ∈ π.ker then u ⟨_, h⟩ else 0
  have hv : AutomorphicCohomology.PolynomialFormStatements.Split π σ u v := fun g => by
    have h : g * (σ (π g))⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hA.sec, mul_inv_cancel]
    exact ⟨⟨_, h⟩, rfl, by simp only [v, dif_pos h]⟩
  choose ρ hρ using AutomorphicCohomology.PolynomialFormEquivariance.polMul_holds Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v hA hv
  obtain ⟨-, hcomm⟩ := hK Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' hA hW'
  obtain ⟨ε, d, -, hd, hinj0, eq_zero_of_refineMap_eq_zero_of_cocycle, hex⟩ :=
    hPD T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' v a a' ρ hA hW' ha hv hρ
  obtain ⟨θ, c, hc, hinj, himg, heq, hθd⟩ :=
    hI T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U W' v a a' ρ hA hW' ha hv hρ
  have hvan : AutomorphicCohomology.LatticeVanishingStatements.KernelCohomologyVanishing := AutomorphicCohomology.NormalSubgroupVanishing.nVan_of AutomorphicCohomology.OrbitShapiroLemma.orbSh_holds (AutomorphicCohomology.LatticePolynomialVanishing.latPol_of
    (AutomorphicCohomology.LatticeTranslationAcyclicity.zPol_of AutomorphicCohomology.PolynomialTranslationRep.zRep_holds (AutomorphicCohomology.LatticeRankInductionStep.zStep_of AutomorphicCohomology.CyclicShiftSurjective.zCyc_holds) AutomorphicCohomology.PolynomialTranslationRep.zLast_holds
      AutomorphicCohomology.PolynomialTranslationRep.latticeVariableRenaming_holds) AutomorphicCohomology.LatticeIsomorphism.latIso_holds)
  let R : ℕ → Rep T Q := fun j => AutomorphicCohomology.coefficientModule a (ρ j) ι
  obtain ⟨ψ, hs, hk, hψ⟩ := hR T Q π.ker (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W) ι) R ε d hinj0 eq_zero_of_refineMap_eq_zero_of_cocycle hex
    (fun j b x => hvan T Q M 𝒬 ℳ κ δ ι ι' π σ p K W ad u U v W' a a' hA hv hW' ha j (ρ j) (hρ j) b x) i
  let θ' : ∀ j, ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) →ₗ[T] (R j).V := θ
  have hdθ : ∀ j (G : ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ)),
      (d j).l (θ' j G) = algebraMap ℂ T c • θ' (j + 1) (mapL (a := a') (koszulDifferentialMatrix U).mulVecLin G) := by
    intro j G
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    refine (hd j _ g).trans ((hθd j G (mapL (a := a') (koszulDifferentialMatrix U).mulVecLin G) (fun x => rfl) g).trans ?_)
    exact (alg_smul_val a c
      (show ArithmeticGroupCohomology.Fn a (PolynomialForms κ δ (j + 1)) from θ (j + 1) (mapL (a := a') (koszulDifferentialMatrix U).mulVecLin G)) g).symm
  obtain ⟨φ, hφs, hφk, hφw⟩ := core a' U π.ker R d θ' c hc hinj himg hdθ i ψ hs hk
  refine ⟨φ, hφs, hφk, fun q F hF => ?_⟩
  have hF' : ∀ x, Deg i ((show ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) from
      (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ (π q) F).val x) ∧ (koszulDifferentialMatrix U).mulVec ((show ArithmeticGroupCohomology.Fn a' (Finset κ × δ → ℂ) from
      (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W') ι').ρ (π q) F).val x) = 0 := by
    intro x
    show Deg i ((W' (π q)).mulVec (F.val _)) ∧ (koszulDifferentialMatrix U).mulVec ((W' (π q)).mulVec (F.val _)) = 0
    refine ⟨?_, ?_⟩
    · rw [hW' (π q)]; exact ArtinAllFieldsLemmas.RadicalAnnihilation₂.deg_act _ _ i _ (hF _).1
    · rw [Matrix.mulVec_mulVec, ← hcomm (π q), ← Matrix.mulVec_mulVec, (hF _).2, Matrix.mulVec_zero]
  obtain ⟨w, hw, hwψ⟩ := hφw F hF
  obtain ⟨w', hw1, hwψ'⟩ := hφw _ hF'
  refine hwψ'.trans ((hψ q w w' ?_).trans ?_)
  · exact hw1.trans ((heq i q F).trans (congrArg ((R i).ρ q) hw.symm))
  · exact congrArg _ hwψ.symm
