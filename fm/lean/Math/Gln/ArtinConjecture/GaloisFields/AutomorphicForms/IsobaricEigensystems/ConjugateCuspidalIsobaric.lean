import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.ConjugateClassIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SphericalAction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c
open ArtinGalois.RCt
open AutomorphicCohomology (cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology coefficientModule TS principalLevel₂ heckeEigensystemOfHom IsSph)

theorem exists_weight_of_antitone₂ (F₀ : CharactersWithLocalConditions.Fld) [NumberField F₀] [IsCMField F₀] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
    (hN : 0 < N) (a : (E →+* ℂ) → Fin N → ℤ) (ha : ∀ σ, Antitone (a σ)) : ∃ l : WeightWithModels E N, l.a = a := by
  choose d ξ hξ using fun σ => AutomorphicCohomology.HighestWeightExistenceProof.highestWeightExistence_holds F₀ N (a σ) hN (ha σ)
  exact ⟨⟨a, ha, fun i => d (AutomorphicRepresentationsGL.coE i), fun i => d (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)), fun i => ξ _, fun i => ξ _,
    fun i => hξ _, fun i => hξ _⟩, rfl⟩

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}

theorem cusp_conj (F₀ : CharactersWithLocalConditions.Fld) [NumberField F₀] [IsCMField F₀] (hA : A2i) (hP : ParDAll) (hN : 0 < N)
    (P : Cusp E (Fin N)) (hR : P.IsRegularAlgebraic) (τ : ℂ ≃+* ℂ) (S : Finset (Pl E)) (hS : ∀ w ∉ S, (P.loc w).Sph) :
    IsIsobaricSystem N 1 S (fun v j => τ (if v ∉ S ∧ 1 ≤ j ∧ j ≤ N then UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v)) else 0)) := by
  obtain ⟨wt, hwt⟩ := hR
  obtain ⟨l, hl⟩ := exists_weight_of_antitone₂ F₀ hN wt fun σ => (hwt σ).1
  obtain ⟨W, hW, hWl⟩ := (hWD_holds E N).2 l |>.1
  have hIs : IsWt wt (matRep W) := hl ▸ ArtinGaloisProofs.ParameterInduction.isWt_of l W hWl
  have vec : ∀ w, ∃ k : ℕ, (w ∉ S → k = 0) ∧ ∃ y : (P.loc w).Y, y ≠ 0 ∧ ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N k, (P.loc w).π g y = y := by
    intro w
    by_cases hw : w ∈ S
    · obtain ⟨k, h, -⟩ := NormFunctor.SphericalLevelExistence.ex_k P 2 Nat.prime_two w
      exact ⟨k, fun h' => absurd hw h', h⟩
    · exact ⟨0, fun _ => rfl, by rw [NormFunctor.SphericalLevelExistence.Km_zero_eq_integralGL]; exact hS w hw⟩
  choose m hm y hy0 hyK using vec
  have hLev := ArtinGaloisProofs.ParameterInduction.principalLevel_isLevel (N := N) UnitaryTraceFormula.os0 hm
  obtain ⟨a, ha⟩ : ∃ a : (principalLevel₂ N m).Act (TS S N), IsSph a := sph_act (principalLevel₂ N m) S hLev
  have hy : ∀ w, y w ≠ 0 ∧ ∀ z (h : localToAdelicGL w z ∈ (principalLevel₂ N m).K),
      (P.loc w).π z (y w) = ((principalLevel₂ N m).χ ⟨localToAdelicGL w z, h⟩ : ℂ) • y w := fun w => ⟨hy0 w, fun z h => by
    rw [show ((principalLevel₂ N m).χ ⟨localToAdelicGL w z, h⟩ : ℂ) = 1 from rfl, one_smul]
    refine hyK w z ?_
    have := mem_prod.1 h w
    rwa [cmp_loc] at this⟩
  obtain ⟨k, x, -, -, hx, hxe⟩ := hA E N wt _ (matRep W) (principalLevel₂ N m) S (TS S N) a hN hIs hLev P y hwt hy
  let θ : TS S N →ₐ[ℂ] ℂ := MvPolynomial.aeval fun p => UnitaryTraceFormula.ev p.1.1 N (p.2.val + 1) (AutomorphicTensorProduct.sat (P.loc p.1.1))
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 E N P w).1.1
  have hX : ∀ p : {v : Pl E // v ∉ S} × Fin N, (MvPolynomial.X p : TS S N) • x =
      algebraMap ℂ (TS S N) (θ (MvPolynomial.X p)) • x := by
    intro p
    have e : θ (MvPolynomial.X p) = UnitaryTraceFormula.ev p.1.1 N (p.2.val + 1) (AutomorphicTensorProduct.sat (P.loc p.1.1)) := MvPolynomial.aeval_X _ p
    rw [e]
    refine hxe _ p.1.1 (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1))) _ ?_ ?_
    · have : a.op (MvPolynomial.X p) - dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1)) ∈ (principalLevel₂ N m).ideal := ha p
      rwa [dbl_map (localToAdelicGL p.1.1) _ _ (orb_fin p.1.1 _ (heckeElement_apply_ne_eq_zero p.1.1 _))] at this
    · rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
      exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (good _) (hS _ p.1.2) (by omega) fun u hu => hyK _ u (by rw [hm _ p.1.2, NormFunctor.SphericalLevelExistence.Km_zero_eq_integralGL]; exact hu)
  have he : ∀ t : TS S N, t • x = algebraMap ℂ (TS S N) (θ t) • x := by
    intro t
    induction t using MvPolynomial.induction_on with
    | C c =>
      have : θ (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
      rw [this]; rfl
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add, add_smul]
    | mul_X p i hp => rw [mul_smul, hX, smul_comm, hp, map_mul, map_mul, mul_comm, mul_smul]
  obtain ⟨B, hB⟩ := iso_conj ((hP E N hN).1 ∅) τ hm a ha W hW hx θ he
  refine ⟨B, hB.1, hB.2.1, hB.2.2.1, fun v hv => ⟨(hB.2.2.2 v hv).1, fun j hj => ?_⟩⟩
  rw [← (hB.2.2.2 v hv).2 j hj]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  unfold heckeEigensystemOfHom
  beta_reduce
  rw [if_pos ⟨hv, h1, h2⟩, dif_pos ⟨hv, h1, h2⟩]
  simp only [θ, MvPolynomial.aeval_X]
  rw [Nat.sub_add_cancel h1]

end ArtinGaloisProofs.l1c
