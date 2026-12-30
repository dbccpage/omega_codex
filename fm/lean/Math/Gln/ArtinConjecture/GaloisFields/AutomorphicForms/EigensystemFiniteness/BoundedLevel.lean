import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FiniteDimensionalModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev localComponentGL)
noncomputable section
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP AutomorphicCohomology.IntegralHermitianFactorization.loCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
attribute [local instance 2000] Subtype.instDecidableEq
namespace ArtinGaloisProofs.B3fin
open AutomorphicCohomology AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.EigensystemOccurrenceProof MvPolynomial
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}

abbrev HeckeOperatorIndex₅ (n : ℕ) (S : Finset (Pl F)) : Type := {w : Pl F // w ∉ S} × Fin (n + 1)

def thS (S : Finset (Pl F)) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (x : HeckeOperatorIndex₅ n S) : ℂ :=
  UnitaryTraceFormula.ev x.1.1 n x.2 (AutomorphicTensorProduct.sat (P.loc x.1.1))

abbrev boundedLevel₂ (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) : Level ℂ (GLa F n) := Level.triv ℂ (prodGL (principalLevelAtPlaces n S m))

theorem res_boundedLevel_of_notMem (S : Finset (Pl F)) (m : Pl F → ℕ) (v : Pl F) (hv : v ∉ S) :
    (boundedLevel₂ n S m).res (localToAdelicGL v) = Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v x ∈ prodGL (principalLevelAtPlaces n S m) ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v
    simpa [cmp_loc, principalLevelAtPlaces, hv] using this
  · intro h
    exact loc_mem (J := principalLevelAtPlaces n S m) (by simpa [principalLevelAtPlaces, hv] using h)

theorem act_ex (S : Finset (Pl F)) (m : Pl F → ℕ) :
    ∃ a : (boundedLevel₂ n S m).Act (MvPolynomial (HeckeOperatorIndex₅ n S) ℂ), ∀ x : HeckeOperatorIndex₅ n S,
      a.op (X x) = dbl ℂ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) (WeightedShifting.PlaceHeckeIdeal.tb x.1.1 n (x.2 : ℕ) true) := by
  let o : HeckeOperatorIndex₅ n S → MonoidAlgebra ℂ (GLa F n) := fun x =>
    dbl ℂ (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) (WeightedShifting.PlaceHeckeIdeal.tb x.1.1 n (x.2 : ℕ) true)
  have pl : ∀ (v : {w : Pl F // w ∉ S}) (δ δ' : GL (Fin n) (Fv F v.1)), (∀ i j, i ≠ j → δ.val i j = 0) →
      (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun v δ δ' hd hd' =>
    WeightedShifting.PlaceHeckeIdeal.place (boundedLevel₂ n S m) v.1 (localToAdelicGL v.1) (fun x hx => fac v.1 x hx) (res_boundedLevel_of_notMem S m v.1 v.2) δ δ' hd hd'
  have mem : ∀ x, o x ∈ (boundedLevel₂ n S m).hecke := fun x =>
    (pl x.1 (WeightedShifting.PlaceHeckeIdeal.tb x.1.1 n (x.2 : ℕ) true) (WeightedShifting.PlaceHeckeIdeal.tb x.1.1 n (x.2 : ℕ) true)
      (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne x.1.1 _ true) (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne x.1.1 _ true)).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ (boundedLevel₂ n S m).ideal := fun x y => by
    obtain ⟨v, i⟩ := x
    obtain ⟨v', i'⟩ := y
    by_cases e : v = v'
    · subst e
      exact (pl v (WeightedShifting.PlaceHeckeIdeal.tb v.1 n (i : ℕ) true) (WeightedShifting.PlaceHeckeIdeal.tb v.1 n (i' : ℕ) true)
        (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne v.1 _ true) (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne v.1 _ true)).2
    · have e' : v.1 ≠ v'.1 := fun h => e (Subtype.ext h)
      show dbl ℂ (localToAdelicGL v.1) _ _ * dbl ℂ (localToAdelicGL v'.1) _ _ -
        dbl ℂ (localToAdelicGL v'.1) _ _ * dbl ℂ (localToAdelicGL v.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin v.1 _ (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne v.1 _ true)),
        dbl_map _ _ _ (orb_fin v'.1 _ (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne v'.1 _ true)),
        WeightedShifting.PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e') a c), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (GLa F n) _ (boundedLevel₂ n S m)).1 o mem comm
  exact ⟨a, ha⟩

theorem exists_weight_of_antitone (wt : (F →+* ℂ) → Fin n → ℤ) (hn : 0 < n) (ha : ∀ τ, Antitone (wt τ)) : ∃ l : GeneralLinearWeight F n, l.a = wt := by
  choose d ξ hξ using fun i : AutomorphicRepresentationsGL.CP F => HighestWeightExistenceProof.highestWeightExistence_holds F n (wt (AutomorphicRepresentationsGL.coE i)) hn (ha _)
  choose d' ξ' hξ' using fun i : AutomorphicRepresentationsGL.CP F =>
    HighestWeightExistenceProof.highestWeightExistence_holds F n (wt (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) hn (ha _)
  exact ⟨⟨wt, ha, d, d', ξ, ξ', hξ, hξ'⟩, rfl⟩

theorem cusp_fin {p : ℕ} (hp : p.Prime) (hn : 0 < n) (S : Finset (Pl F)) (m : Pl F → ℕ) (hov : UnitaryTraceFormula.ovP F p ⊆ S)
    (hm : ∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w) (wt : (F →+* ℂ) → Fin n → ℤ) :
    {θ : HeckeOperatorIndex₅ n S → ℂ | ∃ P : AutomorphicRepresentationsGL.Cusp F (Fin n), P.Wt wt ∧ (∀ w ∉ S, (P.loc w).Sph) ∧
      (∀ w ∈ S, ∃ y, y ≠ 0 ∧ ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w), (P.loc w).π z y = y) ∧ θ = thS S P}.Finite := by
  by_cases hwt : ∀ τ, Antitone (wt τ)
  swap
  · refine Set.finite_empty.subset ?_
    rintro θ ⟨P, hP, -⟩
    exact (hwt fun τ => (hP τ).1).elim
  obtain ⟨l, rfl⟩ := exists_weight_of_antitone wt hn hwt
  obtain ⟨Wl, -, hWl⟩ := TensorEntries.first l
  obtain ⟨a, ha⟩ := act_ex (n := n) S m
  have g0 := IntegralDuality.generalLinear_geometricData F n _ hn (isGLLevel_prod_principalLevel S m) (neat_congruence_level IntegralDuality.congruenceTorsionFree_holds₂ hp hov hm)
  have hJ : ∀ w ∉ S, principalLevelAtPlaces n S m w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w hw => if_neg hw
  have hker : (boundedLevel₂ n S m).χ = 1 := rfl
  let bound := n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)
  let E : ℕ → Set (HeckeOperatorIndex₅ n S → ℂ) := fun k => {θ | ∃ x : coefficientCohomology a (matRep Wl) (rationalToAdelicGL₅ F n) k, x ≠ 0 ∧
    ∀ i, (X i : MvPolynomial (HeckeOperatorIndex₅ n S) ℂ) • x = (C (θ i) : MvPolynomial (HeckeOperatorIndex₅ n S) ℂ) • x}
  have fin : ∀ k, (E k).Finite := fun k => by
    let H := coefficientCohomology a (matRep Wl) (rationalToAdelicGL₅ F n) k
    letI : Module ℂ H := Module.compHom H (algebraMap ℂ (MvPolynomial (HeckeOperatorIndex₅ n S) ℂ))
    haveI : IsScalarTower ℂ (MvPolynomial (HeckeOperatorIndex₅ n S) ℂ) H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    haveI : Module.Finite ℂ H := ((IntegralDuality.finTop_holds ℂ _ _ _ _ _ _ a (matRep Wl) _ _ _ g0 hker k).2.2
      (IntegralDuality.cohV.2 ℂ) inferInstance inferInstance).1
    exact eigen_fin H
  refine (((Finset.range (bound + 1)).finite_toSet).biUnion fun k _ => fin k).subset ?_
  rintro θ ⟨P, hw, hs, hy, rfl⟩
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 F n P w).1.1
  have hv : ∀ w, ∃ y : (P.loc w).Y, y ≠ 0 ∧ ∀ z ∈ principalLevelAtPlaces n S m w, (P.loc w).π z y = y := fun w => by
    unfold principalLevelAtPlaces
    split_ifs with h
    · exact hy w h
    · exact hs w h
  choose y y0 y1 using hv
  obtain ⟨k, x, -, hk, hx, hev⟩ := a2i_holds F n l.a _ (matRep Wl) (boundedLevel₂ n S m) S _ a hn (SphericalHeckeSystem.isWt_of l Wl hWl)
    ⟨⟨_, isLev S m, rfl, hJ⟩, ⟨_, isLev S m, hJ, fun _ _ => rfl⟩⟩ P y hw fun w => ⟨y0 w, fun z h => by
      have h' := mem_prod.1 h w
      rw [cmp_loc] at h'
      show _ = (1 : ℂ) • _
      rw [one_smul]
      exact y1 w z h'⟩
  refine Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le (deg_le F n k hk))) ⟨x, hx, fun i => ?_⟩
  have hf := orb_fin i.1.1 _ (WeightedShifting.PlaceHeckeIdeal.signedMinusculeDiagonal_apply_of_ne (N := n) i.1.1 (i.2 : ℕ) true)
  refine hev (X i) i.1.1 (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n)) (WeightedShifting.PlaceHeckeIdeal.tb i.1.1 n (i.2 : ℕ) true))
    (thS S P i) ?_ ?_
  · rw [ha i, dbl_map _ _ _ hf, sub_self]
    exact zero_mem _
  · rw [DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact _)]
    exact UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (good i.1.1) (hs i.1.1 i.1.2) (Nat.lt_succ_iff.1 i.2.2)
      (fun z hz => y1 i.1.1 z (by rw [hJ _ i.1.2]; exact hz))

end ArtinGaloisProofs.B3fin
