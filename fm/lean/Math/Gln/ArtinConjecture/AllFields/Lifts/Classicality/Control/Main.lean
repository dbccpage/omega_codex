import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Weight
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.Hecke
import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.ArithmeticGroupFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.FiniteModule
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.SchwartzImageFinite
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftWellDefined
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftRightInverse
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftAssembly
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftIndependence
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftEquivariance
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.CycleLifting
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.FinitenessFromShapiro
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.ShapiroFiniteGeneration
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.Duality
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.UniversalCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.HeckeConvolution
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂
open ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation (tors_bound kill exists_isDiagPowersAtP)

theorem l1Lift : L1Lift := l1Join2_holds finiteCoeffSchwartz_holds (liftSectionOfParts_holds liftWellDefined_holds projectionLiftEqSelf_holds) liftIndepOfCompactSet_holds liftTranslationEquivariant_holds homLiftCls_holds

theorem finite_groupHomology_of_schwartz {K O M : Type} [Field K] [NumberField K] [CommRing O] [AddCommGroup M] [Module O M] {N m} {c : Chr K N O} {U D lam} (e : c.ind M = SchwartzModule.sub M U D lam) :
    (Finite (groupHomology (.of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N))) m) → Finite (groupHomology (c.rep M) m)) ∧
    ∀ {T x}, (∀ f : c.ind M, (act T f).1 = ArithmeticGroupCohomology.transl (S := O) M x f.1) → (∀ f : Rep.of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N)) ⟶ .of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N)),
      (∀ φ g, (f.hom φ).1 g = ArithmeticGroupCohomology.transl M x φ.1 g) → (groupHomology.functor O (GLq K N) m).map f = 0) → c.Kills M T m := by
  let a : c.rep M ⟶ .of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N)) := Rep.ofHom ⟨Submodule.inclusion e.le, fun _ => rfl⟩
  let b : .of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N)) ⟶ c.rep M := Rep.ofHom ⟨Submodule.inclusion e.ge, fun _ => rfl⟩
  obtain ⟨i, h1, h2⟩ : ∃ i : c.rep M ≅ .of (SchwartzModule.rho M U D lam (rationalToAdelicGL₅ K N)), (∀ f, (i.hom.hom f).1 = f.1) ∧ ∀ f, (i.inv.hom f).1 = f.1 :=
    ⟨⟨a, b, rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨((groupHomology.functor O (GLq K N) m).mapIso i).toLinearEquiv.toEquiv.finite_iff.2, fun {T x} h H => ?_⟩
  have := H (i.inv ≫ c.op M T ≫ i.hom) fun φ g => by rw [← h2 φ, ← h, ← h1]; rfl
  rwa [Functor.map_comp, Functor.map_comp, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this

theorem mem_Off_iff_isJt {K : CharactersWithLocalConditions.Fld} [NumberField K] {N b p : ℕ} {S : Finset (Pl K)} (g : GLa K N) : g ∈ Off N b S (Wild p) ↔ IntegralWeightHeckeData.IsInTameLevel p (lev N b S) g := mem_split

attribute [local irreducible] Lev lev split

theorem absent {K : CharactersWithLocalConditions.Fld} [NumberField K] {N b p m : ℕ} [Fact p.Prime] {O V W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [Module.Free O V] [Module.Finite O V] [AddCommGroup W] [Module ℂ W] (pos : 0 < N) (nu : ¬ IsUnit (p : O))
    (fin : Finite (O ⧸ Ideal.span {(p : O)})) {ι : O →+* ℂ} (inj : Function.Injective ι) (c : Chr K N O) (le : ∀ w, Wild p w → w ∈ c.S)
    (hA : ∀ w ∈ c.S, c.A w = ones b w) {σ : Representation O (Lev N b c.S) V} {ρ : Representation ℂ (GLq K N) W} {lam v ell σℂ B}
    (hV : SchwartzLifting.IwahoriModuleHypotheses p (Up N (· ∈ c.S)) _ (Lo N b (· ∈ c.S)) (DiagonalLevelFactor N b c.S (· ∈ c.S)) σ (Lo_le fun _ => id) (Di_le_Lev fun _ => id) lam v ell) (hB : IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B)
    (key : ∀ (d : DiagonalLevelFactor N b c.S (· ∈ c.S)) t, c.IsBorelAt d t → (∏ v ∈ c.S, ∏ i, c.χ v i (t v i)) * lam d = 1)
    {a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)).Act (MvPolynomial ({v // v ∉ c.S} × Fin N) ℂ)}
    (sph : ∀ x : {v // v ∉ c.S} × Fin N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a x.1.1 (x.2 + 1) (.X x)) (θ : Pl K × Fin N → O)
    (dies : ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker (MvPolynomial.aeval (R := ℂ) fun x : {v // v ∉ c.S} × Fin N => ι (θ (x.1.1, x.2)))) (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ K N) m)) : c.Absent θ m := by
  have hJ := isJ (N := N) (b := b) le
  have hJt := mem_Off_iff_isJt (N := N) (b := b) (p := p) (S := c.S)
  have isLev := isLev (N := N) (b := b) (S := c.S)
  have co := ArtinAllFieldsLemmas.TriangularLevelData.J_compact_open (p := p) (b := b + 1) b.succ_pos isLev (Lev N b c.S) hJ
  obtain ⟨t, ht, hG⟩ := exists_groupHypothesis_iwahoriFactors co
  have hyp := SchwartzLifting.Hyp.mk hG hV
  have orb := arithmeticGroup_orbits_finite K N _ co.1 co.2
  have hom (g) := arithmeticGroup_homology_finite K N _ co.1 co.2 g O
  refine ⟨fun M _ _ _ => (finite_groupHomology_of_schwartz (ind_eq co.1 hA key M)).1 (prop2aAbsJoin_holds l1Lift shapiroHomologyFinitelyGenerated_holds p _ _ _ _ t σ _ _ lam v ell hyp fin _ orb hom m), ?_⟩
  obtain ⟨op, st⟩ := exists_stands ι sph le
  obtain ⟨tp, htp⟩ := exists_isDiagPowersAtP (E := K) (N := N) p
  have off (T h m w k) := (st T).off h m w (le w k)
  obtain ⟨T, ne, e, he⟩ := schwartzHomologyDuality_holds arithmeticGroup_orbits_finite arithmeticGroup_homology_finite K N pos p (b + 1) b.succ_pos _ isLev _ _ _ (Off N b c.S (Wild p)) tp (mem_Up_iff_isUnipotentAboveP (p := p)) (mem_diagonalLevelFactor_wild_iff (p := p) (b := b) (S := c.S)) hJ hJt htp
    O nu fin ι inj V σ W ρ σℂ B hB _ op off (fun T => (st T).mem) _ (MvPolynomial.map ι) (by simp)
    (top_unique ((MvPolynomial.basisMonomials _ ℂ).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun d => ⟨.monomial d 1, by simp⟩))))
    _ (ArithmeticGroupCohomology.Level.triv ℂ (Lev N b c.S)) rfl rfl a (fun T => (st T).dual) m dies
  have := shapiroHomologyFinitelyGenerated_holds p _ _ _ _ t σ _ _ lam v ell hyp (M := O) _ orb hom (m - 1)
  obtain ⟨e', he'⟩ := tors_bound (p : O) nu (groupHomology (.of (SchwartzLifting.leftTranslationRep₄ O _ σ (rationalToAdelicGL₅ K N))) (m - 1))
  obtain ⟨T', hT⟩ : ∃ T', T' = (p : O) ^ (2 * (e + e')) • T := ⟨_, rfl⟩
  refine ⟨T'.rename fun x => (x.1.1, x.2), fun x h => ?_, fun z => ?_, fun M _ _ _ => ?_⟩
  · obtain ⟨x, -, rfl⟩ := MvPolynomial.mem_vars_rename _ _ h
    exact x.1.2
  · have := congrArg ι z
    rw [MvPolynomial.eval_rename, hT, MvPolynomial.smul_eval, map_mul, MvPolynomial.map_eval, map_zero] at this
    rw [MvPolynomial.aeval_eq_eval] at ne
    exact mul_ne_zero (by simp [(Fact.out : p.Prime).ne_zero]) ne this
  have keep (M : Type) [AddCommGroup M] [Module O M] (F) (h : F ∈ SchwartzLifting.A M _ σ) :=
    ArtinAllFieldsLemmas.HeckeInducedModuleConv.main p _ (Fact.out : p.Prime).ne_zero _ _ (Off N b c.S (Wild p)) hJ hJt σ
      (fun j m => ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.contragredientLattice_act_eq_one inj hB j fun w => (mem_split.1 m w).1) _ (off T) (st T).mem h
  have comm {y : GLa K N} (hy : ∀ w ∉ c.S, localComponentGL w y = 1) {h} (m : h ∈ (op T).coeff.support) : y * h = h * y := gl_ext fun w => by
    by_cases k : w ∈ c.S
    exacts [by simp [(st T).off h m w k], by simp [hy w k]]
  have lift := l1Lift (M := M) p _ _ _ _ t σ _ _ lam v ell hyp (rationalToAdelicGL₅ K N) m
  refine (finite_groupHomology_of_schwartz (m := m) (ind_eq co.1 hA key M)).2 (x := op T') ((st T').eq M) ?_
  rw [hT, op.map_smul]
  refine kill _ _ _ σ lam ell t _ m (op T) _ hG.closedN co.2 lift.1 lift.2 (keep M)
    (fun F h l => ArtinAllFieldsLemmas.HeckeInducedModuleConv.e_comm hG.closedN co.2 σ t l ell _ (fun h m => ⟨comm ht m, fun n k => comm (fun w => (mem_split.1 k w).2) m⟩) h)
    (universalCoefficientsInduced_holds p _ σ co.1 co.2 (op T) keep _ m (e + e') (fun f h y => ?_) (fun y h => ?_) M _ fun _ _ => rfl)
  · rw [add_comm e, pow_add, mul_smul, he f h y, smul_zero]
  · rw [pow_add, mul_smul, he' y h, smul_zero]

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
