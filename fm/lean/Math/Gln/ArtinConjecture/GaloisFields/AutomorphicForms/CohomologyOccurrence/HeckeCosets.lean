import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SmallerLevelEmbedding
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.OccurrenceInCohomology.Comparison
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField CategoryTheory groupCohomology Filter
open ArithmeticGroupCohomology (rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ matRep coefficientCohomology coefficientModule standardParabolic)
open AutomorphicCohomology.CocycleAdditiveEquivalence (cohAdd cohAdd_pi pullbackCocycle_val cocycles_ext_iCocycles iCocycles_smul_apply pi_smul)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.RegularWeightCohomologyOccurrence
open ArtinGalois.ZCoh
variable (D : NumberFieldOddRank)

theorem isUniformizer_chosenUniformizer₂ (w : _root_.RamanujanSelberg.Pl D.K) : _root_.RamanujanSelberg.Unif w (SymplecticTransfer.unif w) := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif

theorem embB {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : GL (Fin D.N) D.K →* Matrix δ δ ℂ) (e : V ≃ₗ[ℂ] (δ → ℂ))
    (he : ∀ γ v, e (σ γ v) = matRep W γ (e v))
    (U : Subgroup (FiniteAdelicGL₁₂ D)) {T : Type} [CommRing T] [Algebra ℂ T] (L : ArithmeticGroupCohomology.Level ℂ (FiniteAdelicGL₁₂ D)) (a : L.Act T)
    (hχ : L.χ = 1) (hK : L.K = U) (i : ℕ) :
    ∃ E : HcV D U σ i →+
        coefficientCohomology a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype) i,
      Function.Bijective E ∧
      (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ T c • E x) ∧
      ∀ (φ : Rep.of (LevelFunctionsRep D U σ) ⟶ Rep.of (LevelFunctionsRep D U σ)) (t : T),
        (∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op t) f.1 g) → ∀ x, E (CohomologyEndomorphism₃ D U σ φ i x) = t • E x := by
  let Ar : Rep ℂ (GL (Fin D.N) D.K) := Rep.of (LevelFunctionsRep D U σ)
  let Br := coefficientModule a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype)
  have hle : L.K ≤ U := hK.le
  let P : Ar.V →+ Br.V := AddMonoidHom.mk' (fun f : LevelFunctions₂ D U => (⟨fun g => e (f.1 g), fun k g => by
      rw [hχ]
      simpa using congrArg e (f.2 k.1 (hle k.2) g)⟩ : ArithmeticGroupCohomology.Fn a (δ → ℂ)))
    fun (f f' : LevelFunctions₂ D U) => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => map_add e _ _
  have hP : ∀ γ x, P (Ar.ρ ((standardParabolic D.K D.N ∅).subtype γ) x) = Br.ρ γ (P x) := fun γ x =>
    ArithmeticGroupCohomology.Fn.ext (a := a) fun g => he _ _
  have inv : ∀ (f : ArithmeticGroupCohomology.Fn a (δ → ℂ)) (k : FiniteAdelicGL₁₂ D), k ∈ L.K → ∀ g, f.val (g * k) = f.val g := fun f k hk g => by
    have := f.2 ⟨k, hk⟩ g
    rw [hχ] at this
    change Subtype.val f (g * k) = Subtype.val f g
    simpa using this
  let R : Br.V →+ Ar.V := AddMonoidHom.mk' (fun f : ArithmeticGroupCohomology.Fn a (δ → ℂ) => (⟨fun g => e.symm (f.val g), fun u hu g => by
      show e.symm (f.val (g * u)) = e.symm (f.val g)
      rw [inv f u (hK ▸ hu) g]⟩ : LevelFunctions₂ D U))
    fun (f f' : ArithmeticGroupCohomology.Fn a (δ → ℂ)) => Subtype.ext (funext fun g => map_add e.symm _ _)
  let q : GL (Fin D.N) D.K →* standardParabolic D.K D.N ∅ :=
    (MonoidHom.id _).codRestrict _ fun γ => by rw [ArtinGaloisProofs.l1a.parabolic_empty_eq_top]; trivial
  have hR : ∀ γ x, R (Br.ρ (q γ) x) = Ar.ρ γ (R x) := fun γ x => Subtype.ext (funext fun g => by
    show e.symm (matRep W γ (ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * g))) = σ γ (e.symm (ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * g)))
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply])
  have hRP : ∀ x, R (P x) = x := fun x => Subtype.ext (funext fun g => by
    show e.symm (e (x.1 g)) = x.1 g
    simp)
  have hPR : ∀ x, P (R x) = x := fun x => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => by
    show e (e.symm (ArithmeticGroupCohomology.Fn.val (a := a) x g)) = ArithmeticGroupCohomology.Fn.val (a := a) x g
    simp
  refine ⟨cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Function.LeftInverse.injective (g := cohAdd Br Ar q R hR i) fun x => ?_
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [cohAdd_pi, cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles Ar i fun y => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    exact hRP _
  · refine Function.RightInverse.surjective (g := cohAdd Br Ar q R hR i) fun x => ?_
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Br i x
    rw [cohAdd_pi, cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    exact hPR _
  · intro c x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [← pi_smul, cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, iCocycles_smul_apply, pullbackCocycle_val]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v := P ((iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)) with hv
    show e (c • _) = ArithmeticGroupCohomology.transl _ (a.op (algebraMap ℂ T c)) (ArithmeticGroupCohomology.Fn.val (a := a) v) g
    rw [ArithmeticGroupCohomology.Level.Act.congr _ (a.alg c) (show ArithmeticGroupCohomology.Fn.val (a := a) v ∈ L.sub _ from Subtype.property _), AlgHom.commutes, hv]
    exact map_smul e c _
  · intro φ t h x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    show cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i ((AutomorphicCohomology.ProductCohomologyBijection.toR φ).coh i (π Ar i z)) = _
    rw [AutomorphicCohomology.ProductCohomologyBijection.coh_pi', cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, pullbackCocycle_val, AutomorphicCohomology.ProductCohomologyBijection.i_map]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v : LevelFunctions₂ D U := (iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)
    show e ((φ.hom v).1 g) = ArithmeticGroupCohomology.transl _ (a.op t) (fun g => e (v.1 g)) g
    rw [h]
    exact (ArtinGaloisProofs.l1a.transl_lin e.toLinearMap _ _ _).symm


theorem monoidAlgebra_mapDomain_finset_sum₂ {M N R ι : Type} [Semiring R] (f : M → N) (s : Finset ι) (x : ι → MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, x i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem dbl_map (w : RamanujanSelberg.Pl D.K) (δ : GL (Fin D.N) (w.adicCompletion D.K))
    (hf : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (δ : GL (Fin D.N) (w.adicCompletion D.K) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin D.N))).Finite) :
    MonoidAlgebra.mapDomain (localToAdelicGL w) (dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) δ) =
      dbl ℂ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) δ := by
  unfold ArithmeticGroupCohomology.dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, monoidAlgebra_mapDomain_finset_sum₂]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MonoidAlgebra.mapDomain_single]
  rfl

theorem unit_int (w : RamanujanSelberg.Pl D.K) (x : (w.adicCompletion D.K)ˣ) (hx : Valued.v (x : w.adicCompletion D.K) = 1) :
    ∃ u : (w.adicCompletionIntegers D.K)ˣ, ((u : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) = x := by
  have h1 : (x : w.adicCompletion D.K) ∈ w.adicCompletionIntegers D.K := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hx]
  have h2 : ((x⁻¹ : (w.adicCompletion D.K)ˣ) : w.adicCompletion D.K) ∈ w.adicCompletionIntegers D.K := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
  refine ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩, rfl⟩

theorem coset_eq (U : Subgroup (FiniteAdelicGL₁₂ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw) (w : RamanujanSelberg.Pl D.K) (hw : Uw w = RamanujanSelberg.KO w D.N) (j : ℕ)
    (ϖ : (w.adicCompletion D.K)ˣ) (hϖ : RamanujanSelberg.Unif w ϖ) (t : FiniteAdelicGL₁₂ D) (ht : IsLoc D w j ϖ t) :
    (t : FiniteAdelicGL₁₂ D ⧸ U) = (localToAdelicGL w (UnitaryTraceFormula.tk w D.N j) : FiniteAdelicGL₁₂ D ⧸ U) := by
  rw [QuotientGroup.eq, hU, ArtinGaloisProofs.l1a.mem_prod]
  intro w'
  rw [map_mul, map_inv]
  by_cases h : w' = w
  · subst h
    rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc, hw]
    have hv : Valued.v (((SymplecticTransfer.unif w')⁻¹ * ϖ : (w'.adicCompletion D.K)ˣ) : w'.adicCompletion D.K) = 1 := by
      have h0 := isUniformizer_chosenUniformizer₂ D w'
      unfold RamanujanSelberg.Unif at h0 hϖ
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h0, hϖ, inv_mul_cancel₀ (by simp)]
    obtain ⟨u, hu⟩ := unit_int D w' _ hv
    let d : Fin D.N → (w'.adicCompletionIntegers D.K)ˣ := fun a => if a.val < j then u else 1
    let g : GL (Fin D.N) (w'.adicCompletionIntegers D.K) :=
      ⟨Matrix.diagonal fun a => (d a : w'.adicCompletionIntegers D.K),
        Matrix.diagonal fun a => ((d a)⁻¹ : (w'.adicCompletionIntegers D.K)ˣ),
        by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩
    have key : UnitaryTraceFormula.tk w' D.N j * Matrix.GeneralLinearGroup.map (w'.adicCompletionIntegers D.K).subtype g = localComponentGL w' t := by
      refine Units.ext (Matrix.ext fun a b => ?_)
      have e := ht a b w'
      rw [show (localComponentGL w' t).val a b = comp D t w' a b from rfl, e]
      rw [Units.val_mul]
      simp only [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.GeneralLinearGroup.map, g, d]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a.val < j
        · simp [ha, hu]
        · simp [ha]
      · simp [hab]
    have : (localComponentGL w' t)⁻¹ * UnitaryTraceFormula.tk w' D.N j = (Matrix.GeneralLinearGroup.map (w'.adicCompletionIntegers D.K).subtype g)⁻¹ := by
      rw [← key, mul_inv_rev, inv_mul_cancel_right]
    rw [this]
    exact Subgroup.inv_mem _ ⟨g, rfl⟩
  · have h1 : localComponentGL w' t = 1 := Units.ext (Matrix.ext fun a b => by
      have e := ht a b w'
      rw [dif_neg (fun hh => h hh.1)] at e
      exact e.trans (by by_cases hab : a = b <;> simp [hab]))
    rw [h1, AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h, inv_one, one_mul]
    exact one_mem _

end ArtinGaloisProofs.RegularWeightCohomologyOccurrence
