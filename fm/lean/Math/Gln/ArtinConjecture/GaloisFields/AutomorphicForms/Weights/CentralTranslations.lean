import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.ScalarAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ScalarActionWeightSumZero
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open ArtinGaloisProofs.CentralCharacterAbsValue (sc map_sc CentralRightTranslation zEnd)

variable {B : Base} {D : Datum B} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}

theorem cohomologyEnd_smul₃ (a : ℂ) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) :
    CohomologyEndomorphism₂ D U σ (a • φ) i = a • CohomologyEndomorphism₂ D U σ φ i := by
  let A : Rep ℂ (GL (Fin D.N) D.K) := Rep.of (DiagonalInvariantFunctionsRep D U σ)
  let G := GL (Fin D.N) D.K
  have e : groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) (a • φ) =
      a • groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ := by
    refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun f => funext fun x => ?_))
    rfl
  show (HomologicalComplex.homologyMap (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) (a • φ)) i).hom = _
  have e2 : HomologicalComplex.homologyMap (a • groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ) i =
      a • HomologicalComplex.homologyMap (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ) i := by
    have h := ShortComplex.homologyMap_smul (R := ℂ) ((HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map
      (groupCohomology.cochainsMap (A := A) (B := A) (MonoidHom.id G) φ)) a
    refine Eq.trans ?_ h
    unfold HomologicalComplex.homologyMap
    congr 1
  rw [e, e2]
  rfl

theorem centralTranslation_mul (i : ℕ) (s s' : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s) (hs' : ∀ g, s' * g = g * s')
    (h : ∀ g, s * s' * g = g * (s * s')) :
    CohomologyEndomorphism₂ D U σ (CentralRightTranslation (s * s') h) i = CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i * CohomologyEndomorphism₂ D U σ (CentralRightTranslation s' hs') i := by
  have e : (CentralRightTranslation (s * s') h : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = CentralRightTranslation s' hs' ≫ CentralRightTranslation s hs :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show f.1 (g * (s * s')) = f.1 (g * s * s')
      rw [mul_assoc])))
  rw [e]
  unfold CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem centralTranslation_commute (i : ℕ) (s s' : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s) (hs' : ∀ g, s' * g = g * s') :
    Commute (CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i) (CohomologyEndomorphism₂ D U σ (CentralRightTranslation s' hs') i) := by
  have h : ∀ g, s * s' * g = g * (s * s') := fun g => Commute.mul_left (hs g) (hs' g)
  have h' : ∀ g, s' * s * g = g * (s' * s) := fun g => Commute.mul_left (hs' g) (hs g)
  have e : s * s' = s' * s := hs s'
  show _ * _ = _ * _
  rw [← centralTranslation_mul i s s' hs hs' h, ← centralTranslation_mul i s' s hs' hs h']
  simp only [e]

theorem exists_centralTranslation_eq_prod_smul (i : ℕ) (t : RamanujanSelberg.Pl D.K → FiniteAdelicGL₁₁ D) (ht : ∀ w g, t w * g = g * t w) (e : RamanujanSelberg.Pl D.K → ℕ)
    (a : RamanujanSelberg.Pl D.K → ℂ) (y : HcV D U σ i) (P : Finset (RamanujanSelberg.Pl D.K))
    (hy : ∀ w ∈ P, CohomologyEndomorphism₂ D U σ (CentralRightTranslation (t w) (ht w)) i y = a w • y)
    (x : ∀ w : RamanujanSelberg.Pl D.K, (w.adicCompletion D.K)ˣ) (hx : ∀ w, atW D w (t w) = sc (x w))
    (hx' : ∀ w u, u ≠ w → atW D u (t w) = 1) :
    ∃ (s : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s),
      (∀ u, atW D u s = sc (if u ∈ P then x u ^ e u else 1)) ∧
      CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i y = (∏ w ∈ P, a w ^ e w) • y := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨1, fun g => by simp, fun u => by simp, ?_⟩
    have : (CentralRightTranslation (1 : FiniteAdelicGL₁₁ D) (fun g => by simp) : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = 𝟙 _ :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show f.1 (g * 1) = f.1 g
        rw [mul_one])))
    rw [this]
    unfold CohomologyEndomorphism₂
    rw [CategoryTheory.Functor.map_id, Finset.prod_empty, one_smul]
    rfl
  | insert w P hw ih =>
    obtain ⟨s, hs, h1, h2⟩ := ih fun u hu => hy u (Finset.mem_insert_of_mem hu)
    have hp : ∀ g, t w ^ e w * g = g * t w ^ e w := fun g => Commute.pow_left (ht w g) _
    have hm : ∀ g, t w ^ e w * s * g = g * (t w ^ e w * s) := fun g => Commute.mul_left (hp g) (hs g)
    refine ⟨t w ^ e w * s, hm, fun u => ?_, ?_⟩
    · rw [map_mul, map_pow, h1]
      by_cases hu : u = w
      · subst hu
        rw [hx, if_neg hw, if_pos (Finset.mem_insert_self _ _), map_one, mul_one, map_pow]
      · rw [hx' w u hu, one_pow, one_mul]
        simp [hu]
    · rw [centralTranslation_mul i _ s hp hs hm, Module.End.mul_apply, h2, map_smul, ArtinGaloisProofs.CentralCharacterAbsValue.cohomologyEnd_centralRightTranslation_pow i (t w) (ht w) (e w) hp]
      have hpow : ∀ m : ℕ, (CohomologyEndomorphism₂ D U σ (CentralRightTranslation (t w) (ht w)) i ^ m) y = a w ^ m • y := fun m => by
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, Module.End.mul_apply, hy w (Finset.mem_insert_self _ _), map_smul, ihm, smul_smul, pow_succ']
      rw [hpow, smul_smul, Finset.prod_insert hw, mul_comm]

theorem smul_centralTranslation_scalar (i : ℕ) (c : (D.K)ˣ) (χ : ℂ) (hχ : ∀ v, σ (sc c⁻¹) v = χ • v) (s : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s)
    (hu : (iK D (sc c))⁻¹ * s ∈ U) (y : HcV D U σ i) : χ • CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i y = y := by
  have hz : ∀ g : GL (Fin D.N) D.K, sc c⁻¹ * g = g * sc c⁻¹ := fun g => ArtinGaloisProofs.CentralCharacterAbsValue.sc_comm _ g
  have e : χ • (CentralRightTranslation s hs : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = zEnd (sc c⁻¹) hz _ :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show χ • f.1 (g * s) = σ (sc c⁻¹) (f.1 ((iK D (sc c⁻¹))⁻¹ * g))
      rw [hχ, map_inv, map_inv, inv_inv]
      have hg : iK D (sc c) * g = g * iK D (sc c) := by
        unfold iK
        rw [map_sc]
        exact ArtinGaloisProofs.CentralCharacterAbsValue.sc_comm _ g
      congr 1
      rw [show g * s = iK D (sc c) * g * ((iK D (sc c))⁻¹ * s) by rw [hg]; group]
      exact f.2 _ hu _)))
  rw [← LinearMap.smul_apply, ← cohomologyEnd_smul₃, e]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ArtinGaloisProofs.CentralCharacterAbsValue.cochains_central (sc c⁻¹) hz _ i)) y

end ArtinGaloisProofs.ScalarActionWeightSumZero
