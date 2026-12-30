import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.LevelComplex
set_option autoImplicit false
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base}

abbrev LevelQuotientRing (D : Datum J) (c : Coef J) (n j : ℕ) : Type := LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j

def ocE (c : Coef J) : c.O ≃+* ArtinGalois.ZZ.CoefficientSubring c :=
  Subring.equivMapOfInjective _ _ (algebraMap (PadicAlgCl J.p) ℂ_[J.p]).injective

instance algebra_over_integerImage (D : Datum J) (c : Coef J) (n j : ℕ) : Algebra (ArtinGalois.ZZ.CoefficientSubring c) (LevelQuotientRing D c n j) :=
  ((algebraMap c.O (LevelQuotientRing D c n j)).comp (ocE c).symm.toRingHom).toAlgebra

def mcOf {D : Datum J} {c : Coef J} {H : Type} (C : Cx D c H) (n j : ℕ) : MatrixComplex₂ (LevelQuotientRing D c n j) (C.rk n) where
  d i := (C.d n i).map (Ideal.Quotient.mk _)
  dd i := by rw [← Matrix.map_mul, C.dd n i, Matrix.map_zero _ (map_zero _)]
  bnd := by obtain ⟨m, hm⟩ := C.bnd; exact ⟨m, fun i hi => hm n i hi⟩

def heckeMatricesOf {D : Datum J} {c : Coef J} {H : Type} (C : Cx D c H) (n j : ℕ) : RamanujanSelberg.Pl D.K → ℕ → GradedMatrixEnd (C.rk n) (LevelQuotientRing D c n j) :=
  fun w k i => (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w k)) i).map (Ideal.Quotient.mk _)

theorem snd_ad_add (D : Datum J) (x y : RamanujanSelberg.Ad D.K) : (x + y).2 = x.2 + y.2 := rfl
theorem snd_ad_one (D : Datum J) : (1 : RamanujanSelberg.Ad D.K).2 = 1 := rfl
theorem snd_ad_zero (D : Datum J) : (0 : RamanujanSelberg.Ad D.K).2 = 0 := rfl
theorem localComponent_placeEmbedding_val (D : Datum J) (w w' : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (w.adicCompletion D.K)) (a b : Fin D.N) :
    (atW D w' (finitePlaceInclusion₂ (N := D.N) w k)) a b = (1 : Matrix (Fin D.N) (Fin D.N) (w'.adicCompletion D.K)) a b +
      Pi.single (M := fun u : RamanujanSelberg.Pl D.K => u.adicCompletion D.K) w ((k : Matrix _ _ _) a b - (1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) a b) w' := by
  rw [show (atW D w' (finitePlaceInclusion₂ (N := D.N) w k)) a b = RestrictedProduct.evalRingHom _ w'
    (((RamanujanSelberg.finitePlaceEmbedding w k : GL (Fin D.N) (RamanujanSelberg.Ad D.K)) : Matrix (Fin D.N) (Fin D.N) (RamanujanSelberg.Ad D.K)) a b).2 from rfl]
  simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply, snd_ad_add]
  erw [map_add]
  change _ + RestrictedProduct.evalRingHom _ w' (RestrictedProduct.single
    (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) w (((k : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) - 1) a b)) = _
  congr 1
  · by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, snd_ad_one]; exact map_one _
    · rw [Matrix.one_apply_ne hab, Matrix.one_apply_ne hab, snd_ad_zero]; exact map_zero _
theorem localComponent_placeEmbedding_self (D : Datum J) (w : RamanujanSelberg.Pl D.K) (k : GL (Fin D.N) (w.adicCompletion D.K)) :
    atW D w (finitePlaceInclusion₂ (N := D.N) w k) = k := by
  ext a b; rw [localComponent_placeEmbedding_val]; simp
theorem localComponent_placeEmbedding_of_ne (D : Datum J) {w w' : RamanujanSelberg.Pl D.K} (h : w' ≠ w) (k : GL (Fin D.N) (w.adicCompletion D.K)) :
    atW D w' (finitePlaceInclusion₂ (N := D.N) w k) = 1 := by
  ext a b; rw [localComponent_placeEmbedding_val]; simp [h]

def NebentypusLevelIsLevel : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (n j cc : ℕ) (Mx S : Set QPlace), D.SatisfiesStandingConditions →
  ArtinGalois.ZZ.IsMixedPlaceSet D Mx → (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) → 1 ≤ cc → ArtinGalois.ZZ.NebentypusSmallLevel →
  ∀ κ : LevelSubgroup D n cc →* (LevelQuotientRing D c n j)ˣ, (∀ u : LevelSubgroup D n cc, inverseNebentypus D c n (aFree D c n j) u.1 = 1 → κ u = 1) →
  IsLevelK (auxiliaryObject₂ D.K (S \ Mx)) (LevelSubgroup D n cc) κ

def CoefficientBasisTrivialization : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D)
  (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W0) (n j cc : ℕ), ArtinGalois.ZZ.FitsZ B → TwAt D c W0 n (aFree D c n j) cc →
  ∃ (κ : LevelSubgroup D n cc →* (LevelQuotientRing D c n j)ˣ) (ρ : Representation (LevelQuotientRing D c n j) (LevelSubgroup D n cc) (Fin Λ.nd → LevelQuotientRing D c n j))
    (Φ : LatticeCoefficientModule D c W0 n (aFree D c n j) ≃ₗ[LevelQuotientRing D c n j] (Fin Λ.nd → LevelQuotientRing D c n j)),
    (∀ u : LevelSubgroup D n cc, inverseNebentypus D c n (aFree D c n j) u.1 = 1 → κ u = 1) ∧
    (∀ u : LevelSubgroup D n cc, inverseNebentypus D c n (aFree D c n j) u.1 = 1 → pPart D u.1 = 1 → coefficientModuleRep D c W0 n (aFree D c n j) cc u = 1) ∧
    (∀ u x, Φ (coefficientModuleRep D c W0 n (aFree D c n j) cc u x) = ρ u (Φ x)) ∧
    IsCoef (O := ArtinGalois.ZZ.CoefficientSubring c) Λ.V κ ρ

def HeckeZ : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (U : Subgroup (ArtinGalois.Fam.FiniteAdelicGL₁₁ D)) {R M : Type} [CommRing R]
  [AddCommGroup M] [Module R M] (ρ : Representation R U M) (w : RamanujanSelberg.Pl D.K),
  (∃ Jl : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K)), Jl w = RamanujanSelberg.KO w D.N ∧
    ∀ g, g ∈ U ↔ ∀ w', cpt w' g ∈ Jl w') →
  (∀ (k : GL (Fin D.N) (w.adicCompletion D.K)) (h : finitePlaceInclusion₂ (N := D.N) w k ∈ U), ρ ⟨_, h⟩ = 1) →
  (∀ t : ArtinGalois.Fam.FiniteAdelicGL₁₁ D, ∃ Rs, IsReps D U t Rs) →
  IsHecke (K := D.K) (N := D.N) (U := U) (ρ := ρ) w 0 (𝟙 _) ∧
  ∀ (i : ℕ) (ψ : FuR D U ρ ⟶ FuR D U ρ), 1 ≤ i → i ≤ D.N → IsTop D U ρ w i ψ →
    IsHecke (K := D.K) (N := D.N) (U := U) (ρ := ρ) w i (cochainMapOfHom D ψ)

def TransZ : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] (N : ℕ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) {R M M' : Type}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (ρ : Representation R U M)
  (ρ' : Representation R U M') (Φ : M ≃ₗ[R] M'), (∀ u x, Φ (ρ u x) = ρ' u (Φ x)) →
  ∃ E : LevelCochainComplex₄ U ρ ≅ LevelCochainComplex₄ U ρ', ∀ (w : RamanujanSelberg.Pl K) (j : ℕ) (t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ), IsHecke w j t → IsHecke w j (E.inv ≫ t ≫ E.hom)

def HomotopicMatricesChainHomotopy : Prop := ∀ {R : Type} [CommRing R] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
  (dd : ∀ i, d (i + 1) * d i = 0) (t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (ht : IsChain d t) (ht' : IsChain d t'),
  ChainHomotopic d t t' → Nonempty (Homotopy (toCCHom rk d dd t ht) (toCCHom rk d dd t' ht'))

def PlacesZ : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (n : ℕ) (S : Set QPlace),
  (∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w) →
  ∀ w ∉ auxiliaryObject₂ D.K S, (J.p : 𝓞 D.K) ∉ w.asIdeal ∧ ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w

def DoubleCosetFiniteRepresentatives : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (n cc : ℕ), 1 ≤ cc → ∀ t : ArtinGalois.Fam.FiniteAdelicGL₁₁ D,
  ∃ Rs : Finset (ArtinGalois.Fam.FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs

end ArtinGaloisProofs.LevelComplexHeckeMatrices
