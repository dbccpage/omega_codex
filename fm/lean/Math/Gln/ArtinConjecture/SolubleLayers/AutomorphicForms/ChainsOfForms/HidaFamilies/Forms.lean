import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.ComponentFamily
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Density
import Gln.ArtinConjecture.GaloisFields.Families.HidaPoints.PointSequences
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

theorem good_open (f64 : SimplePointIdealCorollary) {H : Type} {C : Cx D c H} (h0 : C.FamilyComplexHypotheses) (B : Bse D c) {A : Type} [CommRing A] [IsDomain A]
    (s : B.A →+* A) (t : bT D c →+* A) (h : ∀ x, s (B.s x) = t (levelwiseAlgebraMap D c x))
    (good : C.Good ((algebraMap A (FractionRing A)).comp t)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (L : Type) [Field L] (y : A →+* L), y a ≠ 0 → C.Good (y.comp t) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : B.T →+* A, ψ.comp B.incl = t :=
    ⟨ArtinGaloisProofs.IwasawaFiniteOrderFactorization.tensorPt (R := bS D c) s t h, RingHom.ext (ArtinGaloisProofs.IwasawaFiniteOrderFactorization.tensorPt_right (R := bS D c) s t h)⟩
  obtain ⟨k1, k2⟩ := f64 J D c H C h0 C.EisensteinClosureIdeal B
  replace good := (ArtinGaloisProofs.HidaGeneralisedEigenvectors.good_iff C _).2 good
  obtain ⟨Q, ⟨hQ, le⟩, -⟩ := k1 _ ((algebraMap A (FractionRing A)).comp ψ) good
  have : Q.IsPrime := hQ.1.1
  obtain ⟨Z, u, rfl⟩ : ∃ (Z : B.GoodFamilyComponent C C.EisensteinClosureIdeal) (u : Z.Z →+* A), u.comp Z.π = ψ := by
    obtain ⟨u, hu⟩ : ∃ u : B.T ⧸ Q →+* A, u.comp (Ideal.Quotient.mk Q) = ψ :=
      ⟨Ideal.Quotient.lift Q ψ fun x hx => (IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).1 (le hx), rfl⟩
    exact ⟨{ Z := B.T ⧸ Q
             π := Ideal.Quotient.mk Q
             surj := Ideal.Quotient.mk_surjective
             hπ := fun _ => rfl
             comp := by rw [Ideal.mk_ker]; exact hQ
             good := ⟨FractionRing A, inferInstance, (algebraMap A (FractionRing A)).comp u, by subst hu; exact good⟩ }, u, hu⟩
  obtain ⟨I, hI, -⟩ := (k2 Z).2.2.2.1
  obtain ⟨a, ha, ne⟩ := (hI _ ((algebraMap A (FractionRing A)).comp u)).1 good
  exact ⟨u a, fun e => ne (by rw [RingHom.comp_apply, e, map_zero]), fun L _ y hy =>
    (ArtinGaloisProofs.HidaGeneralisedEigenvectors.good_iff C _).1 ((hI L (y.comp u)).2 ⟨a, ha, hy⟩)⟩

theorem fin_comp {G H K : Type} [CommGroup G] [CommGroup H] [CommGroup K] {δ : G →* H} (h : IsOfFinOrder δ) (i : H →* K) :
    IsOfFinOrder (i.comp δ) := (MonoidHom.compHom i).isOfFinOrder h

theorem exists_char {G K : Type} [CommGroup G] [Field K] (u : G →* K) (h : ∃ k, 0 < k ∧ ∀ g, u g ^ k = 1) :
    ∃ μ : G →* Kˣ, IsOfFinOrder μ ∧ ∀ g, u g = μ g :=
  ⟨u.toHomUnits, isOfFinOrder_iff_pow_eq_one.2 (h.imp fun k h => ⟨h.1, by ext g; simpa using h.2 g⟩), fun _ => rfl⟩

theorem lift_alg {f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c'} (hf : b.IsTo f) (n : ℕ) (s : WeightIwasawaAlgebra D c) :
    f (liftLevelToIwasawa D c (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s)) = ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc b.le) s := by
  rw [ArtinGaloisProofs.f7_74.liftS_algebraMap₂, ArtinGaloisProofs.f7_74.iwasawa_of_one_liftD_one, mul_one]
  exact RingHom.congr_fun hf.1 s

theorem proj_zero {A A' G : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G] (f : A →+* A')
    (U : OpenSubgroup G) (z : ArtinSoluble.Iwasawa A G) (h : ArtinSoluble.Iwasawa.proj U z = 0) :
    ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.mapCoeff G f z) = 0 := by rw [ArtinSoluble.Iwasawa.proj_mapCoeff, h, map_zero]

theorem extends_weight_comp {χ : Arith D} (x : WeightIwasawaAlgebra D b.c' →+* Ql J.p) (xO : ∀ o : b.c'.O, x (algebraMap b.c'.O _ o) = o)
    (fo : ∀ g, IsOfFinOrder (x (ArtinSoluble.Iwasawa.of b.c'.O g))) (hμ : ∀ g, x (ArtinSoluble.Iwasawa.of b.c'.O g) = χ.μ g) :
    IsIwasawaCharacterExtension χ (x.comp (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (Coef.inc b.le))) := by
  refine ⟨fun o => (congrArg x (ArtinSoluble.Iwasawa.mapCoeff_algebraMap ..)).trans (xO _),
    fun g => (congrArg x (ArtinSoluble.Iwasawa.mapCoeff_of ..)).trans (hμ g), fun k => ?_⟩
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.IwasawaFiniteOrderFactorization.exists_factor (p := J.p) x fo
  refine ⟨U, fun z hz => ?_⟩
  rw [RingHom.comp_apply, hU x (fun _ => rfl) _ (proj_zero (Coef.inc b.le) U z hz),
    norm_zero]
  positivity

theorem exists_finiteOrder_weight_eval (api : WeightRingProperties) {n : ℕ} {f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c'} (hf : b.IsTo f)
    (lev : ∀ e : Fin D.r → ℤ_[J.p], b.δ (Multiplicative.ofAdd ((J.p : ℤ_[J.p]) ^ n • e)) = 1) (x : WeightIwasawaAlgebra D b.c' →+* Ql J.p)
    (xO : ∀ o : b.c'.O, x (algebraMap b.c'.O _ o) = o) (fo : ∃ k, 0 < k ∧ ∀ g : WeightGroup D, x (ArtinSoluble.Iwasawa.of b.c'.O g) ^ k = 1)
    (u : LevelWeightDiamondAlgebra D c n →+* Ql J.p) (hu : ∀ s, u s = x (f (liftLevelToIwasawa D c s))) :
    ∃ χ : Arith D, χ.Lev n ∧ IsOfFinOrder χ.μ ∧ EvS χ n u := by
  obtain ⟨μ, fμ, hμ⟩ := exists_char (x.toMonoidHom.comp (ArtinSoluble.Iwasawa.of b.c'.O)) fo
  obtain ⟨χ, rfl, hδ, -⟩ := (api J D c).2.2.2.1 μ _ fμ (fin_comp b.fin (Units.map (Oof J b.c'.Ep).subtype.toMonoidHom))
  refine ⟨χ, fun e => ?_, fμ, ?_, fun d => ?_⟩
  · rw [hδ, MonoidHom.comp_apply, lev, MonoidHom.map_one]
  · have : u.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) = x.comp (ArtinSoluble.Iwasawa.mapCoeff (WeightGroup D) (Coef.inc b.le)) :=
      RingHom.ext fun s => (hu _).trans (congrArg x (lift_alg hf n s))
    rw [this]
    exact extends_weight_comp x xO (fun g => isOfFinOrder_iff_pow_eq_one.2 (fo.imp fun k h => ⟨h.1, h.2 g⟩)) hμ
  · rw [hu, ArtinGaloisProofs.f7_74.liftS_of, hf.2, xO, hδ]; rfl

theorem forms (f64 : SimplePointIdealCorollary) (f71 : FormsAreSimplePoints) (api : WeightRingProperties) {H : Type} {C : Cx D c H} (h0 : C.FamilyComplexHypotheses) {n : ℕ}
    (Z : ArtinGalois.Fam.Over b (AbstractLevelHeckeAlgebra D c n)) (hZ : IsHida C.loci n Z) : ∃ a : Z.Z, a ≠ 0 ∧ ∀ y : Z.Z →+* Ql J.p, y a ≠ 0 →
      (∀ o : b.c'.O, y (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z (algebraMap b.c'.O _ o)) = o) →
      (∃ k, 0 < k ∧ ∀ g : WeightGroup D, y (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z (ArtinSoluble.Iwasawa.of b.c'.O g)) ^ k = 1) →
      ∃ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ), IsOfFinOrder χ.μ ∧ IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ (y.comp Z.ρ) := by
  obtain ⟨f, hf, -⟩ := (api J D c).2.2.2.2.2.1 b
  obtain ⟨hn, lev, hρ, good⟩ := hZ
  obtain ⟨a, a0, ha⟩ := good_open f64 h0 (ArtinGaloisProofs.HidaGeneralisedEigenvectors.bN b lev f hn hf) (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) (Z.ρ.comp (prT D c n))
    (fun x => (congrArg (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) (ArtinGaloisProofs.HidaGeneralisedEigenvectors.sN_eq_liftS b lev f hf (x n))).trans (hρ f hf (x n)).symm) good
  refine ⟨a, a0, fun y ya yO fo => ?_⟩
  obtain ⟨χ, l, fμ, ev⟩ := exists_finiteOrder_weight_eval api hf lev (y.comp (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z)) yO fo
    ((y.comp Z.ρ).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) fun s => congrArg y (hρ f hf s)
  obtain ⟨φ, h1, h2, -, h3⟩ := (f71 J D c H C h0).2 n χ (y.comp Z.ρ) hn l fμ ev (ha _ y ya)
  exact ⟨χ, φ, fμ, h1, h2, h3⟩

end ArtinSoluble.X.ZV.Hida
