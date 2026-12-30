import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.AbstractFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra

def SgS {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M) : Set (xO p hM) :=
  {x | ∀ k : Fin (M + 1), MvPolynomial.pderiv k (dwF M (1 : p.O) (tO p)) ∈ ((iO p hM).base x).asHomogeneousIdeal}

def DworkMorseCharts : Prop := ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (M : ℕ) (hM : 1 ≤ M), Even M → t0 ^ (M + 1) = 1 →
  ∀ x ∈ SgS p hM, ∃ (W : SmallScheme₂) (_ : IsQuasiCompactSeparated W) (e : W ⟶ xO p hM) (_ : Etale e) (w : W)
    (φ : W ⟶ Sp (affineQuadricFamilyRing p.O (M / 2) (tO p - thO p t0))) (_ : Etale φ),
    e.base ⁻¹' SgS p hM = {w} ∧ e.base w = x ∧
      φ.base ⁻¹' (puncturedQuadricFamily p.O (M / 2) (tO p - thO p t0) : Set (Sp (affineQuadricFamilyRing p.O (M / 2) (tO p - thO p t0))))ᶜ = {w}

def DworkCoreReduction : Prop := AbstractPicardLefschetz → NodeLocalStep → DoublePointLocalCohomology → DworkMorseCharts → PointwiseFixedSubspaceExists

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

def DworkLocalInertiaTrivial : Prop := ∀ (l : ℕ) [Fact l.Prime] (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (M : ℕ) (hM : 1 ≤ M), Even M → ¬ l ∣ M + 1 →
  t0 ^ (M + 1) = 1 → ∀ (g : DworkFamily.GK) (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O), MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
  ∀ α : xO p hM ⟶ xO p hM, ActsByPermSubstitution (iO p hM) (iO p hM) (thG p g hg).toRingHom (up (M := M) (1 : p.O)) 1 α →
  ∀ x ∈ SgS p hM, ∀ (U V : (xO p hM).Opens) (hUV : U ≤ V), (U : Set (xO p hM)) = (SgS p hM)ᶜ →
    (V : Set (xO p hM)) = (SgS p hM \ {x})ᶜ → ∀ (αU : U.toScheme ⟶ U.toScheme), αU ≫ U.ι = U.ι ≫ α →
    ∀ (k : ℕ) (Λ : Type) [CommRing Λ] [Coef Λ l k] (a : EtaleHypercohomology (done Λ U.toScheme) ((M - 1 : ℕ) : ℤ)),
      ∃ b : EtaleHypercohomology (done Λ V.toScheme) ((M - 1 : ℕ) : ℤ),
        puL Λ αU ((M - 1 : ℕ) : ℤ) a - a = puL Λ ((xO p hM).homOfLE hUV) ((M - 1 : ℕ) : ℤ) b

def DworkUnipotentCoreReduction : Prop := AbstractPicardLefschetzUnipotent → NodeLocalStep → DoublePointLocalCohomology → DworkMorseCharts → DworkLocalInertiaTrivial → VanishingSubspaceUnipotent

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

def qAut {O : Type} [CommRing O] (m : ℕ) (π : O) (θ : O ≃+* O) (hθ : θ π = π) : affineQuadricFamilyRing O m π →+* affineQuadricFamilyRing O m π :=
  Ideal.quotientMap _ (MvPolynomial.map (θ : O →+* O)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have e : MvPolynomial.map (θ : O →+* O) (∑ i, (MvPolynomial.X i : MvPolynomial (Fin (2 * m)) O) ^ 2 -
        MvPolynomial.C π) = ∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π := by
      simp [map_sub, map_sum, map_pow, MvPolynomial.map_X, MvPolynomial.map_C, RingEquiv.coe_toRingHom, hθ]
    rw [e]
    exact Ideal.subset_span rfl)

def DoublePointInertiaTrivial : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (θ : O ≃+* O) (hθ : θ π = π), (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) →
  ∀ (W : SmallScheme₂) [IsQuasiCompactSeparated W] (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ] (w : W),
    φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w} →
  ∀ (αW : W ⟶ W), αW ≫ φ = φ ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
  ∀ (W' : W.Opens), (W' : Set W) = {w}ᶜ → ∀ (αW' : W'.toScheme ⟶ W'.toScheme), αW' ≫ W'.ι = W'.ι ≫ αW →
  ∀ a : EtaleHypercohomology (done Λ W'.toScheme) ((2 * m - 1 : ℕ) : ℤ), ∃ b : EtaleHypercohomology (done Λ W) ((2 * m - 1 : ℕ) : ℤ),
    puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) a - a = puL Λ W'.ι ((2 * m - 1 : ℕ) : ℤ) b

def LocalCokernelEtaleExcision : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (U X U' W : SmallScheme₂) [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated W] (ι : U ⟶ X)
  [IsOpenImmersion ι] (ι' : U' ⟶ W) [IsOpenImmersion ι'] (e : W ⟶ X) [Etale e] (e' : U' ⟶ U),
  IsPullback e' ι' ι e → ∀ (x : X) (w : W), (Set.range ι)ᶜ = {x} → e.base ⁻¹' {x} = {w} →
    IsSepClosed (X.residueField x) → ∀ (i : ℤ) (a : EtaleHypercohomology (done Λ U) i),
      (∃ b' : EtaleHypercohomology (done Λ W) i, puL Λ ι' i b' = puL Λ e' i a) → ∃ b : EtaleHypercohomology (done Λ X) i, puL Λ ι i b = a

def DworkEquivariantMorseCharts : Prop := ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (M : ℕ) (hM : 1 ≤ M), Even M → t0 ^ (M + 1) = 1 →
  ∀ x ∈ SgS p hM, ∃ (W : SmallScheme₂) (_ : IsQuasiCompactSeparated W) (e : W ⟶ xO p hM) (_ : Etale e) (w : W)
    (φ : W ⟶ Sp (affineQuadricFamilyRing p.O (M / 2) (tO p - thO p t0))) (_ : Etale φ),
    e.base ⁻¹' SgS p hM = {w} ∧ e.base w = x ∧
      φ.base ⁻¹' (puncturedQuadricFamily p.O (M / 2) (tO p - thO p t0) : Set (Sp (affineQuadricFamilyRing p.O (M / 2) (tO p - thO p t0))))ᶜ = {w} ∧
    ∀ (g : DworkFamily.GK) (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O), MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
      ∀ (hθ : (thG p g hg) (tO p - thO p t0) = tO p - thO p t0),
      ∀ α : xO p hM ⟶ xO p hM, ActsByPermSubstitution (iO p hM) (iO p hM) (thG p g hg).toRingHom (up (M := M) (1 : p.O)) 1 α →
        ∃ αW : W ⟶ W, αW ≫ e = e ≫ α ∧
          αW ≫ φ = φ ≫ Spec.map (CommRingCat.ofHom (qAut (M / 2) (tO p - thO p t0) (thG p g hg) hθ))

def DworkLocalInertiaReduction : Prop := DoublePointInertiaTrivial → LocalCokernelEtaleExcision → DworkEquivariantMorseCharts → DworkLocalInertiaTrivial

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

def DoublePointCohomologyAt (l : ℕ) : Prop := ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
    let A := MvPolynomial (Fin (2 * m)) O ⧸ Ideal.span {∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π}
    let U : (Sp A).Opens := ⨆ i, (Sp A).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A)).inv
      (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    ∃ c : LocalCohomology₂ Λ U.ι (2 * m : ℤ), Submodule.span Λ {c} = ⊤

def DoublePointInertiaTrivialAt (l : ℕ) : Prop := ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (θ : O ≃+* O) (hθ : θ π = π), (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) →
  ∀ (W : SmallScheme₂) [IsQuasiCompactSeparated W] (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ] (w : W),
    φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w} →
  ∀ (αW : W ⟶ W), αW ≫ φ = φ ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
  ∀ (W' : W.Opens), (W' : Set W) = {w}ᶜ → ∀ (αW' : W'.toScheme ⟶ W'.toScheme), αW' ≫ W'.ι = W'.ι ≫ αW →
  ∀ a : EtaleHypercohomology (done Λ W'.toScheme) ((2 * m - 1 : ℕ) : ℤ), ∃ b : EtaleHypercohomology (done Λ W) ((2 * m - 1 : ℕ) : ℤ),
    puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) a - a = puL Λ W'.ι ((2 * m - 1 : ℕ) : ℤ) b

def NodeLocalStepAt (l : ℕ) : Prop := ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (Y : SmallScheme₂) [IsQuasiCompactSeparated Y] (U : Y.Opens) (y : Y), (U : Set Y)ᶜ = {y} → IsSepClosed (Y.residueField y) →
  ∀ (W : SmallScheme₂) [IsQuasiCompactSeparated W] (e : W ⟶ Y) [Etale e] (w : W), e.base ⁻¹' {y} = {w} →
  ∀ (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ], φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w} →
    ∃ c : EtaleHypercohomology (done Λ U.toScheme) ((2 * m - 1 : ℕ) : ℤ), ∀ a : EtaleHypercohomology (done Λ U.toScheme) ((2 * m - 1 : ℕ) : ℤ),
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ Y) ((2 * m - 1 : ℕ) : ℤ)), a = lam • c + puL Λ U.ι ((2 * m - 1 : ℕ) : ℤ) b

def DworkLocalInertiaTrivialAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (M : ℕ) (hM : 1 ≤ M), Even M → ¬ l ∣ M + 1 →
  t0 ^ (M + 1) = 1 → ∀ (g : DworkFamily.GK) (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O), MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
  ∀ α : xO p hM ⟶ xO p hM, ActsByPermSubstitution (iO p hM) (iO p hM) (thG p g hg).toRingHom (up (M := M) (1 : p.O)) 1 α →
  ∀ x ∈ SgS p hM, ∀ (U V : (xO p hM).Opens) (hUV : U ≤ V), (U : Set (xO p hM)) = (SgS p hM)ᶜ →
    (V : Set (xO p hM)) = (SgS p hM \ {x})ᶜ → ∀ (αU : U.toScheme ⟶ U.toScheme), αU ≫ U.ι = U.ι ≫ α →
    ∀ (k : ℕ) (Λ : Type) [CommRing Λ] [Coef Λ l k] (a : EtaleHypercohomology (done Λ U.toScheme) ((M - 1 : ℕ) : ℤ)),
      ∃ b : EtaleHypercohomology (done Λ V.toScheme) ((M - 1 : ℕ) : ℤ),
        puL Λ αU ((M - 1 : ℕ) : ℤ) a - a = puL Λ ((xO p hM).homOfLE hUV) ((M - 1 : ℕ) : ℤ) b

def DworkCoreAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ∃ W : Submodule (Ql l) (V l (xK hM) (M - 1)), (∀ w ∈ W, pb l (aG hM g) (M - 1) w = w) ∧
      Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) ≤
        Module.finrank (Ql l) ↥(W ⊓ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) + 1

def DworkUnipotentCoreAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ∃ W : Submodule (Ql l) (V l (xK hM) (M - 1)), (∀ w ∈ W, pb l (aG hM g) (M - 1) w = w) ∧
      Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) ≤
        Module.finrank (Ql l) ↥(W ⊓ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) + 1 ∧
      ∀ v ∈ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1), pb l (aG hM g) (M - 1) v - v ∈ W

def DworkPicardLefschetzAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt → ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1).rank ≤ 1

def DworkPicardLefschetzUnipotentAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1).rank ≤ 1 ∧ ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1) ^ 2 = 0

def FamilyPicardLefschetzAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l), ∃ J : DworkFamily.Jac l j,
  ∀ N n u : ℕ, DworkFamily.IsDworkParameterAnyRank N n u → ¬ l ∣ N → ∃ F : DworkFamily.Fam N n u l j J, PLr N n l F.rhob

def FamilyUnipotentAt (l : ℕ) [Fact l.Prime] : Prop := ∀ (j : Qb →+* Ql l), ∃ J : DworkFamily.Jac l j,
  ∀ N n u : ℕ, DworkFamily.IsDworkParameterAnyRank N n u → ¬ l ∣ N → ∃ F : DworkFamily.Fam N n u l j J, PicardLefschetzUnipotent₂ N n l F.rhob

def FamilyPicardLefschetzOdd : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → FamilyPicardLefschetzAt l
def FamilyUnipotentOdd : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → FamilyUnipotentAt l
def DoublePointCohomologyOdd : Prop := ∀ l : ℕ, l ≠ 2 → DoublePointCohomologyAt l
def DoublePointInertiaTrivialOdd : Prop := ∀ l : ℕ, l ≠ 2 → DoublePointInertiaTrivialAt l

def PrimewiseReductions : Prop :=
  (∀ l : ℕ, LocalCohomologyEtaleExcision → DoublePointCohomologyAt l → NodeLocalStepAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], DoublePointInertiaTrivialAt l → LocalCokernelEtaleExcision → DworkEquivariantMorseCharts → DworkLocalInertiaTrivialAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], AbstractPicardLefschetz → NodeLocalStepAt l → DworkMorseCharts → DworkCoreAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], AbstractPicardLefschetzUnipotent → NodeLocalStepAt l → DworkMorseCharts → DworkLocalInertiaTrivialAt l → DworkUnipotentCoreAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], DworkCoreAt l → DworkPicardLefschetzAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], DworkUnipotentCoreAt l → DworkPicardLefschetzUnipotentAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], ReductionRankSubOneLe → DworkPicardLefschetzAt l → FamilyPicardLefschetzAt l) ∧
  (∀ (l : ℕ) [Fact l.Prime], ReductionRankSubOneLe → DworkPicardLefschetzUnipotentAt l → FamilyUnipotentAt l)

theorem familyPicardLefschetzOdd_of_familyUnipotentOdd (h : FamilyUnipotentOdd) : FamilyPicardLefschetzOdd := fun l _ hl j => by
  obtain ⟨J, hJ⟩ := h l hl j
  exact ⟨J, fun N n u hP hN => (hJ N n u hP hN).elim fun F hF => ⟨F, hF.picardLefschetz_residual_of_unipotent⟩⟩

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

section gen
variable {R : Type} [CommRing R] {M : ℕ}

theorem eval_homog {B : Type} [CommRing B] (φ : R →+* B) {p : MvPolynomial (Fin (M + 1)) R} {d : ℕ}
    (hp : p.IsHomogeneous d) (a : Fin (M + 1) → B) (u : B) :
    eval₂Hom φ (fun l => u * a l) p = u ^ d * eval₂Hom φ a p := by
  simp only [coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ i, e i = d := by
    have := hp (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

open HomogeneousLocalization in
theorem elem_eq {p : MvPolynomial (Fin (M + 1)) R} {d : ℕ} (hp : p ∈ HomogeneousGrading₂ R M d) (i : Fin (M + 1)) :
    Away.isLocalizationElem (ProjSpace.X_mem_one R M i) hp =
      eval₂Hom (algebraMap R (Away (HomogeneousGrading₂ R M) (X i))) (ProjSpace.ratio R M i) p := by
  apply HomogeneousLocalization.val_injective
  let L := algebraMap (MvPolynomial (Fin (M + 1)) R) (Localization.Away (X i : MvPolynomial (Fin (M + 1)) R))
  let V := algebraMap (Away (HomogeneousGrading₂ R M) (X i)) (Localization.Away (X i : MvPolynomial (Fin (M + 1)) R))
  let u : Localization.Away (X i : MvPolynomial (Fin (M + 1)) R) := Localization.mk 1 ⟨X i, 1, by simp⟩
  have hv : ∀ y, y.val = V y := fun y => rfl
  have e1 : ∀ l, V (ProjSpace.ratio R M i l) = u * L (X l) := fun l => by
    rw [← hv, ProjSpace.ratio, Away.val_mk, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
    simp
  have e2 : V.comp (algebraMap R _) = L.comp C := by
    ext r
    change V (algebraMap R _ r) = L (C r)
    rfl
  have e3 : eval₂Hom (L.comp C) (fun l => L (X l)) p = L p := by
    have : eval₂Hom (L.comp C) (fun l => L (X l)) = L := by
      ext <;> simp
    exact DFunLike.congr_fun this p
  have e4 : V (eval₂Hom (algebraMap R (Away (HomogeneousGrading₂ R M) (X i))) (ProjSpace.ratio R M i) p) =
      eval₂Hom (V.comp (algebraMap R _)) (fun l => V (ProjSpace.ratio R M i l)) p := by
    simpa using MvPolynomial.map_eval₂Hom (algebraMap R (Away (HomogeneousGrading₂ R M) (X i))) (ProjSpace.ratio R M i) V p
  rw [hv (eval₂Hom _ _ p), e4, e2, funext e1, eval_homog _ hp, e3, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul]
  simp
  rfl

open HomogeneousLocalization in
theorem mem_iff {B : CommRingCat.{0}} {f : Spec B ⟶ Proj (HomogeneousGrading₂ R M)} {a : Fin (M + 1) → B} {φ : .of R ⟶ B}
    (hc : IsHomogeneousCoords f a) (he : f ≫ ProjSpace.π R M = Spec.map φ) {p : MvPolynomial (Fin (M + 1)) R} {d : ℕ} (hd : 0 < d)
    (hp : p.IsHomogeneous d) (z : Spec B) :
    p ∈ (f z).asHomogeneousIdeal ↔ eval₂Hom φ.hom a p ∈ z.asIdeal := by
  obtain ⟨i, ψ, rfl, hi, ei⟩ := hc
  have hpd : p ∈ HomogeneousGrading₂ R M d := hp
  rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp] at he
  have hR := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) r
  have e1 : ψ (eval₂Hom (algebraMap R _) (ProjSpace.ratio R M i) p) * a i ^ d = eval₂Hom φ.hom a p := by
    have : φ.hom = ψ.comp (algebraMap R _) := RingHom.ext fun r => (hR r).symm
    rw [mul_comm, map_eval₂Hom, this, ← eval_homog _ hp]
    exact congrArg (eval₂Hom _ · p) (funext fun l => by rw [mul_comm]; exact ei l)
  have h1 : (Spec.map (CommRingCat.ofHom ψ) ≫ ch R M i) z ∈ Proj.basicOpen (HomogeneousGrading₂ R M) p ↔
      (Spec.map (CommRingCat.ofHom ψ) z) ∈ PrimeSpectrum.basicOpen (Away.isLocalizationElem (ProjSpace.X_mem_one R M i) hpd) := by
    rw [← Proj.awayι_preimage_basicOpen (HomogeneousGrading₂ R M) (ProjSpace.X_mem_one R M i) one_pos hpd hd, Scheme.Hom.comp_apply]
    rfl
  rw [← not_iff_not]
  refine (Proj.mem_basicOpen _ _ _).symm.trans (h1.trans ?_)
  rw [elem_eq hpd i, ← e1, mul_comm]
  have h2 : (Spec.map (CommRingCat.ofHom ψ) z) ∈ PrimeSpectrum.basicOpen (eval₂Hom (algebraMap R (Away (HomogeneousGrading₂ R M) (X i)))
      (ProjSpace.ratio R M i) p) ↔ ψ (eval₂Hom (algebraMap R _) (ProjSpace.ratio R M i) p) ∉ z.asIdeal := Iff.rfl
  rw [h2, Ideal.unit_mul_mem_iff_mem _ (hi.pow d)]

theorem mem_fld {B : Type} [Field B] {f : Spec (.of B) ⟶ Proj (HomogeneousGrading₂ R M)} {a : Fin (M + 1) → B} {φ : R →+* B}
    (hc : IsHomogeneousCoords f a) (he : f ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom φ)) {p : MvPolynomial (Fin (M + 1)) R}
    {d : ℕ} (hd : 0 < d) (hp : p.IsHomogeneous d) (z : Spec (.of B)) :
    p ∈ (f z).asHomogeneousIdeal ↔ eval₂Hom φ a p = 0 := by
  rw [mem_iff hc he hd hp z]
  have : z.asIdeal = ⊥ := @Ideal.eq_bot_of_prime B _ z.asIdeal z.isPrime
  rw [this, Ideal.mem_bot]
  rfl

theorem associatedPoint₂ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) (x : X) :
    ∃ (B : Type) (_ : Field B) (g : Spec (.of B) ⟶ X) (a : Fin (M + 1) → B) (φ : R →+* B) (z : Spec (.of B)),
      IsHomogeneousCoords (g ≫ i) a ∧ g ≫ i ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom φ) ∧ g z = x := by
  obtain ⟨a, ha⟩ := co_field (K := X.residueField x) (X.fromSpecResidueField x ≫ i)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ i ≫ ProjSpace.π R M)
  exact ⟨X.residueField x, inferInstance, X.fromSpecResidueField x, a, φ.hom, IsLocalRing.closedPoint _, ha, hφ.symm,
    Scheme.fromSpecResidueField_apply _ _⟩

theorem dworkPolynomial_isHomogeneous (c τ : R) : (dwF M c τ).IsHomogeneous (M + 1) := by
  unfold dwF
  refine IsHomogeneous.sub (IsHomogeneous.sum _ _ _ fun k _ => (isHomogeneous_X_pow k (M + 1)).C_mul _) ?_
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (M + 1))) (fun k => (X k : MvPolynomial (Fin (M + 1)) R))
    (fun _ => 1) fun k _ => isHomogeneous_X R k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  exact this.C_mul _

theorem pderiv_dworkPolynomial_isHomogeneous (c τ : R) (k : Fin (M + 1)) : (pderiv k (dwF M c τ)).IsHomogeneous M :=
  (dworkPolynomial_isHomogeneous c τ).pderiv

theorem eval_mul_pderiv_dworkPolynomial {B : Type} [CommRing B] (φ : R →+* B) (a : Fin (M + 1) → B) (c τ : R) (k : Fin (M + 1)) :
    a k * eval₂Hom φ a (pderiv k (dwF M c τ)) = ((M + 1 : ℕ) : B) * (φ (if k = 0 then c else 1) * a k ^ (M + 1)) -
      ((M + 1 : ℕ) : B) * φ τ * ∏ l, a l := by
  have := congrArg (eval₂Hom φ a) (DworkJacobianCriterionAnyRank.X_mul_pderiv_dworkForm₃ M c τ k)
  simpa only [map_sub, map_mul, map_pow, map_prod, map_natCast, eval₂Hom_C, eval₂Hom_X'] using this
end gen
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

def Good (t0 : Qb) (M : ℕ) (ζ : Fin (M + 1) → Qb) : Prop := (∀ k, ζ k ^ (M + 1) = 1) ∧ t0 * ∏ k, ζ k = 1

theorem good_fin (t0 : Qb) (M : ℕ) : {ζ | Good t0 M ζ}.Finite := by
  have h1 : {z : Qb | z ^ (M + 1) = 1}.Finite := by
    classical
    refine (Polynomial.nthRoots (M + 1) (1 : Qb)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (Nat.succ_pos M)] using hz
  exact (Set.Finite.pi' fun _ => h1).subset fun ζ hζ k => hζ.1 k

theorem root_in {B : Type} [Field B] (ρ : Qb →+* B) (N : ℕ) (hN : 0 < N) (u : B) (h : u ^ N = 1) : ∃ z, ρ z = u := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  obtain ⟨i, -, hi⟩ := (hω.map_of_injective ρ.injective).eq_pow_of_pow_eq_one h
  exact ⟨ω ^ i, by rw [map_pow, hi]⟩

variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem ne_zero_of_good {ζ} (hg : Good t0 M ζ) (k) : ζ k ≠ 0 := fun e => by
  have := hg.1 k
  rw [e, zero_pow (Nat.succ_ne_zero M)] at this
  exact zero_ne_one this

theorem F_good {ζ} (hg : Good t0 M ζ) : eval₂Hom (piO p) ζ (dwF M (1 : p.O) (tO p)) = 0 := by
  rw [eval_dworkForm₂, map_one, residueMap_parameter, mul_assoc, hg.2, Finset.sum_congr rfl fun k _ => by rw [hg.1 k]]
  simp

include hM in
theorem exists_point_with_coordinates {ζ} (hg : Good t0 M ζ) : ∃ z : Sp Qb ⟶ xO p hM, IsHomogeneousCoords (z ≫ iO p hM) ζ ∧
    z ≫ iO p hM ≫ ProjSpace.π p.O M = specMapOfRingHom₂ (piO p) := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of Qb) (R := p.O) (specMapOfRingHom₂ (piO p)) ζ 0 (isUnit_iff_ne_zero.2 (ne_zero_of_good hg 0))
  obtain ⟨z, rfl⟩ := ((hO p hM).2 _ f ζ (CommRingCat.ofHom (piO p)) ⟨0, hf⟩ ef).2 (F_good p hg)
  exact ⟨z, ⟨0, hf⟩, by simpa using ef⟩

def dworkNodePoint {ζ} (hg : Good t0 M ζ) : Sp Qb ⟶ xO p hM := (exists_point_with_coordinates p hM hg).choose
theorem dworkNodePoint_coordinates {ζ} (hg : Good t0 M ζ) : IsHomogeneousCoords (dworkNodePoint p hM hg ≫ iO p hM) ζ := (exists_point_with_coordinates p hM hg).choose_spec.1
theorem nodePoint_comp_structureMap {ζ} (hg : Good t0 M ζ) : dworkNodePoint p hM hg ≫ iO p hM ≫ ProjSpace.π p.O M = specMapOfRingHom₂ (piO p) :=
  (exists_point_with_coordinates p hM hg).choose_spec.2
def pp {ζ} (hg : Good t0 M ζ) : xO p hM := dworkNodePoint p hM hg (IsLocalRing.closedPoint Qb)

theorem tt_pow (N : ℕ) (hN : 0 < N) : DworkFamily.tt ^ N ≠ 1 := fun e => by
  have h : (Polynomial.X ^ N : Polynomial Qb) = 1 := PlaceValuationTraitAnyRank.alg_inj (K := Qb) (by
    rw [map_pow, map_one]; exact e)
  have := congrArg Polynomial.natDegree h
  simp at this
  omega

theorem fac {B : Type} [Field B] (φ : p.O →+* B) {y : p.O} (h0 : y ≠ 0) (hy : φ y = 0) :
    ∃ ρ : Qb →+* B, ρ.comp (piO p) = φ := by
  have := trO p
  have hk : RingHom.ker φ = IsLocalRing.maximalIdeal p.O := by
    rcases Trait.two (O := p.O) (K := DworkFamily.Kb) (RingHom.ker φ) (RingHom.ker_isPrime φ) with e | e
    · exact absurd ((RingHom.mem_ker).2 hy |> e.le) (by simpa using h0)
    · exact e
  let ρ₀ : IsLocalRing.ResidueField p.O →+* B := Ideal.Quotient.lift _ φ fun a ha => (RingHom.mem_ker).1 (hk ▸ ha)
  refine ⟨ρ₀.comp ((eO p).symm : Qb →+* IsLocalRing.ResidueField p.O), RingHom.ext fun z => ?_⟩
  change ρ₀ ((eO p).symm (eO p (IsLocalRing.residue p.O z))) = φ z
  rw [RingEquiv.symm_apply_apply]
  rfl

include hM in
theorem exists_eq_pp_of_singular (x : xO p hM) (hx : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) : ∃ (ζ : Fin (M + 1) → Qb) (hg : Good t0 M ζ), x = pp p hM hg := by
  obtain ⟨B, _, g, a, φ, z, hc, he, rfl⟩ := associatedPoint₂ (iO p hM) x
  have hdeg : 0 < M := hM
  have h0 : ∀ k, eval₂Hom φ a (pderiv k (dwF M (1 : p.O) (tO p))) = 0 := fun k =>
    (mem_fld hc (by simpa using he) hdeg (pderiv_dworkPolynomial_isHomogeneous _ _ k) z).1 (by simpa [Scheme.Hom.comp_apply] using hx k)
  have hN : ((M + 1 : ℕ) : B) ≠ 0 := by
    have := (nat_unit p (M + 1) (Nat.succ_ne_zero M)).map φ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨P, hP⟩ : ∃ P, P = ∏ l, a l := ⟨_, rfl⟩
  have h1 : ∀ k, a k ^ (M + 1) = φ (tO p) * P := fun k => by
    have := eval_mul_pderiv_dworkPolynomial φ a 1 (tO p) k
    rw [h0 k, mul_zero, ← hP] at this
    simp only [ite_self, map_one, one_mul] at this
    exact mul_left_cancel₀ hN (by linear_combination -this)
  obtain ⟨i, hi⟩ := hc.unit
  have hi0 : a i ≠ 0 := hi.ne_zero
  have hP0 : P ≠ 0 := fun e => by
    have := h1 i
    rw [e, mul_zero] at this
    exact hi0 (pow_eq_zero_iff (Nat.succ_ne_zero M) |>.1 this)
  have ha0 : ∀ k, a k ≠ 0 := fun k => by
    rw [hP] at hP0
    exact Finset.prod_ne_zero_iff.1 hP0 k (Finset.mem_univ k)
  have hτ : φ (tO p) ^ (M + 1) = 1 := by
    have e1 : P ^ (M + 1) = (φ (tO p) * P) ^ (M + 1) := by
      rw [hP, ← Finset.prod_pow, ← hP, Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [mul_pow] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hP0) (by rw [one_mul]; exact e1.symm)
  obtain ⟨ρ, hρ⟩ := fac p φ (y := tO p ^ (M + 1) - 1) (fun e => tt_pow (M + 1) (Nat.succ_pos M)
      (sub_eq_zero.1 (congrArg Subtype.val e))) (by rw [map_sub, map_pow, hτ, map_one, sub_self])
  have hρt : ρ t0 = φ (tO p) := by rw [← hρ, RingHom.comp_apply, residueMap_parameter]
  have hr : ∀ k, ∃ w, ρ w = a k / a 0 := fun k => root_in ρ (M + 1) (Nat.succ_pos M) _ (by
    rw [div_pow, h1 k, h1 0]
    exact div_self (by rw [← h1 0]; exact pow_ne_zero _ (ha0 0)))
  choose ζ hζ using hr
  have hg : Good t0 M ζ := by
    refine ⟨fun k => ρ.injective ?_, ρ.injective ?_⟩
    · rw [map_pow, hζ, div_pow, h1 k, h1 0, map_one]
      exact div_self (by rw [← h1 0]; exact pow_ne_zero _ (ha0 0))
    · rw [map_mul, map_prod, Finset.prod_congr rfl fun k _ => hζ k, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← hP, h1 0, hρt, map_one]
      have : φ (tO p) ≠ 0 := fun e => by simp [e] at hτ
      field_simp
  refine ⟨ζ, hg, ?_⟩
  have e : g = Spec.map (CommRingCat.ofHom ρ) ≫ dworkNodePoint p hM hg := by
    have := (hO p hM).1
    rw [← cancel_mono (iO p hM)]
    refine IsHomogeneousCoords.uniq (a := fun k => ρ (ζ k)) ?_ ?_ ?_
    · have := hc.scale (u := (a 0)⁻¹) (isUnit_iff_ne_zero.2 (inv_ne_zero (ha0 0)))
      convert this using 2 with k
      rw [hζ]; field_simp
    · have := (dworkNodePoint_coordinates p hM hg).nat (CommRingCat.ofHom ρ)
      simpa using this
    · simp only [Category.assoc]
      rw [he, nodePoint_comp_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hρ]
  rw [e, Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkLocalInertiaAction

theorem isAlgClosed_residueField_of_section {X : Scheme.{0}} (h : X ⟶ Sp Qb) (z : Sp Qb ⟶ X) (hz : z ≫ h = 𝟙 _) :
    IsAlgClosed (X.residueField (z (IsLocalRing.closedPoint Qb))) := by
  have hd := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Qb X z
  set d := X.descResidueField (Scheme.stalkClosedPointTo z) with hdd
  obtain ⟨c, hc⟩ := Spec.map_surjective (X.fromSpecResidueField (z (IsLocalRing.closedPoint Qb)) ≫ h)
  have h1 : Spec.map (c ≫ d) = 𝟙 _ := by
    rw [Spec.map_comp, hc, ← Category.assoc, hd, hz]
  have h2 : c ≫ d = 𝟙 _ := Spec.map_injective (h1.trans (Spec.map_id _).symm)
  have h3 : Function.Surjective d.hom := fun y => ⟨c.hom y, by
    have := congrArg (fun f => f.hom y) h2
    simpa using this⟩
  exact IsAlgClosed.of_ringEquiv Qb _ (RingEquiv.ofBijective d.hom ⟨d.hom.injective, h3⟩).symm

theorem isPullback_of_comp_mono₂ {C : Type*} [Category C] {A B P D E : C} {a : A ⟶ B} {b : A ⟶ P} {c : B ⟶ D} {d : P ⟶ D}
    (m : D ⟶ E) [Mono m] (h : IsPullback a b (c ≫ m) (d ≫ m)) : IsPullback a b c d := by
  have w : a ≫ c = b ≫ d := by
    rw [← cancel_mono m]
    simpa using h.w
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => h.lift s.fst s.snd (by simp [s.condition_assoc]))
    (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _) (fun s t h1 h2 => h.hom_ext ?_ ?_)⟩⟩
  · simpa using h1
  · simpa using h2

theorem chart_step (hl : LocalCokernelEtaleExcision) (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] {X W : SmallScheme₂} (α : X ⟶ X)
    (U V : X.Opens) (hUV : U ≤ V) [IsQuasiCompactSeparated V.toScheme] [IsQuasiCompactSeparated W] (αU : U.toScheme ⟶ U.toScheme) (hαU : αU ≫ U.ι = U.ι ≫ α)
    (x : V.toScheme) (hxU : x.1 ∉ U) (hVU : ∀ y, y ∈ V → y ∉ U → y = x.1)
    (e : W ⟶ X) [Etale e] (w : W) (hw : e w = x.1) (hW : e.base ⁻¹' (U : Set X)ᶜ = {w})
    (hsep : IsSepClosed (V.toScheme.residueField x))
    (αW : W ⟶ W) (hαW : αW ≫ e = e ≫ α) (i : ℤ)
    (hloc : ∀ (W' : W.Opens), (W' : Set W) = {w}ᶜ → ∀ αW' : W'.toScheme ⟶ W'.toScheme, αW' ≫ W'.ι = W'.ι ≫ αW →
      ∀ a : EtaleHypercohomology (done Λ W'.toScheme) i, ∃ b : EtaleHypercohomology (done Λ W) i, puL Λ αW' i a - a = puL Λ W'.ι i b)
    (a : EtaleHypercohomology (done Λ U.toScheme) i) :
    ∃ b : EtaleHypercohomology (done Λ V.toScheme) i, puL Λ αU i a - a = puL Λ (X.homOfLE hUV) i b := by
  have hWy : ∀ y : W, y ≠ w → e y ∈ U := fun y hy => by
    by_contra h
    exact hy (Set.mem_singleton_iff.1 (hW ▸ (show y ∈ e.base ⁻¹' (U : Set X)ᶜ from h)))
  have hr : Set.range e.base ⊆ Set.range V.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    by_cases hy : y = w
    · subst hy
      show e y ∈ V
      rw [hw]; exact x.2
    · exact hUV (hWy y hy)
  let eV : W ⟶ V.toScheme := IsOpenImmersion.lift V.ι e hr
  have heV : eV ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  have : Etale (eV ≫ V.ι) := by rw [heV]; infer_instance
  have : Etale eV := Etale.of_comp eV V.ι
  let W' : W.Opens := e ⁻¹ᵁ U
  have hW' : (W' : Set W) = {w}ᶜ := by
    ext y
    have := Set.ext_iff.1 hW y
    simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, Set.mem_singleton_iff] at this ⊢
    exact not_iff_not.1 (by rw [not_not]; exact this.symm.trans Iff.rfl |>.symm)
  let e' : W'.toScheme ⟶ U.toScheme := e ∣_ U
  have hιU : X.homOfLE hUV ≫ V.ι = U.ι := Scheme.homOfLE_ι _ _
  have hpb : IsPullback e' W'.ι (X.homOfLE hUV) eV :=
    isPullback_of_comp_mono₂ V.ι (by rw [hιU, heV]; exact isPullback_morphismRestrict e U)
  have he' : e' ≫ U.ι = W'.ι ≫ e := morphismRestrict_ι e U
  have hr2 : Set.range (W'.ι ≫ αW).base ⊆ Set.range W'.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show e ((W'.ι ≫ αW) y) ∈ U
    have h1 : e ((W'.ι ≫ αW) y) = U.ι (αU (e' y)) := by
      have := congrArg (fun f => f y) (show (W'.ι ≫ αW) ≫ e = e' ≫ αU ≫ U.ι by
        rw [hαU, ← Category.assoc e', he', Category.assoc, Category.assoc, hαW])
      simpa [Scheme.Hom.comp_apply] using this
    rw [h1]
    exact (αU (e' y)).2
  let αW' : W'.toScheme ⟶ W'.toScheme := IsOpenImmersion.lift W'.ι (W'.ι ≫ αW) hr2
  have hαW' : αW' ≫ W'.ι = W'.ι ≫ αW := IsOpenImmersion.lift_fac _ _ _
  have hc : αW' ≫ e' = e' ≫ αU := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, he', hαU, ← Category.assoc e', he',
      ← Category.assoc, hαW', Category.assoc, Category.assoc, hαW]
  obtain ⟨b', hb'⟩ := hloc W' hW' αW' hαW' (puL Λ e' i a)
  have hv : ∀ u : U.toScheme, ((X.homOfLE hUV) u).1 = u.1 := fun u => by
    show V.ι ((X.homOfLE hUV) u) = U.ι u
    rw [← Scheme.Hom.comp_apply, hιU]
  have hv2 : ∀ y : W, (eV y).1 = e y := fun y => by
    show V.ι (eV y) = e y
    rw [← Scheme.Hom.comp_apply, heV]
  obtain ⟨b, hb⟩ := hl Λ l k U.toScheme V.toScheme W'.toScheme W (X.homOfLE hUV) W'.ι eV e' hpb x w
    (by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_singleton_iff, not_exists]
      constructor
      · intro h
        by_contra hne
        have hyU : y.1 ∈ U := by
          by_contra hy
          exact hne (Subtype.ext (hVU y.1 y.2 hy))
        exact h ⟨y.1, hyU⟩ (Subtype.ext (hv _))
      · rintro rfl u hu
        exact hxU (by
          rw [← hu, hv]
          exact u.2))
    (by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hy
        have h1 := hWy y hy
        have h2 : e y = x.1 := by rw [← hv2]; exact congrArg Subtype.val h
        exact hxU (h2 ▸ h1)
      · rintro rfl
        exact Subtype.ext ((hv2 _).trans hw))
    hsep i (puL Λ αU i a - a) ⟨b', by
      rw [map_sub, ← puL_comp, ← hc, puL_comp]
      exact hb'.symm⟩
  exact ⟨b, hb.symm⟩

end DworkFamily.DworkPicardLefschetz.DworkLocalInertiaAction
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

section gen
variable {R : Type} [CommRing R] {M : ℕ}

theorem proj_compact : CompactSpace (Proj (HomogeneousGrading₂ R M)) := by
  refine isCompact_univ_iff.1 ?_
  have : (Set.univ : Set (Proj (HomogeneousGrading₂ R M))) = ⋃ i, Set.range (ch R M i) :=
    (Set.eq_univ_of_forall fun x => by obtain ⟨i, hi⟩ := exists_mem_range_ch (R := R) x; exact Set.mem_iUnion.2 ⟨i, hi⟩).symm
  rw [this]
  exact isCompact_iUnion fun i => isCompact_range (ch R M i).continuous

theorem sep_of {X Y : Scheme.{0}} (i : X ⟶ Y) [IsSeparated i] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from i]; infer_instance⟩

theorem quasiSeparated_of_closedImmersion_proj {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) [IsClosedImmersion i] : IsQuasiCompactSeparated X := by
  have := proj_compact (R := R) (M := M)
  have : CompactSpace X := i.isClosedEmbedding.compactSpace
  exact ⟨this, sep_of i⟩

theorem cpt_basic {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R M)) [IsClosedImmersion i] {f : MvPolynomial (Fin (M + 1)) R}
    {d : ℕ} (hd : 0 < d) (hf : f.IsHomogeneous d) : IsCompact ((i ⁻¹ᵁ Proj.basicOpen (HomogeneousGrading₂ R M) f : X.Opens) : Set X) := by
  have hf' : f ∈ HomogeneousGrading₂ R M d := hf
  have h1 : IsCompact ((Proj.basicOpen (HomogeneousGrading₂ R M) f : (Proj (HomogeneousGrading₂ R M)).Opens) : Set (Proj (HomogeneousGrading₂ R M))) := by
    rw [← Proj.opensRange_awayι (HomogeneousGrading₂ R M) f hf' hd]
    exact isCompact_range (Proj.awayι (HomogeneousGrading₂ R M) f hf' hd).continuous
  exact i.isCompact_preimage h1
end gen

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

include hM in
theorem pp_mem_SgS {ζ} (hg : Good t0 M ζ) : pp p hM hg ∈ DworkFamily.DworkPicardLefschetz.SgS p hM := fun k => by
  have hdeg : 0 < M := hM
  have := (mem_fld (dworkNodePoint_coordinates p hM hg) (by simpa using nodePoint_comp_structureMap p hM hg) hdeg (pderiv_dworkPolynomial_isHomogeneous (1 : p.O) (tO p) k)
    (IsLocalRing.closedPoint Qb)).2 ?_
  · exact this
  · have h := eval_mul_pderiv_dworkPolynomial (piO p) ζ 1 (tO p) k
    simp only [ite_self, map_one, one_mul, hg.1 k, residueMap_parameter] at h
    rw [mul_assoc, hg.2, mul_one, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (ne_zero_of_good hg k)

include hM in
theorem mem_singularSet_iff_exists_eq_pp (x : xO p hM) : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM ↔ ∃ (ζ : Fin (M + 1) → Qb) (hg : Good t0 M ζ), x = pp p hM hg :=
  ⟨exists_eq_pp_of_singular p hM x, by rintro ⟨ζ, hg, rfl⟩; exact pp_mem_SgS p hM hg⟩

theorem singularSet_finite : (DworkFamily.DworkPicardLefschetz.SgS p hM).Finite := by
  have : Finite {ζ // Good t0 M ζ} := (good_fin t0 M).to_subtype
  refine (Set.finite_range fun z : {ζ // Good t0 M ζ} => pp p hM z.2).subset fun x hx => ?_
  obtain ⟨ζ, hg, rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hx
  exact ⟨⟨ζ, hg⟩, rfl⟩

def SmoothLocusOpen : (xO p hM).Opens := ⨆ k, iO p hM ⁻¹ᵁ Proj.basicOpen (HomogeneousGrading₂ p.O M) (pderiv k (dwF M (1 : p.O) (tO p)))

theorem coe_Ub_eq_compl_SgS : ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) = (DworkFamily.DworkPicardLefschetz.SgS p hM)ᶜ := by
  ext x
  simp only [SmoothLocusOpen, Set.mem_compl_iff, DworkFamily.DworkPicardLefschetz.SgS, Set.mem_ofPred_eq, not_forall, SetLike.mem_coe,
    TopologicalSpace.Opens.mem_iSup]
  rfl

def lin (ζ : Fin (M + 1) → Qb) (k : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) p.O :=
  C (thO p (ζ 0)) * X k - C (thO p (ζ k)) * X 0

theorem lin_homog (ζ : Fin (M + 1) → Qb) (k : Fin (M + 1)) : (lin p ζ k).IsHomogeneous 1 :=
  IsHomogeneous.sub ((isHomogeneous_X _ k).C_mul _) ((isHomogeneous_X _ 0).C_mul _)

theorem ev_lin (ζ a : Fin (M + 1) → Qb) (k : Fin (M + 1)) :
    eval₂Hom (piO p) a (lin p ζ k) = ζ 0 * a k - ζ k * a 0 := by
  simp [lin, residueMap_constant]

def SingularPointComplement (ζ : Fin (M + 1) → Qb) : (xO p hM).Opens :=
  SmoothLocusOpen p hM ⊔ ⨆ k, iO p hM ⁻¹ᵁ Proj.basicOpen (HomogeneousGrading₂ p.O M) (lin p ζ k)

theorem pp_eq_of_proportional {ζ ζ'} (hg : Good t0 M ζ) (hg' : Good t0 M ζ') (h : ∀ k, ζ 0 * ζ' k - ζ k * ζ' 0 = 0) :
    pp p hM hg = pp p hM hg' := by
  have := (hO p hM).1
  have e : dworkNodePoint p hM hg = dworkNodePoint p hM hg' := by
    rw [← cancel_mono (iO p hM)]
    have h0 := ne_zero_of_good hg 0
    have c := (dworkNodePoint_coordinates p hM hg).scale (u := ζ' 0 / ζ 0) (isUnit_iff_ne_zero.2 (div_ne_zero (ne_zero_of_good hg' 0) h0))
    have e2 : (fun l => ζ' 0 / ζ 0 * ζ l) = ζ' := funext fun l => by
      field_simp
      linear_combination -h l
    rw [e2] at c
    exact IsHomogeneousCoords.uniq c (dworkNodePoint_coordinates p hM hg') (by simp only [Category.assoc]; rw [nodePoint_comp_structureMap, nodePoint_comp_structureMap])
  simp only [pp, e]

theorem coe_Vx_eq_compl_singleton {ζ} (hg : Good t0 M ζ) : ((SingularPointComplement p hM ζ : (xO p hM).Opens) : Set (xO p hM)) = {pp p hM hg}ᶜ := by
  have hmem : ∀ x : xO p hM, x ∈ (SingularPointComplement p hM ζ : Set (xO p hM)) ↔ x ∉ DworkFamily.DworkPicardLefschetz.SgS p hM ∨
      ∃ k, lin p ζ k ∉ ((iO p hM) x).asHomogeneousIdeal := fun x => by
    simp only [SingularPointComplement, TopologicalSpace.Opens.coe_sup, Set.mem_union, coe_Ub_eq_compl_SgS, Set.mem_compl_iff, SetLike.mem_coe,
      TopologicalSpace.Opens.mem_iSup]
    rfl
  have hlin : ∀ {ζ'} (hg' : Good t0 M ζ') k, lin p ζ k ∈ ((iO p hM) (pp p hM hg')).asHomogeneousIdeal ↔
      ζ 0 * ζ' k - ζ k * ζ' 0 = 0 := fun {ζ'} hg' k => by
    have := mem_fld (dworkNodePoint_coordinates p hM hg') (by simpa using nodePoint_comp_structureMap p hM hg') one_pos (lin_homog p ζ k)
      (IsLocalRing.closedPoint Qb)
    rw [ev_lin] at this
    exact this
  ext x
  rw [hmem, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨k, hk⟩) rfl
    · exact h (pp_mem_SgS p hM hg)
    · exact hk ((hlin hg k).2 (by ring))
  · intro h
    by_contra hn
    rw [not_or, not_not, not_exists] at hn
    obtain ⟨ζ', hg', rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hn.1
    exact h (pp_eq_of_proportional p hM hg' hg fun k => by
      have := (hlin hg' k).1 (not_not.1 (hn.2 k))
      linear_combination -this)

theorem isOpen_pt {ζ} (hg : Good t0 M ζ) : IsOpen ({pp p hM hg}ᶜ : Set (xO p hM)) :=
  coe_Vx_eq_compl_singleton p hM hg ▸ (SingularPointComplement p hM ζ).isOpen

instance qsO : IsQuasiCompactSeparated (xO p hM) := by
  have := (hO p hM).1
  exact quasiSeparated_of_closedImmersion_proj (iO p hM)

theorem cpt_iSup {X : Scheme.{0}} {ι : Type} [Finite ι] (U : ι → X.Opens) (h : ∀ k, IsCompact (U k : Set X)) :
    IsCompact ((⨆ k, U k : X.Opens) : Set X) := by
  rw [TopologicalSpace.Opens.coe_iSup]
  exact isCompact_iUnion h

theorem isCompact_smoothLocusOpen : IsCompact ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := by
  have := (hO p hM).1
  exact cpt_iSup _ fun k => cpt_basic (iO p hM) hM (pderiv_dworkPolynomial_isHomogeneous _ _ k)

theorem cpt_pt {ζ} (hg : Good t0 M ζ) : IsCompact ({pp p hM hg}ᶜ : Set (xO p hM)) := by
  have := (hO p hM).1
  rw [← coe_Vx_eq_compl_singleton p hM hg, SingularPointComplement, TopologicalSpace.Opens.coe_sup]
  exact (isCompact_smoothLocusOpen p hM).union (cpt_iSup _ fun k => cpt_basic (iO p hM) one_pos (lin_homog p ζ k))

theorem cpt_fin (T : Set (xO p hM)) (hT : T.Finite) (hS : T ⊆ DworkFamily.DworkPicardLefschetz.SgS p hM) : IsOpen Tᶜ ∧ IsCompact Tᶜ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simpa using isCompact_univ
  | insert _ _ ih =>
    rename_i a s _ _
    obtain ⟨o, c⟩ := ih fun x hx => hS (Set.mem_insert_of_mem _ hx)
    obtain ⟨ζ, hg, rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM a).1 (hS (Set.mem_insert _ _))
    have e : (insert (pp p hM hg) s)ᶜ = sᶜ ∩ {pp p hM hg}ᶜ := by
      rw [Set.insert_eq, Set.compl_union, Set.inter_comm]
    rw [e]
    exact ⟨o.inter (isOpen_pt p hM hg), QuasiSeparatedSpace.inter_isCompact _ _ o c (isOpen_pt p hM hg) (cpt_pt p hM hg)⟩

theorem quasiSeparated_of_smoothLocusOpen_le (V : (xO p hM).Opens) (h : SmoothLocusOpen p hM ≤ V) : IsQuasiCompactSeparated V.toScheme := by
  have hT : ((V : Set (xO p hM))ᶜ) ⊆ DworkFamily.DworkPicardLefschetz.SgS p hM := fun x hx => by
    by_contra hn
    exact hx (h (by rw [← SetLike.mem_coe, coe_Ub_eq_compl_SgS]; exact hn))
  have c := (cpt_fin p hM _ ((singularSet_finite p hM).subset hT) hT).2
  rw [compl_compl] at c
  have : CompactSpace V := isCompact_iff_compactSpace.1 c
  exact ⟨this, sep_of V.ι⟩
end plc
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkLocalInertiaAction
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ}

theorem pi_ne (ht : t0 ^ (M + 1) = 1) : tO p - thO p t0 ≠ 0 := fun e => by
  have h1 : DworkFamily.tt = kcH t0 := congrArg Subtype.val (sub_eq_zero.1 e)
  apply DworkSingularPoints.tt_pow (M + 1) (Nat.succ_pos M)
  rw [h1, ← map_pow, ht, map_one]

theorem pi_nu : ¬ IsUnit (tO p - thO p t0) :=
  (residueMap_eq_zero_iff₄ p).1 (by rw [map_sub, residueMap_parameter, residueMap_constant, sub_self])

theorem thG_tO_sub_thO {g : DworkFamily.GK} (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O) (hd : MoretBaillyTheory.DecOn p g Set.univ id) (hgt : g DworkFamily.tt = DworkFamily.tt) :
    (thG p g hg) (tO p - thO p t0) = tO p - thO p t0 := by
  have hc : thG p g hg (thO p t0) = thO p t0 := Subtype.ext (hd.2 t0 (Set.mem_univ _))
  have ht : thG p g hg (tO p) = tO p := Subtype.ext hgt
  rw [map_sub, hc, ht]

theorem residue_thG {g : DworkFamily.GK} (hg : ∀ z, g z ∈ p.O ↔ z ∈ p.O) (hd : MoretBaillyTheory.DecOn p g Set.univ id) (z : p.O) :
    IsLocalRing.residue p.O (thG p g hg z) = IsLocalRing.residue p.O z := by
  have h := RingHom.congr_fun (dec_pi p (σ := 1) hd) z
  exact (eO p).injective h

variable (hM : 1 ≤ M)

theorem sec_pt {ζ} (hg : DworkSingularPoints.Good t0 M ζ) (V : (xO p hM).Opens) (hx : DworkSingularPoints.pp p hM hg ∈ V) :
    ∃ xv : V.toScheme, xv.1 = DworkSingularPoints.pp p hM hg ∧ IsSepClosed (V.toScheme.residueField xv) := by
  have hr : Set.range (DworkSingularPoints.dworkNodePoint p hM hg).base ⊆ Set.range V.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : y = IsLocalRing.closedPoint Qb := Subsingleton.elim _ _
    rw [this]
    exact hx
  let z : Sp Qb ⟶ V.toScheme := IsOpenImmersion.lift V.ι _ hr
  have hz : z ≫ V.ι = DworkSingularPoints.dworkNodePoint p hM hg := IsOpenImmersion.lift_fac _ _ _
  have hs : z ≫ (V.ι ≫ iO p hM ≫ ProjSpace.π p.O M ≫ specMapOfRingHom₂ (thO p)) = 𝟙 _ := by
    rw [← Category.assoc, hz, ← Category.assoc, ← Category.assoc, Category.assoc (DworkSingularPoints.dworkNodePoint p hM hg), DworkSingularPoints.nodePoint_comp_structureMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (piO p).comp (thO p) = RingHom.id Qb := RingHom.ext (residueMap_constant p)
    rw [this]
    exact Spec.map_id _
  have := isAlgClosed_residueField_of_section _ z hs
  refine ⟨z (IsLocalRing.closedPoint Qb), ?_, inferInstance⟩
  have h7 : (z ≫ V.ι) (IsLocalRing.closedPoint Qb) = DworkSingularPoints.pp p hM hg := by
    rw [hz]
    rfl
  exact h7
end plc

end DworkFamily.DworkPicardLefschetz.DworkLocalInertiaAction

namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkLocalInertiaAction
attribute [local instance] MvPolynomial.gradedAlgebra

theorem dworkLocalInertiaReduction_holds : DworkLocalInertiaReduction := by
  intro hq hl hm l _ t0 p M hM hE hlM ht g hg hd hgt α hα x hx U V hUV hU hV αU hαU k Λ _ _ a
  obtain ⟨W, qW, e, eE, w, φ, φE, h1, h2, h3, h4⟩ := hm t0 p M hM hE ht x hx
  have hθ := thG_tO_sub_thO (t0 := t0) p hg hd hgt
  obtain ⟨αW, hαe, hαφ⟩ := h4 g hg hd hgt hθ α hα
  have hUb : DworkSingularPoints.SmoothLocusOpen p hM ≤ V := fun y hy => by
    have h5 : y ∉ SgS p hM := by
      have : y ∈ ((DworkSingularPoints.SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := hy
      rwa [DworkSingularPoints.coe_Ub_eq_compl_SgS] at this
    have : y ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h5 h.1
    exact this
  have qV : IsQuasiCompactSeparated V.toScheme := DworkSingularPoints.quasiSeparated_of_smoothLocusOpen_le p hM V hUb
  obtain ⟨ζ, hgd, hxe⟩ := DworkSingularPoints.exists_eq_pp_of_singular p hM x hx
  have hxV : x ∈ V := by
    have : x ∈ (V : Set (xO p hM)) := by
      rw [hV]
      exact fun h => h.2 rfl
    exact this
  obtain ⟨xv, hxv, hsep⟩ := sec_pt p hM hgd V (hxe ▸ hxV)
  rw [← hxe] at hxv
  have h2m : 2 * (M / 2) - 1 = M - 1 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have hm1 : 1 ≤ M / 2 := by
    obtain ⟨r, rfl⟩ := hE
    omega
  have h2l : IsUnit ((2 * l : ℕ) : p.O) :=
    nat_unit p _ (Nat.mul_ne_zero two_ne_zero (Fact.out : l.Prime).ne_zero)
  have ql := hq Λ l k p.O DworkFamily.Kb h2l _ (pi_ne p ht) (pi_nu p) (M / 2) hm1 (thG p g hg) hθ (residue_thG p hg hd) W φ w h3 αW hαφ
  rw [h2m] at ql
  exact chart_step hl Λ l k α U V hUV αU hαU xv
    (by
      rw [hxv]
      intro h
      have : x ∈ (U : Set (xO p hM)) := h
      rw [hU] at this
      exact this hx)
    (fun y hyV hyU => by
      rw [hxv]
      have h5 : y ∈ (V : Set (xO p hM)) := hyV
      rw [hV] at h5
      have h6 : y ∈ SgS p hM := by
        by_contra h
        exact hyU (by
          have : y ∈ (U : Set (xO p hM)) := by rw [hU]; exact h
          exact this)
      by_contra h
      exact h5 ⟨h6, h⟩)
    e w (by rw [hxv]; exact h2)
    (by rw [hU, compl_compl]; exact h1) hsep αW hαe _ ql a

end DworkFamily.DworkPicardLefschetz
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.HypersurfaceSmoothnessAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra

section gen
variable {R : Type} [CommRing R] {M : ℕ} (F : MvPolynomial (Fin (M + 1)) R)

theorem chart' {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (j) :
    ∃ g : Spec (.of (Ch F j)) ⟶ X, IsOpenImmersion g ∧ (∀ x, i x ∈ Set.range (ch R M j) → x ∈ Set.range g) ∧
      g ≫ i ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))) ∧
      IsHomogeneousCoords (g ≫ i) (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) := by
  have := h.1
  have one : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ch F j) = 1 := sub_eq_zero.1 (mk_chart_generator_eq_zero F j 1)
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (Ch F j)) (Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))))
    (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) j (one ▸ isUnit_one)
  obtain ⟨g, hg⟩ := (h.2 _ f _ _ ⟨j, hf⟩ ef).2 ((eval_chartRing_eq_mk F j F).trans (mk_chart_generator_eq_zero F j 0))
  have hco : IsHomogeneousCoords (g ≫ i) (fun l => (Ideal.Quotient.mk _ (MvPolynomial.X l) : Ch F j)) := by
    rw [hg]; exact ⟨j, hf⟩
  obtain ⟨ψ, eψ, -, hψ⟩ := id hf
  simp only [one, mul_one] at hψ
  rw [eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp] at ef
  have hR := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ef)) r
  let E := eval₂Hom (algebraMap R _) (ProjSpace.ratio R M j)
  have hE : ψ.comp E = Ideal.Quotient.mk _ := by
    ext r
    · exact (congrArg ψ (eval₂Hom_C _ _ r)).trans (hR r)
    · simp [E, hψ]
  have hs : Function.Surjective ψ := .of_comp (g := E) (by
    rw [← RingHom.coe_comp, hE]; exact Ideal.Quotient.mk_surjective)
  have sE : Function.Surjective E := fun x => by
    have : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R M j)) := by simp [ProjSpace.adjoin_range_ratio]
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  let k := pullback.lift g _ (hg.trans eψ)
  have : IsAffine (pullback i (ch R M j)) := isAffine_of_isAffineHom (pullback.snd _ _)
  let t := (pullback i (ch R M j)).isoSpec
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (t.inv ≫ pullback.snd i (ch R M j))
  have h0 := (h.2 _ (Spec.map χ ≫ ch R M j) (fun l => χ.hom (ProjSpace.ratio R M j l))
    (CommRingCat.ofHom (algebraMap R _) ≫ χ)
    ⟨j, χ.hom, rfl, by simp [ProjSpace.ratio_self], by simp [ProjSpace.ratio_self]⟩
    (by simp [ProjSpace.awayι_comp_π])).1 ⟨t.inv ≫ pullback.fst _ _, by simp [hχ, pullback.condition]⟩
  replace h0 : χ.hom (E F) = 0 := (map_eval₂Hom _ _ _ _).trans h0
  let κ : Ch F j →+* _ := Ideal.Quotient.lift _ (χ.hom.comp E) fun p hp =>
    (Ideal.span_le (I := RingHom.ker (χ.hom.comp E))).2 (by
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact h0
      · simp [E, ProjSpace.ratio_self]) hp
  have hκ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom κ = χ := by
    ext x
    obtain ⟨p, rfl⟩ := sE x
    exact congrArg κ (DFunLike.congr_fun hE p)
  have e1 : k ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have e2 : (t.hom ≫ Spec.map (CommRingCat.ofHom κ)) ≫ Spec.map (CommRingCat.ofHom ψ) = pullback.snd _ _ := by
    rw [Category.assoc, ← Spec.map_comp, hκ, hχ, t.hom_inv_id_assoc]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ψ) hs
  have : IsIso k := ⟨t.hom ≫ Spec.map (CommRingCat.ofHom κ), by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom ψ)), Category.assoc, e2, e1, Category.id_comp], by
    rw [← cancel_mono (pullback.snd _ _), Category.assoc, e1, e2, Category.id_comp]⟩
  have e3 : k ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  refine ⟨g, e3 ▸ inferInstance, fun x hx => ?_, by
    rw [← Category.assoc, hg, eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ef], hco⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst i (ch R M j)) := by rwa [Scheme.Pullback.range_fst]
  exact ⟨inv k y, by rw [← e3, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]⟩

theorem exists_smooth_chart_hypersurface {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) {d : ℕ} (hd : 0 < d)
    (hF : ∀ k, (pderiv k F).IsHomogeneous d) (x : X) (j k : Fin (M + 1)) (hj : i x ∈ Set.range (ch R M j)) (hk : k ≠ j)
    (hx : pderiv k F ∉ (i x).asHomogeneousIdeal) :
    ∃ (T : Scheme.{0}) (g : T ⟶ X), IsOpenImmersion g ∧ x ∈ Set.range g ∧ Smooth (g ≫ i ≫ ProjSpace.π R M) ∧
      ∀ y, pderiv k F ∉ (i (g y)).asHomogeneousIdeal := by
  obtain ⟨g, h1, h2, h3, h4⟩ := chart' F h j
  let D : Ch F j := Ideal.Quotient.mk _ (pderiv k F)
  let L := Localization.Away D
  have hm : ∀ y : Spec (.of (Ch F j)), pderiv k F ∈ (i (g y)).asHomogeneousIdeal ↔ D ∈ y.asIdeal := fun y => by
    have := mem_iff (φ := CommRingCat.ofHom (algebraMap R (Ch F j))) h4 (by simpa using h3) hd (hF k) y
    rw [CommRingCat.hom_ofHom, eval_chartRing_eq_mk] at this
    exact this
  let q : Spec (.of L) ⟶ Spec (.of (Ch F j)) := Spec.map (CommRingCat.ofHom (algebraMap (Ch F j) L))
  have : IsOpenImmersion q := IsOpenImmersion.of_isLocalization D
  refine ⟨Spec (.of L), q ≫ g, inferInstance, ?_, ?_, fun y hy => ?_⟩
  · obtain ⟨y, rfl⟩ := h2 x hj
    have hy : D ∉ y.asIdeal := fun e => hx ((hm y).2 e)
    have : y ∈ Set.range (PrimeSpectrum.comap (algebraMap (Ch F j) L)) := by
      rw [PrimeSpectrum.localization_away_comap_range L D]
      exact hy
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, rfl⟩
  · rw [Category.assoc, h3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hh : SmoothOfRelativeDimension (M - 1) (Spec.map (CommRingCat.ofHom
        ((algebraMap (Ch F j) L).comp (algebraMap R (Ch F j))))) :=
      (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (M - 1))).2
        (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ (std F j k hk))
    exact hh.smooth
  · have h5 := (hm (q y)).1 hy
    have h6 : algebraMap (Ch F j) L D ∈ y.asIdeal := h5
    exact y.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ h6 (IsLocalization.Away.algebraMap_isUnit D)))
end gen

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem exists_pderiv_notMem_of_nonsingular (x : xO p hM) (hx : x ∉ DworkFamily.DworkPicardLefschetz.SgS p hM) (j : Fin (M + 1)) (hj : iO p hM x ∈ Set.range (ch p.O M j)) :
    ∃ k, k ≠ j ∧ pderiv k (dwF M (1 : p.O) (tO p)) ∉ (iO p hM x).asHomogeneousIdeal := by
  by_contra hn
  push_neg at hn
  apply hx
  intro k
  by_cases hkj : k = j
  swap
  · exact hn k hkj
  subst hkj
  obtain ⟨B, _, g, a, φ, z, hc, he, rfl⟩ := associatedPoint₂ (iO p hM) x
  have he' : (g ≫ iO p hM) ≫ ProjSpace.π p.O M = Spec.map (CommRingCat.ofHom φ) := by simpa using he
  have ev : ∀ l, pderiv l (dwF M (1 : p.O) (tO p)) ∈ (iO p hM (g z)).asHomogeneousIdeal ↔
      eval₂Hom φ a (pderiv l (dwF M (1 : p.O) (tO p))) = 0 := fun l =>
    mem_fld hc he' hM (pderiv_dworkPolynomial_isHomogeneous (1 : p.O) (tO p) l) z
  rw [ev]
  have hF : eval₂Hom φ a (dwF M (1 : p.O) (tO p)) = 0 :=
    ((hO p hM).2 _ (g ≫ iO p hM) a (CommRingCat.ofHom φ) hc he').1 ⟨g, rfl⟩
  have hE := congrArg (eval₂Hom φ a) (dworkPolynomial_isHomogeneous (M := M) (1 : p.O) (tO p)).sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval₂Hom_X', map_nsmul, hF, smul_zero] at hE
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [(ev l).1 (hn l hl), mul_zero]) (by simp)] at hE
  have hak : a k ≠ 0 := fun e => by
    have h1 : iO p hM (g z) ∈ Proj.basicOpen (HomogeneousGrading₂ p.O M) (X k) := by
      rw [← Proj.opensRange_awayι (HomogeneousGrading₂ p.O M) (X k) (ProjSpace.X_mem_one p.O M k) one_pos]
      exact hj
    exact (Proj.mem_basicOpen _ _ _).1 h1 ((mem_fld hc he' one_pos (isHomogeneous_X _ k) z).2 (by simpa using e))
  exact (mul_eq_zero.1 hE).resolve_left hak

theorem smooth_U : Smooth ((SmoothLocusOpen p hM).ι ≫ iO p hM ≫ ProjSpace.π p.O M) := by
  have key : ∀ x : (SmoothLocusOpen p hM).toScheme, ∃ (T : Scheme.{0}) (g : T ⟶ (SmoothLocusOpen p hM).toScheme), IsOpenImmersion g ∧
      x ∈ Set.range g ∧ Smooth (g ≫ (SmoothLocusOpen p hM).ι ≫ iO p hM ≫ ProjSpace.π p.O M) := fun x => by
    have hx : (SmoothLocusOpen p hM).ι x ∉ DworkFamily.DworkPicardLefschetz.SgS p hM := by
      have : (SmoothLocusOpen p hM).ι x ∈ ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := x.2
      rwa [coe_Ub_eq_compl_SgS] at this
    obtain ⟨j, hj⟩ := exists_mem_range_ch (iO p hM ((SmoothLocusOpen p hM).ι x))
    obtain ⟨k, hkj, hk⟩ := exists_pderiv_notMem_of_nonsingular p hM _ hx j hj
    obtain ⟨T, g, h1, ⟨y, hy⟩, h3, h4⟩ := exists_smooth_chart_hypersurface _ (hO p hM) hM (pderiv_dworkPolynomial_isHomogeneous _ _) _ j k hj hkj hk
    have hr : Set.range g ⊆ Set.range (SmoothLocusOpen p hM).ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι, coe_Ub_eq_compl_SgS]
      intro hz
      exact h4 z (hz k)
    have h5 : IsOpenImmersion (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι g hr) := by
      have : IsOpenImmersion (IsOpenImmersion.lift (SmoothLocusOpen p hM).ι g hr ≫ (SmoothLocusOpen p hM).ι) := by
        rw [IsOpenImmersion.lift_fac]; exact h1
      exact IsOpenImmersion.of_comp _ (SmoothLocusOpen p hM).ι
    refine ⟨T, IsOpenImmersion.lift (SmoothLocusOpen p hM).ι g hr, h5, ⟨y, ?_⟩, ?_⟩
    · apply (SmoothLocusOpen p hM).ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, hy]
    · rw [IsOpenImmersion.lift_fac_assoc]; exact h3
  choose T g h1 h2 h3 using key
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ T g (fun x =>
    ⟨x, h2 x⟩) h1) h3
end plc
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

theorem isPullback_restrict_of_mono {A B C D E : SmallScheme₂} {ι : A ⟶ C} {fa : A ⟶ B} {f : C ⟶ D} {s : B ⟶ D} (h : IsPullback ι fa f s)
    (j : E ⟶ C) [Mono j] (ιE : A ⟶ E) (e : ιE ≫ j = ι) : IsPullback ιE fa (j ≫ f) s := by
  have w : ιE ≫ j ≫ f = fa ≫ s := by rw [← Category.assoc, e, h.w]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => h.lift (c.fst ≫ j) c.snd (by simpa using c.condition))
    (fun c => ?_) (fun c => h.lift_snd _ _ _) (fun c m h1 h2 => ?_)⟩⟩
  · rw [← cancel_mono j, Category.assoc, e, h.lift_fst]
  · refine h.hom_ext ?_ ?_
    · rw [h.lift_fst, ← h1, ← e, Category.assoc]
    · rw [h.lift_snd, h2]

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

abbrev dworkModelStructureMap : xO p hM ⟶ Sp p.O := iO p hM ≫ ProjSpace.π p.O M
abbrev fK : xK hM ⟶ Sp DworkFamily.Kb := iK hM ≫ ProjSpace.π DworkFamily.Kb M

theorem proj_O : IsProj (dworkModelStructureMap p hM) := by
  have := (hO p hM).1
  exact ⟨M, iO p hM, inferInstance, rfl⟩

theorem gen_sq : ∃ ι : xK hM ⟶ xO p hM, ActsByPermSubstitution (iK hM) (iO p hM) (algebraMap p.O DworkFamily.Kb) (up (1 : DworkFamily.Kb)) 1 ι ∧
    IsPullback ι (fK hM) (dworkModelStructureMap p hM) (specMapOfRingHom₂ (algebraMap p.O DworkFamily.Kb)) := by
  obtain ⟨a, ha, hE, h3⟩ := lvl (hO p hM) (algebraMap p.O DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM) (1 : DworkFamily.Kbˣ) (by simp)
    (by simp [tO])
  refine ⟨a ≫ pullback.fst _ _, hE, ?_⟩
  have e : UnitarySimilitudeShimura.spectrumMap₂ ((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb) = 𝟙 _ := specMap_ringHom_id₄
  rw [e, Category.comp_id] at h3
  exact IsPullback.of_iso_pullback ⟨by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h3]⟩ (asIso a) rfl h3

theorem up_one {R : Type} [CommRing R] (k : Fin (M + 1)) : up (M := M) (1 : R) k = 1 := by
  by_cases h : k = 0
  · subst h; simp [up_zero]
  · simp [up_ne _ h]

theorem specialFibre_fixed_of_trivial_on_residueField (α : xO p hM ⟶ xO p hM) (θ : p.O →+* p.O) (hθ : (piO p).comp θ = piO p)
    (E : ActsByPermSubstitution (iO p hM) (iO p hM) θ (up (1 : p.O)) 1 α) :
    pullback.fst (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)) ≫ α = pullback.fst _ _ := by
  have hY := dwH hM (1 : Qb) t0
  obtain ⟨a, ha, hE, -⟩ := lvl (hO p hM) (IsLocalRing.residue p.O) (eO p) hY (1 : Qbˣ) (by simp) (by
    have : eO p (IsLocalRing.residue p.O (tO p)) = piO p (tO p) := rfl
    rw [this, residueMap_parameter]; simp)
  have := (hO p hM).1
  have c := sq_comm hE E (ActsByPermSubstitution.id' (i := dwI hM (1 : Qb) t0)) hθ (fun k => by
    simp only [Equiv.Perm.one_apply, up_one, map_one, Units.val_one]) (by simp)
  rw [Category.id_comp, Category.assoc] at c
  exact (cancel_epi a).1 c

theorem alpha_ex (g : DworkFamily.GK) (hd : MoretBaillyTheory.DecOn p g Set.univ id) (hg : g DworkFamily.tt = DworkFamily.tt) :
    ∃ α : xO p hM ⟶ xO p hM, pullback.fst (dworkModelStructureMap p hM) (specMapOfRingHom₂ (IsLocalRing.residue p.O)) ≫ α = pullback.fst _ _ ∧
      ∀ ι : xK hM ⟶ xO p hM, ActsByPermSubstitution (iK hM) (iO p hM) (algebraMap p.O DworkFamily.Kb) (up (1 : DworkFamily.Kb)) 1 ι →
        aG hM g ≫ ι = ι ≫ α := by
  let θ : p.O →+* p.O := thG p g hd.1
  obtain ⟨α, E⟩ := sAut (hO p hM) θ (1 : p.Oˣ) (by simp) (by rw [Units.val_one, mul_one]; exact Subtype.ext hg)
  rw [Units.val_one] at E
  have hθ : (piO p).comp θ = piO p := by
    have := dec_pi p (σ := 1) hd
    exact this
  refine ⟨α, specialFibre_fixed_of_trivial_on_residueField p hM α θ hθ E, fun ι EK => ?_⟩
  have := (hO p hM).1
  have Eb := genericAut_actsByPermSubstitution hM g (z := 1) (by simp) (by
    rw [hg, ← constantHom_apply, map_one, one_mul])
  refine (sq_comm EK E Eb (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)).symm
  simp [up_one, inv_one, ← constantHom_apply]
end plc
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

def DworkDiagonalGroup (M : ℕ) : Subgroup (Fin (M + 1) → Qbˣ) where
  carrier := {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1}
  mul_mem' := fun {a b} ha hb => ⟨fun k => by rw [Pi.mul_apply, mul_pow, ha.1, hb.1, one_mul], by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨fun _ => by simp, by simp⟩
  inv_mem' := fun {a} ha => ⟨fun k => by rw [Pi.inv_apply, inv_pow, ha.1, inv_one], by
    simp only [Pi.inv_apply, Finset.prod_inv_distrib, ha.2, inv_one]⟩

variable {M : ℕ}
def hv (h : DworkDiagonalGroup M) : Fin (M + 1) → Qb := fun k => ((h.1 k : Qbˣ) : Qb)
theorem hv_mem (h : DworkDiagonalGroup M) : hv h ∈ DiagonalRootsProdOne M :=
  ⟨fun k => by
    have := congrArg Units.val (h.2.1 k)
    simpa [hv] using this, by
    have := congrArg Units.val h.2.2
    simpa [hv] using this⟩
theorem dworkDiagonalGroup_map_mul (h h' : DworkDiagonalGroup M) : hv (h * h') = hv h * hv h' := by
  funext k
  simp [hv]
theorem hv_one : hv (1 : DworkDiagonalGroup M) = fun _ => 1 := by
  funext k
  simp [hv]
theorem hv_injective : Function.Injective (hv (M := M)) := fun h h' e => by
  refine Subtype.ext (funext fun k => Units.ext ?_)
  exact congrFun e k
instance : Finite (DworkDiagonalGroup M) :=
  Finite.of_injective (fun h => (⟨hv h, hv_mem h⟩ : DiagonalRootsProdOne M)) fun h h' e => hv_injective (congrArg Subtype.val e)

theorem exists_hv_eq_of_mem_Hg {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalRootsProdOne M) : ∃ η : DworkDiagonalGroup M, hv η = ξ := by
  refine ⟨⟨fun k => Units.mk0 (ξ k) (H_ne h k), fun k => Units.ext ?_, Units.ext ?_⟩, rfl⟩
  · simpa using h.1 k
  · simpa using h.2

section act
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (hM : 1 ≤ M)

def dworkModelAction (h : DworkDiagonalGroup M) : xO p hM ⟶ xO p hM := (hAct (iO p hM) (thO p)).h (hv h)
def dworkGenericFibreAction (h : DworkDiagonalGroup M) : xK hM ⟶ xK hM := (aK hM).h (hv h)

theorem dworkModelAction_isSub (h : DworkDiagonalGroup M) : IsSub (iO p hM) (fun k => thO p (hv h k)) 1 (dworkModelAction p hM h) :=
  isSub_dwork_diagonalAction (hO p hM) (thO p) _ (hv_mem h)
theorem dworkModelAction_effP (h : DworkDiagonalGroup M) : ActsByPermSubstitution (iO p hM) (iO p hM) (RingHom.id _) (fun k => thO p (hv h k)) 1 (dworkModelAction p hM h) :=
  (isSub_iff.1 (dworkModelAction_isSub p hM h)).2
theorem dworkModelAction_comp_structureMap (h : DworkDiagonalGroup M) : dworkModelAction p hM h ≫ dworkModelStructureMap p hM = dworkModelStructureMap p hM := (dworkModelAction_isSub p hM h).2.1

theorem dworkModelAction_mul (h h' : DworkDiagonalGroup M) : dworkModelAction p hM (h * h') = dworkModelAction p hM h' ≫ dworkModelAction p hM h := by
  have := (hO p hM).1
  have c := (dworkModelAction_effP p hM h').comp (dworkModelAction_effP p hM h)
  have e : (fun k => thO p (hv h' ((1 : Equiv.Perm (Fin (M + 1))) k)) * (RingHom.id p.O) (thO p (hv h k))) =
      fun k => thO p (hv (h * h') k) := funext fun k => by
    simp [dworkDiagonalGroup_map_mul, mul_comm]
  rw [e, mul_one, RingHom.comp_id] at c
  exact (dworkModelAction_effP p hM (h * h')).uniq c

theorem dworkModelAction_one : dworkModelAction p hM 1 = 𝟙 _ := by
  have := (hO p hM).1
  have e := dworkModelAction_effP p hM (1 : DworkDiagonalGroup M)
  have e2 : (fun k => thO p (hv (1 : DworkDiagonalGroup M) k)) = fun _ => 1 := funext fun k => by simp [hv_one]
  rw [e2] at e
  exact e.uniq ActsByPermSubstitution.id'

theorem dworkModelAction_singularPoint (h : DworkDiagonalGroup M) {ζ ζ'} (hg : DworkSingularPoints.Good t0 M ζ) (hg' : DworkSingularPoints.Good t0 M ζ') (e : ∀ k, hv h k * ζ k = ζ' k) :
    dworkModelAction p hM h (pp p hM hg) = pp p hM hg' := by
  have := (hO p hM).1
  have h1 : dworkNodePoint p hM hg ≫ dworkModelAction p hM h = dworkNodePoint p hM hg' := by
    rw [← cancel_mono (iO p hM)]
    have c := (dworkModelAction_effP p hM h).2 _ (dworkNodePoint p hM hg) ζ (CommRingCat.ofHom (piO p)) (dworkNodePoint_coordinates p hM hg) (nodePoint_comp_structureMap p hM hg)
    have e2 : (fun k => (CommRingCat.ofHom (piO p)).hom (thO p (hv h k)) * ζ ((1 : Equiv.Perm (Fin (M + 1))) k)) = ζ' :=
      funext fun k => by
        simp only [CommRingCat.hom_ofHom, residueMap_constant, Equiv.Perm.one_apply, e]
    rw [e2] at c
    refine IsHomogeneousCoords.uniq (by simpa only [Category.assoc] using c) (dworkNodePoint_coordinates p hM hg') ?_
    simp only [Category.assoc]
    rw [nodePoint_comp_structureMap, (dworkModelAction_isSub p hM h).2.1, nodePoint_comp_structureMap]
  rw [pp, pp, ← h1]
  rfl

theorem act_good (h : DworkDiagonalGroup M) {ζ} (hg : DworkSingularPoints.Good t0 M ζ) : DworkSingularPoints.Good t0 M fun k => hv h k * ζ k :=
  ⟨fun k => by rw [mul_pow, (hv_mem h).1, hg.1, one_mul], by
    rw [Finset.prod_mul_distrib, (hv_mem h).2, one_mul]; exact hg.2⟩

theorem act_S (h : DworkDiagonalGroup M) (x : xO p hM) (hx : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) : dworkModelAction p hM h x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM := by
  obtain ⟨ζ, hg, rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hx
  rw [dworkModelAction_singularPoint p hM h hg (act_good h hg) fun _ => rfl]
  exact pp_mem_SgS p hM _

theorem act_trans (x y : xO p hM) (hx : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) (hy : y ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) :
    ∃ h : DworkDiagonalGroup M, dworkModelAction p hM h x = y := by
  obtain ⟨ζ, hg, rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hx
  obtain ⟨ζ', hg', rfl⟩ := (mem_singularSet_iff_exists_eq_pp p hM y).1 hy
  have h0 := ne_zero_of_good hg
  have h0' := ne_zero_of_good hg'
  have ht : t0 ≠ 0 := fun e => by
    have := hg.2
    rw [e, zero_mul] at this
    exact zero_ne_one this
  have hmem : (fun k => ζ' k / ζ k) ∈ DiagonalRootsProdOne M := ⟨fun k => by rw [div_pow, hg.1, hg'.1, div_one], by
    rw [Finset.prod_div_distrib]
    have e : ∏ k, ζ k = ∏ k, ζ' k := mul_left_cancel₀ ht (hg.2.trans hg'.2.symm)
    rw [e, div_self]
    exact Finset.prod_ne_zero_iff.2 fun k _ => h0' k⟩
  obtain ⟨η, hη⟩ := exists_hv_eq_of_mem_Hg hmem
  exact ⟨η, dworkModelAction_singularPoint p hM η hg hg' fun k => by rw [hη]; exact div_mul_cancel₀ _ (h0 k)⟩
end act
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.DworkSingularPoints
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice DworkFamily.DworkGeometryAllRanks.EigenProjectorAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra

variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0) {M : ℕ} (hM : 1 ≤ M)

theorem sep_res {Y : SmallScheme₂} (F : Y ⟶ Sp p.O) (z : Sp Qb ⟶ Y) (hz : z ≫ F = specMapOfRingHom₂ (piO p)) :
    IsSepClosed (Y.residueField (z (IsLocalRing.closedPoint Qb))) := by
  obtain ⟨⟨t, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Qb Y).symm.surjective z
  have e : (Scheme.SpecToEquivOfField Qb Y).symm ⟨t, a⟩ = Spec.map a ≫ Y.fromSpecResidueField t := rfl
  rw [e] at hz ⊢
  have e2 : (Spec.map a ≫ Y.fromSpecResidueField t) (IsLocalRing.closedPoint Qb) = t :=
    Scheme.fromSpecResidueField_apply t (Spec.map a (IsLocalRing.closedPoint Qb))
  rw [e2]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (Y.fromSpecResidueField t ≫ F)
  have h1 : ψ ≫ a = CommRingCat.ofHom (piO p) := Spec.map_injective (by
    rw [Spec.map_comp, hψ, ← Category.assoc, hz])
  have hs : Function.Surjective a.hom := fun q => ⟨ψ.hom (thO p q), by
    have := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) (thO p q)
    exact this.trans (residueMap_constant p q)⟩
  let eq : Y.residueField t ≃+* Qb := RingEquiv.ofBijective a.hom ⟨a.hom.injective, hs⟩
  have := IsAlgClosed.of_ringEquiv Qb _ eq.symm
  infer_instance

theorem opens_iso {X : SmallScheme₂} (U V : X.Opens) (h : U ≤ V) : ∃ (f : U.toScheme ⟶ (V.ι ⁻¹ᵁ U).toScheme)
    (g : (V.ι ⁻¹ᵁ U).toScheme ⟶ U.toScheme), f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ ∧ f ≫ (V.ι ⁻¹ᵁ U).ι = X.homOfLE h := by
  have r1 : Set.range (X.homOfLE h) ⊆ Set.range (V.ι ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change V.ι (X.homOfLE h z) ∈ U
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact z.2
  have r2 : Set.range ((V.ι ⁻¹ᵁ U).ι ≫ V.ι) ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact z.2
  let f := IsOpenImmersion.lift (V.ι ⁻¹ᵁ U).ι (X.homOfLE h) r1
  let g := IsOpenImmersion.lift U.ι ((V.ι ⁻¹ᵁ U).ι ≫ V.ι) r2
  have hf : f ≫ (V.ι ⁻¹ᵁ U).ι = X.homOfLE h := IsOpenImmersion.lift_fac _ _ _
  have hg : g ≫ U.ι = (V.ι ⁻¹ᵁ U).ι ≫ V.ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f, g, ?_, ?_, hf⟩
  · rw [← cancel_mono U.ι, Category.assoc, hg, reassoc_of% hf, Scheme.homOfLE_ι, Category.id_comp]
  · rw [← cancel_mono (V.ι ⁻¹ᵁ U).ι, ← cancel_mono V.ι]
    simp only [Category.assoc, Category.id_comp]
    rw [reassoc_of% hf, Scheme.homOfLE_ι, hg]

theorem tO_sub_thO_ne_zero : tO p - thO p t0 ≠ 0 := fun e => by
  have h := congrArg Subtype.val e
  have h2 : DworkFamily.tt - DworkFamily.kc t0 = 0 := h
  have h3 : (Polynomial.X : Polynomial Qb) = Polynomial.C t0 :=
    PlaceValuationTraitAnyRank.alg_inj (K := Qb) (sub_eq_zero.1 h2)
  have := congrArg Polynomial.natDegree h3
  simp at this

theorem not_isUnit_tO_sub_thO : ¬ IsUnit (tO p - thO p t0) :=
  (residueMap_eq_zero_iff₄ p).1 (by rw [map_sub, residueMap_parameter, residueMap_constant, sub_self])

theorem loc_step (ha : DworkFamily.DworkPicardLefschetz.NodeLocalStep) (hm : DworkFamily.DworkPicardLefschetz.DworkMorseCharts) (hev : Even M) (ht : t0 ^ (M + 1) = 1)
    (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (x : xO p hM) (hx : x ∈ DworkFamily.DworkPicardLefschetz.SgS p hM) (V : (xO p hM).Opens)
    (hUV : SmoothLocusOpen p hM ≤ V) (hV : (V : Set (xO p hM)) = (DworkFamily.DworkPicardLefschetz.SgS p hM \ {x})ᶜ) :
    ∃ c : EtaleHypercohomology (done Λ (SmoothLocusOpen p hM).toScheme) ((M - 1 : ℕ) : ℤ), ∀ a : EtaleHypercohomology (done Λ (SmoothLocusOpen p hM).toScheme) ((M - 1 : ℕ) : ℤ),
      ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ V.toScheme) ((M - 1 : ℕ) : ℤ)),
        a = lam • c + puL Λ ((xO p hM).homOfLE hUV) ((M - 1 : ℕ) : ℤ) b := by
  have hl : l ≠ 0 := (Coef.pr (Λ := Λ) (l := l) (k := k)).ne_zero
  obtain ⟨W, _, e, _, w, φ, _, h1, h2, h3⟩ := hm t0 p M hM hev ht x hx
  have : IsQuasiCompactSeparated V.toScheme := quasiSeparated_of_smoothLocusOpen_le p hM V hUV
  have hxV : x ∈ V := by
    rw [← SetLike.mem_coe, hV]
    simp
  let y : V.toScheme := ⟨x, hxV⟩
  obtain ⟨f, g, fg, gf, fι⟩ := opens_iso _ V hUV
  have hU' : (((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens)) : Set V.toScheme)ᶜ = {y} := by
    ext z
    have hz : z.1 ∈ (V : Set (xO p hM)) := z.2
    rw [hV] at hz
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at hz
    have e1 : z ∉ ((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens) : Set V.toScheme) ↔ z.1 ∈ DworkFamily.DworkPicardLefschetz.SgS p hM := by
      have : z ∈ ((V.ι ⁻¹ᵁ SmoothLocusOpen p hM : V.toScheme.Opens) : Set V.toScheme) ↔
          z.1 ∈ ((SmoothLocusOpen p hM : (xO p hM).Opens) : Set (xO p hM)) := Iff.rfl
      rw [this, coe_Ub_eq_compl_SgS]
      simp
    rw [Set.mem_compl_iff, e1, Set.mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (hz h), fun h => by rw [h]; exact hx⟩
  have hr : Set.range e ⊆ Set.range V.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, ← SetLike.mem_coe, hV]
    rintro ⟨s1, s2⟩
    have : v ∈ e.base ⁻¹' DworkFamily.DworkPicardLefschetz.SgS p hM := s1
    rw [h1] at this
    exact s2 (by rw [Set.mem_singleton_iff.1 this]; exact h2)
  let e' := IsOpenImmersion.lift V.ι e hr
  have he' : e' ≫ V.ι = e := IsOpenImmersion.lift_fac _ _ _
  have : Etale e' := by
    have : Etale (e' ≫ V.ι) := he' ▸ inferInstance
    exact Etale.of_comp _ V.ι
  have hpre : e' ⁻¹' {y} = {w} := by
    have : e' w = y := Subtype.ext (by
      change V.ι (e' w) = x
      rw [← Scheme.Hom.comp_apply, he']; exact h2)
    ext v
    constructor
    · intro hv
      have h4 : e v = x := by
        rw [← he', Scheme.Hom.comp_apply, Set.mem_preimage.1 hv]
        rfl
      have h5 : v ∈ e.base ⁻¹' DworkFamily.DworkPicardLefschetz.SgS p hM := by
        rw [Set.mem_preimage]
        exact h4 ▸ hx
      rwa [h1] at h5
    · rintro rfl
      exact this
  obtain ⟨ζ, hg, hxz⟩ := (mem_singularSet_iff_exists_eq_pp p hM x).1 hx
  have hzr : Set.range (dworkNodePoint p hM hg) ⊆ Set.range V.ι := by
    rintro _ ⟨v, rfl⟩
    rw [Subsingleton.elim v (IsLocalRing.closedPoint Qb), Scheme.Opens.range_ι]
    change pp p hM hg ∈ (V : Set (xO p hM))
    rw [← hxz]; exact hxV
  have hsep : IsSepClosed (V.toScheme.residueField y) := by
    have h6 := sep_res p (V.ι ≫ dworkModelStructureMap p hM) (IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr) (by
      rw [IsOpenImmersion.lift_fac_assoc]; exact nodePoint_comp_structureMap p hM hg)
    have h8 : ∀ q : Sp Qb, (IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr ≫ V.ι) q = dworkNodePoint p hM hg q := fun q => by
      rw [IsOpenImmersion.lift_fac]
    have h7 : IsOpenImmersion.lift V.ι (dworkNodePoint p hM hg) hzr (IsLocalRing.closedPoint Qb) = y :=
      Subtype.ext ((h8 (IsLocalRing.closedPoint Qb)).trans hxz.symm)
    rwa [h7] at h6
  have hm1 : 1 ≤ M / 2 := by
    obtain ⟨n, rfl⟩ := hev
    omega
  have hr2 : 2 * (M / 2) - 1 = M - 1 := by
    obtain ⟨n, rfl⟩ := hev
    omega
  have h2l : IsUnit ((2 * l : ℕ) : p.O) := nat_unit p _ (by omega)
  have key := ha Λ l k p.O DworkFamily.Kb h2l (tO p - thO p t0) (tO_sub_thO_ne_zero p) (not_isUnit_tO_sub_thO p) (M / 2) hm1 V.toScheme (V.ι ⁻¹ᵁ SmoothLocusOpen p hM) y hU'
    hsep W e' w hpre φ h3
  rw [hr2] at key
  obtain ⟨c, hc⟩ := key
  refine ⟨puL Λ f _ c, fun a => ?_⟩
  obtain ⟨lam, b, hb⟩ := hc (puL Λ g _ a)
  refine ⟨lam, b, ?_⟩
  have e1 : a = puL Λ f _ (puL Λ g _ a) := by
    rw [← puL_comp, fg, puL_id]
  rw [e1, hb, map_add, map_smul, ← puL_comp, fι]
end DworkFamily.DworkPicardLefschetz.DworkSingularPoints
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated

theorem DworkFamily.DworkPicardLefschetz.localCokernelEtaleExcision_holds : DworkFamily.DworkPicardLefschetz.LocalCokernelEtaleExcision := by
  open DworkFamily.DworkPicardLefschetz DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision DworkFamily.DworkPicardLefschetz.LocalCohomologyExactness DworkFamily.DworkPicardLefschetz.UnitClassPullback in
  intro Λ _ l k _ U X U' W _ _ ι _ ι' _ e _ e' hp x w hx hw hk i a ⟨b', hb'⟩
  have hs : ∃ (g : done Λ X ⟶ lcC Λ ι) (h : lcC Λ ι ⟶ (shriekConstantSheaf Λ ι)⟦(1 : ℤ)⟧),
      Triangle.mk (jc Λ ι) g h ∈ distTriang (D Λ X) := (lc_ex Λ ι).choose_spec
  have hs' : ∃ (g : done Λ W ⟶ lcC Λ ι') (h : lcC Λ ι' ⟶ (shriekConstantSheaf Λ ι')⟦(1 : ℤ)⟧),
      Triangle.mk (jc Λ ι') g h ∈ distTriang (D Λ W) := (lc_ex Λ ι').choose_spec
  obtain ⟨g, h, hT⟩ := hs
  obtain ⟨g', h', hT'⟩ := hs'
  obtain ⟨θ, hθ, hc, hu⟩ := exists_thetaUnit Λ ι ι' e e' hp
  obtain ⟨c, hci, hcc⟩ := exists_coneMor hT hT' θ hc
  obtain ⟨A, rfl⟩ := (al_bijective Λ ι i).2 a
  obtain ⟨x', rfl⟩ := (DerivedArrowOver.ofD_bijective _ _ _).2 b'
  have h1 : pullCl θ A = (ShiftedHom.mk₀ 0 rfl (jc Λ ι')).comp x' (add_zero i) := by
    apply (al_bijective Λ ι' i).1
    rw [al_pullCl_eq_puL_al e' hp θ hu, al_jc_comp_eq_puL, hb']
  have h2 : con h' (pullCl θ A) = 0 := (ex_sub hT' _).2 ⟨x', h1.trans (SH.mk0_comp _ _ _)⟩
  have h3 : con h A = 0 := by
    apply (pull_bij e hx hw hk c (i + 1)).1
    rw [← con_pull h h' θ c hcc, h2]
    simp [pullCl]
  obtain ⟨y, hy⟩ := (ex_sub hT _).1 h3
  refine ⟨DerivedArrowOver.ofD y, ?_⟩
  rw [← al_jc_comp_eq_puL, SH.mk0_comp]
  exact congrArg _ hy.symm

end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
attribute [local instance] MvPolynomial.gradedAlgebra

def DoublePointInertiaCharZeroAt (l : ℕ) : Prop := ∀ (Λ : Type) [CommRing Λ] (k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K] [CharZero (IsLocalRing.ResidueField O)], IsUnit ((2 * l : ℕ) : O) → ∀ (π : O), π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (θ : O ≃+* O) (hθ : θ π = π), (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) →
  ∀ (W : SmallScheme₂) [IsQuasiCompactSeparated W] (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ] (w : W),
    φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w} →
  ∀ (αW : W ⟶ W), αW ≫ φ = φ ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
  ∀ (W' : W.Opens), (W' : Set W) = {w}ᶜ → ∀ (αW' : W'.toScheme ⟶ W'.toScheme), αW' ≫ W'.ι = W'.ι ≫ αW →
  ∀ a : EtaleHypercohomology (done Λ W'.toScheme) ((2 * m - 1 : ℕ) : ℤ), ∃ b : EtaleHypercohomology (done Λ W) ((2 * m - 1 : ℕ) : ℤ),
    puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) a - a = puL Λ W'.ι ((2 * m - 1 : ℕ) : ℤ) b

def DoublePointInertiaCharZeroOdd : Prop := ∀ l : ℕ, l ≠ 2 → DoublePointInertiaCharZeroAt l

def DworkLocalInertiaReductionCharZero : Prop := ∀ (l : ℕ) [Fact l.Prime], DoublePointInertiaCharZeroAt l → LocalCokernelEtaleExcision → DworkEquivariantMorseCharts → DworkLocalInertiaTrivialAt l

end DworkFamily.DworkPicardLefschetz
end
end
