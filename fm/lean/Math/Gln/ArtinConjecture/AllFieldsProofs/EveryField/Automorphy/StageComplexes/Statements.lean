import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule ThetaMeasures.EfAuto.CharacteristicZeroChains
namespace ArtinAllFieldsProofs.EfAuto.StageDecomposition
def toEnd {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] (h : ArtinAllFields.Ch.IsDifferentialGraded R M) (f : M →ₗ[R] M) :
    CategoryTheory.End (h.cx : ArtinAllFields.OperatorCalculus.Cx R) := h.toHom h f
def DGHomotopyOnComplex : Prop := ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [ArtinAllFields.Ch.DifferentialGrading M] (h : ArtinAllFields.Ch.IsDifferentialGraded R M)
  (I : Type) (a : I → Module.End R M), (∀ i, ArtinAllFields.Ch.IsHom 0 (a i)) → ∀ (u : FreeAlgebra R I) (k : ℤ),
  IsNullHomotopicAt (FreeAlgebra.lift R a u) k → NullAt (FreeAlgebra.lift R (fun i => toEnd h (a i)) u) (-k)
def S2IsoNull : Prop := ∀ (R : Type) [CommRing R] (Y Z : ArtinAllFields.OperatorCalculus.Cx R) (e : Y ≅ Z) (I : Type) (f : I → End Y) (g : I → End Z),
  (∀ i, e.inv ≫ f i ≫ e.hom = g i) → ∀ (u : FreeAlgebra R I) (k : ℤ),
  NullAt (FreeAlgebra.lift R f u) k → NullAt (FreeAlgebra.lift R g u) k
def graphC (p : ℕ) (K : Type) [Field K] [NumberField K] (N : ℕ) (R : Type) [CommRing R] (J : Subgroup (ArtinAllFields.Cx.GA K N)) :
    Set (ArtinAllFields.Cx.GA K N × J × R) :=
  {b | ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p K) b.1 = (b.2.1 : ArtinAllFields.Cx.GA K N) ∧ b.2.2 = 1}

def S2Coef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (N : ℕ) (R : Type) [CommRing R]
  (J : Subgroup (ArtinAllFields.Cx.GA K N)), ArtinAllFields.Cx.IsLev p (ArtinAllFields.Cx.wild p K) → Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p K) J →
  ∀ (W : Rep.{0} R J), Sh.IsSmoothRep W → Module.Finite R W →
  ArtinAllFields.Cx.coef (ArtinAllFields.Cx.wild p K) (ArtinAllFields.Cx.cong p K N) (Sh.indSub (graphC p K N R J) W) = compactIndMaximalTame p K N (ArtinAllFields.Cx.wild p K) J W

def S2Bridge : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev) (R : Type) [CommRing R]
  (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J →
  ∀ (W : Rep.{0} R J), Sh.IsSmoothRep W → Module.Finite R W →
  ∃ e : wildLevelComplex 𝔫 R J W ≅ ((ArtinAllFields.Cx.Side.valid_sys (A := ∅) 𝔫.X
      (π := Sh.indSub (graphC p (UnderlyingNumberField 𝔫) D.N R J) W) (S := ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) (U := ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N)).isDifferentialGraded₂.cx : ArtinAllFields.OperatorCalculus.Cx R),
    ∀ i : FixedTameHeckeIndex S, e.inv ≫ stageHecke 𝔫 S R J W i ≫ e.hom =
      toEnd (ArtinAllFields.Cx.Side.valid_sys (A := ∅) 𝔫.X (π := Sh.indSub (graphC p (UnderlyingNumberField 𝔫) D.N R J) W)
        (S := ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) (U := ArtinAllFields.Cx.cong p (UnderlyingNumberField 𝔫) D.N)).isDifferentialGraded₂
        (ArtinAllFields.Cx.hecke (Sh.FieldType₂.under 𝔫.fld i.1.1) i.2 _)

def S2StageJ : Prop := S2Coef → S2Bridge → DGHomotopyOnComplex → S2IsoNull → ThetaMeasures.EfAuto.CharacteristicZeroChains.S2Stage
end ArtinAllFieldsProofs.EfAuto.StageDecomposition
