import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.StatementsClosedConstants
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.LiftsOfAutomorphisms
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionOnCharacters

noncomputable section

namespace PadicSections
namespace V

open B K.InertiaActionGluing

def TowRes_GoodAt2 {L FL F : Type} [Field L] [Field FL] [Field F] [Algebra FL F]
    [Algebra (AlgebraicClosure L) F] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) {O : ValuationSubring (AlgebraicClosure L)}
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed (AlgebraicClosure L) O F Fb) : Prop :=
  IsClosureValuationRingOfEmbedding j O ∧ (∃ x : FL, G.NoDefectBy (algebraMap FL F x)) ∧
    IntermediateField.adjoin (IsLocalRing.ResidueField O)
        (G.red '' (Set.range (algebraMap FL F) ∩ (G.A : Set F))) = ⊤ ∧
    ∀ B : ValuationSubring F, (∀ c, algebraMap (AlgebraicClosure L) F c ∈ B ↔ c ∈ O) →
      (∀ f : FL, algebraMap FL F f ∈ B ↔ algebraMap FL F f ∈ G.A) → B = G.A

def GeometricGaussRingStable : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ g ∈ PlaceDecompositionGroup₃ j, ∀ σ : F ≃+* F,
      (∀ c, σ (algebraMap (AlgebraicClosure L) F c) = algebraMap (AlgebraicClosure L) F (g c)) →
      (∀ a : FL, σ (algebraMap FL F a) = algebraMap FL F a) → ∀ x, σ x ∈ G.A ↔ x ∈ G.A

def GeometricGaussExtensionUnique : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ U₁ U₂ : ValuationSubring (TowerField₂ L F E p), U₁.comap (algebraMap F (TowerField₂ L F E p)) = G.A →
      U₂.comap (algebraMap F (TowerField₂ L F E p)) = G.A → U₁ = U₂

def GeometricGaussResidueFaithful : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ U : ValuationSubring (TowerField₂ L F E p), U.comap (algebraMap F (TowerField₂ L F E p)) = G.A →
      TowResU_Stab U → TowerGroupFaithfulOnResidues U

def GeometricInertiaSectionResidueTrivial : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure L →+* PadicAlgCl q), q ≠ p →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) (_ : Field Fb)
      (_ : Algebra (IsLocalRing.ResidueField O) Fb) (G : GoodRed (AlgebraicClosure L) O F Fb),
      TowRes_GoodAt2 (FL := FL) j G →
    ∀ U : ValuationSubring (TowerField₂ L F E p), U.comap (algebraMap F (TowerField₂ L F E p)) = G.A →
      TowResU_Stab U → TowerGroupFaithfulOnResidues U →
    ∀ (V : B.HPlace L FL) (W : ValuationSubring (TowerField₂ L F E p))
      (s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
      V.deg = 1 → TowOver p V W → TowIsSec (FL := FL) p s W →
      ∀ g ∈ PlaceDecompositionGroup₃ j, ActsAsResiduePower 1 j g → (∀ a, s g a ∈ U ↔ a ∈ U) → ActsTriviallyOnResidueField U (s g)

theorem geometricTowerValuationRingExists_of_gaussRing (hE : GeometricGaussRingStable) (hU : GeometricGaussExtensionUnique) (hF : GeometricGaussResidueFaithful)
    (hT : GeometricInertiaSectionResidueTrivial) : GeometricTowerValuationRingExists := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hH p hp hp2 q hq j hqp hG
  obtain ⟨O, hO, Fb, _, _, G, hx, hgen, huniq⟩ := hG
  have hGA : TowRes_GoodAt2 (FL := FL) j G := ⟨hO, hx, hgen, huniq⟩
  have hK := hE L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA
  obtain ⟨U, hUc⟩ := K.S3SpecCut.pointExtensionExists_holds F (TowerField₂ L F E p) G.A
  have hS : TowResU_Stab U := by
    intro φ a
    have e := hU L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA
      (U.comap (φ.toRingEquiv : TowerField₂ L F E p →+* TowerField₂ L F E p)) U (by
        rw [← hUc]
        ext x
        simp only [ValuationSubring.mem_comap]
        show φ (algebraMap F (TowerField₂ L F E p) x) ∈ U ↔ _
        rw [φ.commutes]) hUc
    have := congrArg (fun B : ValuationSubring (TowerField₂ L F E p) => a ∈ B) e
    simpa using this
  have hFa := hF L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA U hUc hS
  refine ⟨U, hS, hFa, fun V W s hV1 hW hs g hg hpw => ?_⟩
  have hk1 := TowSecKeep_keep hH (hs g).1
  have hk2 := TowSecKeep_keep hH (TowSecKeep_lifts_symm (hs g).1)
  let σ : F ≃+* F := K.InvolutionKummerRestriction.restr (s g) hk1 hk2
  have hσ : ∀ x, algebraMap F (TowerField₂ L F E p) (σ x) = s g (algebraMap F (TowerField₂ L F E p) x) :=
    K.InvolutionKummerRestriction.restr_spec (s g) hk1 hk2
  have hσc : ∀ c, σ (algebraMap (AlgebraicClosure L) F c) =
      algebraMap (AlgebraicClosure L) F (g c) := by
    intro c
    apply (algebraMap F (TowerField₂ L F E p)).injective
    rw [hσ]
    exact (hs g).1.1 c
  have hσa : ∀ a : FL, σ (algebraMap FL F a) = algebraMap FL F a := by
    intro a
    apply (algebraMap F (TowerField₂ L F E p)).injective
    rw [hσ]
    exact (hs g).1.2 a
  have hkeep : ∀ a, s g a ∈ U ↔ a ∈ U := by
    have e := hU L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA
      (U.comap ((s g : TowerField₂ L F E p ≃+* TowerField₂ L F E p) : TowerField₂ L F E p →+* TowerField₂ L F E p)) U (by
        rw [← hUc]
        ext x
        simp only [ValuationSubring.mem_comap]
        show s g (algebraMap F (TowerField₂ L F E p) x) ∈ U ↔ algebraMap F (TowerField₂ L F E p) x ∈ U
        rw [← hσ]
        have h1 : ∀ y : F, algebraMap F (TowerField₂ L F E p) y ∈ U ↔ y ∈ G.A := by
          intro y
          rw [← hUc]
          rfl
        rw [h1, h1]
        exact hK g hg σ hσc hσa x) hUc
    intro a
    have := congrArg (fun B : ValuationSubring (TowerField₂ L F E p) => a ∈ B) e
    simpa using this
  exact ⟨hkeep, hT L FL F E hH p hp hp2 q hq j hqp O Fb _ _ G hGA U hUc hS hFa V W s
    hV1 hW hs g hg hpw hkeep⟩

end V
end PadicSections
