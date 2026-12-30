import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FixedDivisibleClassesFinite
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

def FixedDiscBaseExists : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)
      (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) [Field Fb]
      [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb),
    O.valuation (p : AlgebraicClosure L) < 1 → G.genus = (g : ℤ) → G.NoDefect →
    ∀ U : Subgroup (AbsGaloisGroup L), IsCompatibleConstantsAction FL act G U →
    ∀ (h : G.DegreeOnePlaceReductionUnique)
      (_hd : ∀ D ∈ DegreeZeroDivisors (AlgebraicClosure L) F,
        G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
      (_hp : ∀ D ∈ Prin (AlgebraicClosure L) F,
        G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb),
    ∀ G' : Subgroup (AbsGaloisGroup L), G' ≤ U → IsOpen (G' : Set (AbsGaloisGroup L)) →
      ∃ G'' : Subgroup (AbsGaloisGroup L), G'' ≤ G' ∧ IsOpen (G'' : Set (AbsGaloisGroup L)) ∧
        ∃ (P0 : Fin g → HPlace (AlgebraicClosure L) F) (hP0 : ∀ i, (P0 i).deg = 1)
          (t : Fin g → F), IsNonspecialDiscBase G h g P0 hP0 t ∧
          ∀ γ ∈ G'', ∀ i, HPlace.push (act γ) (P0 i) = P0 i ∧ (act γ).σ (t i) = t i

def FixedClassCoordinateOrbits : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)
      (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) [Field Fb]
      [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb),
    O.valuation (p : AlgebraicClosure L) < 1 → G.genus = (g : ℤ) → G.NoDefect →
    ∀ U : Subgroup (AbsGaloisGroup L), IsCompatibleConstantsAction FL act G U →
    ∀ (h : G.DegreeOnePlaceReductionUnique)
      (hd : ∀ D ∈ DegreeZeroDivisors (AlgebraicClosure L) F,
        G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
      (hp : ∀ D ∈ Prin (AlgebraicClosure L) F,
        G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb),
    ∀ G'' : Subgroup (AbsGaloisGroup L), G'' ≤ U → IsOpen (G'' : Set (AbsGaloisGroup L)) →
    ∀ (P0 : Fin g → HPlace (AlgebraicClosure L) F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      IsNonspecialDiscBase G h g P0 hP0 t →
      (∀ γ ∈ G'', ∀ i, HPlace.push (act γ) (P0 i) = P0 i ∧ (act γ).σ (t i) = t i) →
    ∀ c ∈ FixedPicClasses act G'', G.pic0Red2 h hd hp c = 0 →
    ∀ Q : Fin g → HPlace (AlgebraicClosure L) F,
      (∀ i, (Q i).deg = 1 ∧ G.RedAt (Q i) (G.redPt2 h (P0 i) (hP0 i))) →
      (∃ hD : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1)) ∈
          DegreeZeroDivisors (AlgebraicClosure L) F, c = DegreeZeroClass ⟨_, hD⟩) →
      ∃ x : Fin g → AlgebraicClosure L, (∀ i, IsValueAtPlace (Q i) (t i) (x i)) ∧
        (∀ i, O.valuation (x i) < 1) ∧
        ∀ i, ∃ S : Finset (AlgebraicClosure L), S.card ≤ g ∧ ∀ γ ∈ G'', γ (x i) ∈ S

def BoundedConjugatesValuationBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ), p.Prime →
    ∀ O : ValuationSubring (AlgebraicClosure L), O.valuation (p : AlgebraicClosure L) < 1 →
    ∀ H : Subgroup (AbsGaloisGroup L), IsOpen (H : Set (AbsGaloisGroup L)) → ∀ n : ℕ,
      ∃ θ : AlgebraicClosure L, θ ≠ 0 ∧ O.valuation θ < 1 ∧
        ∀ x : AlgebraicClosure L, O.valuation x < 1 →
          (∃ S : Finset (AlgebraicClosure L), S.card ≤ n ∧ ∀ γ ∈ H, γ x ∈ S) →
          O.valuation x ≤ O.valuation θ

def DiscParameterZeroUnique : Prop :=
  ∀ (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (F : Type) [Field F] [Algebra Ω F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G Ω O → ∀ (G : GoodRed Ω O F Fb), G.NoDefect → ∀ (h : G.DegreeOnePlaceReductionUnique)
    (P0 : HPlace Ω F) (hP0 : P0.deg = 1) (t : F), t ∈ G.discRing2 (G.redPt2 h P0 hP0) →
    IsUnif (G.redPt2 h P0 hP0) (G.red t) → IsValueAtPlace P0 t 0 →
    ∀ Q : HPlace Ω F, Q.deg = 1 → G.RedAt Q (G.redPt2 h P0 hP0) → IsValueAtPlace Q t 0 → Q = P0

theorem fixedClassesTrivialReductionSmall_of_orbits (hC : ValuationRingRankOneResidueAlgClosed) (hR : ReductionKernelRepAlgClosed) (hB : FixedDiscBaseExists)
    (hO : FixedClassCoordinateOrbits) (hV : BoundedConjugatesValuationBound) (hZ : DiscParameterZeroUnique) :
    FixedClassesTrivialReductionSmall := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hTw p hp g act O Fb _ _ G hvp hgen hND U hset h hd hpr
    G' hG'U hG'o
  have hcl := hC L FL F E hTw p hp g act O Fb G hvp hgen hND U hset
  obtain ⟨G'', hle, hopen, P0, hP0, t, hBase, hfix⟩ :=
    hB L FL F E hTw p hp g act O Fb G hvp hgen hND U hset h hd hpr G' hG'U hG'o
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hV L p hp O hvp G'' hopen g
  refine ⟨G'', hle, hopen, g, P0, hP0, t, hBase, θ, hθ0, hθ1, fun c hc hred => ?_⟩
  obtain ⟨Q, ⟨hQ, hQc⟩, -⟩ := hR (AlgebraicClosure L) O F Fb inferInstance (by have := hcl.2.2.2.1; infer_instance) hcl G
    hND h g P0 hP0 t hBase.1 hBase.2.1 hBase.2.2.1 hBase.2.2.2.1 hBase.2.2.2.2.1
    hBase.2.2.2.2.2 hd hpr c hred
  obtain ⟨x, hx, hx1, hxS⟩ := hO L FL F E hTw p hp g act O Fb G hvp hgen hND U hset h hd hpr
    G'' (le_trans hle hG'U) hopen P0 hP0 t hBase hfix c hc hred Q hQ hQc
  refine ⟨Q, x, hQ, hQc, hx, fun i => hθ (x i) (hx1 i) (hxS i), fun h0 => ?_⟩
  have hQP : Q = P0 := by
    funext i
    refine hZ (AlgebraicClosure L) O F Fb hcl G hND h (P0 i) (hP0 i) (t i) (hBase.2.2.1 i)
      (hBase.2.2.2.1 i) (hBase.2.2.2.2.1 i) (Q i) (hQ i).1 (hQ i).2 ?_
    have := hx i
    rwa [h0 i] at this
  obtain ⟨hD, hcD⟩ := hQc
  rw [hcD]
  subst hQP
  have h00 : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (Q i) 1)) = 0 := by simp
  show QuotientAddGroup.mk _ = 0
  rw [show (⟨_, hD⟩ : DegreeZeroDivisors (AlgebraicClosure L) F) = 0 from Subtype.ext h00]
  rfl

end V
end G
end PadicSections

end
