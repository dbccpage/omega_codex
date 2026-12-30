import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing

noncomputable section

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

section Voc
variable {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {F : Type} [Field F] [Algebra Ω F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def IsNonspecialDiscBase (G : GoodRed Ω O F Fb) (h : G.DegreeOnePlaceReductionUnique) (g : ℕ)
    (P0 : Fin g → HPlace Ω F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F) : Prop :=
  Function.Injective (fun i => G.redPt2 h (P0 i) (hP0 i)) ∧
    Module.finrank (IsLocalRing.ResidueField O)
      (LSp (∑ i, Finsupp.single (G.redPt2 h (P0 i) (hP0 i)) (1 : ℤ))) = 1 ∧
    (∀ i, t i ∈ G.discRing2 (G.redPt2 h (P0 i) (hP0 i))) ∧
    (∀ i, IsUnif (G.redPt2 h (P0 i) (hP0 i)) (G.red (t i))) ∧ (∀ i, IsValueAtPlace (P0 i) (t i) 0) ∧
    (G.genus : ℤ) = g

def TrivialReductionClassesSmall (G : GoodRed Ω O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors Ω F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin Ω F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (A : AddSubgroup (PicardZero Ω F)) : Prop :=
  ∃ (g : ℕ) (P0 : Fin g → HPlace Ω F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
    IsNonspecialDiscBase G h g P0 hP0 t ∧ ∃ θ : Ω, θ ≠ 0 ∧ O.valuation θ < 1 ∧
    ∀ c ∈ A, G.pic0Red2 h hd hp c = 0 →
      ∃ (Q : Fin g → HPlace Ω F) (x : Fin g → Ω),
        (∀ i, (Q i).deg = 1 ∧ G.RedAt (Q i) (G.redPt2 h (P0 i) (hP0 i))) ∧
        (∃ hD : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1)) ∈ DegreeZeroDivisors Ω F,
          c = DegreeZeroClass ⟨_, hD⟩) ∧
        (∀ i, IsValueAtPlace (Q i) (t i) (x i)) ∧ (∀ i, O.valuation (x i) ≤ O.valuation θ) ∧
        ((∀ i, x i = 0) → c = 0)

end Voc

def IsCompatibleConstantsAction {L : Type} (FL : Type) {F : Type} [Field L] [Field FL] [Field F] [Algebra (AlgebraicClosure L) F]
    [Algebra FL F] (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)
    {O : ValuationSubring (AlgebraicClosure L)} {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb)
    (U : Subgroup (AbsGaloisGroup L)) : Prop :=
  (∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z)) ∧
    (∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f) ∧
    (∀ (γ γ' : AbsGaloisGroup L) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
    IsOpen (U : Set (AbsGaloisGroup L)) ∧
    ∀ γ ∈ U, (∀ z : AlgebraicClosure L, z ∈ O ↔ γ z ∈ O) → ∀ f : F, f ∈ G.A ↔ (act γ).σ f ∈ G.A

def DegreeZeroReductionExists : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)
      (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) [Field Fb]
      [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb),
    O.valuation (p : AlgebraicClosure L) < 1 → G.genus = (g : ℤ) → G.NoDefect →
    ∀ U : Subgroup (AbsGaloisGroup L), IsCompatibleConstantsAction FL act G U →
    ∃ h : G.DegreeOnePlaceReductionUnique, (∀ D ∈ DegreeZeroDivisors (AlgebraicClosure L) F,
        G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb) ∧
      ∀ D ∈ Prin (AlgebraicClosure L) F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb

def ValuationRingRankOneResidueAlgClosed : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F)
      (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) [Field Fb]
      [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb),
    O.valuation (p : AlgebraicClosure L) < 1 → G.genus = (g : ℤ) → G.NoDefect →
    ∀ U : Subgroup (AbsGaloisGroup L), IsCompatibleConstantsAction FL act G U →
    ClosedRk1G (AlgebraicClosure L) O

def FixedClassesReductionFinite : Prop :=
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
    ∀ G' : Subgroup (AbsGaloisGroup L), G' ≤ U → IsOpen (G' : Set (AbsGaloisGroup L)) →
      (G.pic0Red2 h hd hp '' (FixedPicClasses act G' : Set (PicardZero (AlgebraicClosure L) F))).Finite

def FixedClassesTrivialReductionSmall : Prop :=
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
    ∀ G' : Subgroup (AbsGaloisGroup L), G' ≤ U → IsOpen (G' : Set (AbsGaloisGroup L)) →
      ∃ G'' : Subgroup (AbsGaloisGroup L), G'' ≤ G' ∧ IsOpen (G'' : Set (AbsGaloisGroup L)) ∧
        TrivialReductionClassesSmall G h hd hp (FixedPicClasses act G'')

def SmallDivisibleClassesTrivial : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (F : Type) [Field F]
    [Algebra Ω F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G Ω O → O.valuation (p : Ω) < 1 → ∀ (G : GoodRed Ω O F Fb), G.NoDefect →
    ∀ (h : G.DegreeOnePlaceReductionUnique)
      (hd : ∀ D ∈ DegreeZeroDivisors Ω F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
      (hp : ∀ D ∈ Prin Ω F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
      (A : AddSubgroup (PicardZero Ω F)), TrivialReductionClassesSmall G h hd hp A →
    ∀ c ∈ A, G.pic0Red2 h hd hp c = 0 →
      (∀ n : ℕ, ∃ z ∈ A, G.pic0Red2 h hd hp z = 0 ∧ c = p ^ n • z) → c = 0

theorem fix_monoG {L F : Type} [Field L] [Field F] [Algebra (AlgebraicClosure L) F]
    (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F) {H H' : Subgroup (AbsGaloisGroup L)} (hH : H ≤ H') :
    FixedPicClasses act H' ≤ FixedPicClasses act H :=
  fun _ hx γ hγ => hx γ (hH hγ)

theorem fixedClassesFinitenessGoodReduction_of_small (hR : DegreeZeroReductionExists) (hC : ValuationRingRankOneResidueAlgClosed) (hS1 : FixedClassesReductionFinite)
    (hS2 : FixedClassesTrivialReductionSmall) (hD : SmallDivisibleClassesTrivial) (hT : PicZeroTorsionRank.{0}) :
    FixedClassesFinitenessGoodReduction := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hTw p hp g act ha1 ha2 ha3 O Fb _ _ G hvp hgen hND U hUo hU
    G' hG'U hG'o
  have hset : IsCompatibleConstantsAction FL act G U := ⟨ha1, ha2, ha3, hUo, hU⟩
  obtain ⟨h, hd, hpr⟩ := hR L FL F E hTw p hp g act O Fb G hvp hgen hND U hset
  have hcl := hC L FL F E hTw p hp g act O Fb G hvp hgen hND U hset
  obtain ⟨G'', hG''le, hG''o, hsmall⟩ :=
    hS2 L FL F E hTw p hp g act O Fb G hvp hgen hND U hset h hd hpr G' hG'U hG'o
  have hfin := hS1 L FL F E hTw p hp g act O Fb G hvp hgen hND U hset h hd hpr G''
    (le_trans hG''le hG'U) hG''o
  set r := G.pic0Red2 h hd hpr with hr
  set H := (FixedPicClasses act G'').map r with hH
  have hHfin : Finite H := by
    have : ((H : Set _)) = r '' (FixedPicClasses act G'' : Set _) := AddSubgroup.coe_map _ _
    exact (this ▸ hfin).to_subtype
  set h' := Nat.card H with hh'
  have hh'pos : 0 < h' := Nat.card_pos
  have hkill : ∀ x ∈ FixedPicClasses act G'', r (h' • x) = 0 := by
    intro x hx
    have hm : r x ∈ H := AddSubgroup.mem_map_of_mem _ hx
    have := card_nsmul_eq_zero' (G := H) (x := ⟨r x, hm⟩)
    rw [map_nsmul]
    exact congrArg Subtype.val this
  have hsub : FixedPicClasses act G' ≤ FixedPicClasses act G'' := fix_monoG act hG''le
  have hgF : IsGenus (AlgebraicClosure L) F (g : ℤ) := hgen ▸ G.genus_F
  have hN : ((h' : ℕ) : AlgebraicClosure L) ≠ 0 := Nat.cast_ne_zero.2 hh'pos.ne'
  obtain ⟨eT⟩ := hT (AlgebraicClosure L) F G.fun_F g hgF h' hh'pos hN
  have hTf : (Pic0Tors (AlgebraicClosure L) F h' : Set (PicardZero (AlgebraicClosure L) F)).Finite := by
    have : Finite (Pic0Tors (AlgebraicClosure L) F h') := Finite.of_equiv _ eT.toEquiv.symm
    exact Set.toFinite _
  refine (hTf.preimage Subtype.val_injective.injOn).subset ?_
  intro a ha
  show (h' • (a : PicardZero (AlgebraicClosure L) F)) = 0
  refine hD p hp (AlgebraicClosure L) O F Fb hcl hvp G hND h hd hpr _ hsmall _
    (AddSubgroup.nsmul_mem _ (hsub a.2) _) (hkill _ (hsub a.2)) ?_
  intro n
  obtain ⟨a', e⟩ := ha n
  refine ⟨h' • (a' : PicardZero (AlgebraicClosure L) F), AddSubgroup.nsmul_mem _ (hsub a'.2) _,
    hkill _ (hsub a'.2), ?_⟩
  rw [e]
  simp only [AddSubgroup.coe_nsmul]
  rw [smul_comm]

end V
end G
end PadicSections
