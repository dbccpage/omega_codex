import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.KummerStep
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace

noncomputable section

namespace PadicSections
namespace V

open B

def HasGoodReductionOverPrime (p : ℕ) (L FL F : Type) [Field L] [Field FL] [Field F] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] (g : ℕ) : Prop :=
  ∃ act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F,
    (∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z)) ∧
    (∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f) ∧
    (∀ (γ γ' : AbsGaloisGroup L) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) ∧
    CutGood p L F act g

def FixedPicClasses {L F : Type} [Field L] [Field F] [Algebra (AlgebraicClosure L) F]
    (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F) (H : Subgroup (AbsGaloisGroup L)) :
    AddSubgroup (PicardZero (AlgebraicClosure L) F) where
  carrier := {x | ∀ γ ∈ H, PicardZero.push placeDegreeAutInvariant_holds (act γ) x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {a b} ha hb γ hγ => by
    rw [map_add, ha γ hγ, hb γ hγ]
  neg_mem' := fun {a} ha γ hγ => by
    rw [map_neg, ha γ hγ]

def TowerKummerGoodReduction : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : ℕ, IsGenus L FL (g : ℤ) → 2 ≤ g →
    HasGoodReductionOverPrime p L FL F g →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → Function.Injective pt →
      KummerConjSectionsAbelJacobiDivisible p L (TowGrp L F E p) α c

def KummerDescentFixedClasses : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : ℕ, IsGenus L FL (g : ℤ) → 2 ≤ g →
    ∀ act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F,
    (∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z)) →
    (∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f) →
    (∀ (γ γ' : AbsGaloisGroup L) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → Function.Injective pt →
    ∀ G : Subgroup (AbsGaloisGroup L), IsOpen (G : Set (AbsGaloisGroup L)) →
    ∃ G' : Subgroup (AbsGaloisGroup L), G' ≤ G ∧ IsOpen (G' : Set (AbsGaloisGroup L)) ∧
      ∃ (y : ℕ → HPlace (AlgebraicClosure L) F) (d : ℕ → PicardZero (AlgebraicClosure L) F),
        (∀ i, (y i).deg = 1) ∧ Function.Injective y ∧
        (∀ i, ∃ hD : Finsupp.single (y i) (1 : ℤ) - Finsupp.single (y 0) 1 ∈
            DegreeZeroDivisors (AlgebraicClosure L) F, d i = QuotientAddGroup.mk ⟨_, hD⟩) ∧
        (∀ i, d i ∈ FixedPicClasses act G') ∧
        ∀ i i', (∃ f : TowGrp L F E p, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f) →
          ∀ n : ℕ, ∃ b ∈ FixedPicClasses act G', d i' - d i = p ^ n • b

def FixedClassesFinitenessGoodReduction : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ (p : ℕ), p.Prime → ∀ (g : ℕ) (act : AbsGaloisGroup L → ConstantPreservingAut₃ (AlgebraicClosure L) F),
    (∀ (γ : AbsGaloisGroup L) (z : AlgebraicClosure L),
      (act γ).σ (algebraMap (AlgebraicClosure L) F z) = algebraMap (AlgebraicClosure L) F (γ z)) →
    (∀ (γ : AbsGaloisGroup L) (f : FL), (act γ).σ (algebraMap FL F f) = algebraMap FL F f) →
    (∀ (γ γ' : AbsGaloisGroup L) (f : F), (act (γ * γ')).σ f = (act γ).σ ((act γ').σ f)) →
    ∀ (O : ValuationSubring (AlgebraicClosure L)) (Fb : Type) [Field Fb]
      [Algebra (IsLocalRing.ResidueField O) Fb] (G : GoodRed (AlgebraicClosure L) O F Fb),
    O.valuation (p : AlgebraicClosure L) < 1 → G.genus = (g : ℤ) → G.NoDefect →
    ∀ U : Subgroup (AbsGaloisGroup L), IsOpen (U : Set (AbsGaloisGroup L)) →
    (∀ γ ∈ U, (∀ z : AlgebraicClosure L, z ∈ O ↔ γ z ∈ O) → ∀ f : F, f ∈ G.A ↔ (act γ).σ f ∈ G.A) →
    ∀ G' : Subgroup (AbsGaloisGroup L), G' ≤ U → IsOpen (G' : Set (AbsGaloisGroup L)) →
      {a : FixedPicClasses act G' | ∀ n : ℕ, ∃ a', a = p ^ n • a'}.Finite

theorem towerKummerGoodReduction_of_fixedClassesFiniteness (hG : KummerDescentFixedClasses) (hI : DegreeOnePlacesInjectPic) (hF : FixedClassesFinitenessGoodReduction) :
    TowerKummerGoodReduction := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 g hg hg2 hgood V₀ W₀ s₀ pt W s α c hPts hinj G hGo
  obtain ⟨act, ha1, ha2, ha3, O, Fb, _, _, GR, hvp, hgen, hND, U, hUo, hU⟩ := hgood
  have hGUo : IsOpen ((G ⊓ U : Subgroup (AbsGaloisGroup L)) : Set (AbsGaloisGroup L)) := by
    rw [Subgroup.coe_inf]; exact hGo.inter hUo
  obtain ⟨G', hG'le, hG'o, y, d, hy1, hyinj, hd, hfix, hkum⟩ :=
    hG L FL F E hT p hp hp2 g hg hg2 act ha1 ha2 ha3 V₀ W₀ s₀ pt W s α c hPts hinj (G ⊓ U) hGUo
  have hG'U : G' ≤ U := fun γ hγ => (Subgroup.mem_inf.1 (hG'le hγ)).2
  have hgF : IsGenus (AlgebraicClosure L) F (g : ℤ) := hgen ▸ GR.genus_F
  refine ⟨FixedPicClasses act G', inferInstance, fun i => ⟨d i, hfix i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have hdij : d i = d j := congrArg Subtype.val hij
    obtain ⟨hDi, ei⟩ := hd i
    obtain ⟨hDj, ej⟩ := hd j
    rw [ei, ej] at hdij
    have h := (QuotientAddGroup.eq).1 hdij
    rw [AddSubgroup.mem_addSubgroupOf] at h
    have h' : Finsupp.single (y j) (1 : ℤ) - Finsupp.single (y i) 1 ∈
        Prin (AlgebraicClosure L) F := by
      have e : ((-(⟨_, hDi⟩ : DegreeZeroDivisors (AlgebraicClosure L) F) + ⟨_, hDj⟩ :
          DegreeZeroDivisors (AlgebraicClosure L) F) : HDiv (AlgebraicClosure L) F) =
          Finsupp.single (y j) (1 : ℤ) - Finsupp.single (y i) 1 := by
        simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
        abel
      rw [← e]; exact h
    have hg1 : 1 ≤ g := by omega
    exact (hyinj (hI (AlgebraicClosure L) F GR.fun_F g hgF hg1 _ _ (hy1 j) (hy1 i) h')).symm
  · exact hF L FL F E hT p hp g act ha1 ha2 ha3 O Fb GR hvp hgen hND U hUo hU G' hG'U hG'o
  · intro i i' hc n
    obtain ⟨f, hf⟩ := hc
    obtain ⟨b, hb, hbe⟩ := hkum i i' ⟨f, fun γ hγ => hf γ (Subgroup.mem_inf.1 hγ).1⟩ n
    exact ⟨⟨b, hb⟩, Subtype.ext hbe⟩

end V
end PadicSections
