import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.PadicDivisibleClassesFinite

noncomputable section

namespace PadicSections
namespace V

open B

def DegreeOnePlacesInjectPic : Prop :=
  ∀ (K FK : Type) [Field K] [Field FK] [Algebra K FK], IsFunField K FK → ∀ g : ℕ,
    IsGenus K FK (g : ℤ) → 1 ≤ g → ∀ P Q : HPlace K FK, P.deg = 1 → Q.deg = 1 →
      Finsupp.single P (1 : ℤ) - Finsupp.single Q 1 ∈ Prin K FK → P = Q

def CompletionAtPlaceOverPrime : Prop :=
  ∀ (K FK : Type) [Field K] [NumberField K] [Field FK] [Algebra K FK], IsFunField K FK →
    ∀ g : ℕ, IsGenus K FK (g : ℤ) → (∃ V : HPlace K FK, V.deg = 1) → ∀ (p : ℕ) [Fact p.Prime],
    ∃ (E' FE' : Type) (_ : Field E') (_ : Algebra ℚ_[p] E') (_ : FiniteDimensional ℚ_[p] E')
      (_ : Field FE') (_ : Algebra E' FE'), IsFunField E' FE' ∧ IsGenus E' FE' (g : ℤ) ∧
      ∃ (π : HPlace K FK → HPlace E' FE') (φ : HDiv K FK →+ HDiv E' FE'),
        (∀ P : HPlace K FK, P.deg = 1 →
          (π P).deg = 1 ∧ φ (Finsupp.single P 1) = Finsupp.single (π P) 1) ∧
        (∀ P Q : HPlace K FK, P.deg = 1 → Q.deg = 1 → π P = π Q → P = Q) ∧
        (∀ D : HDiv K FK, (φ D).deg = D.deg) ∧ ∀ D ∈ Prin K FK, φ D ∈ Prin E' FE'

def KummerDescentNumberField : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : ℕ, IsGenus L FL (g : ℤ) → 2 ≤ g →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → Function.Injective pt →
    ∀ G : Subgroup (AbsGaloisGroup L), IsOpen (G : Set (AbsGaloisGroup L)) →
    ∃ (K FK : Type) (_ : Field K) (_ : NumberField K) (_ : Field FK) (_ : Algebra K FK),
      IsFunField K FK ∧ IsGenus K FK (g : ℤ) ∧ ∃ P : ℕ → HPlace K FK,
        (∀ i, (P i).deg = 1) ∧ Function.Injective P ∧
        ∀ i i', (∃ f : TowGrp L F E p, ∀ γ ∈ G, c i' γ = f⁻¹ * c i γ * α γ f) →
          ∀ n : ℕ, ∃ b : HDiv K FK, b.deg = 0 ∧
            Finsupp.single (P i') 1 - Finsupp.single (P i) 1 - p ^ n • b ∈ Prin K FK

section Deg
variable {K FK : Type} [Field K] [Field FK] [Algebra K FK]

theorem degHom_single_one (P : HPlace K FK) :
    degHom K FK (Finsupp.single P 1) = (P.deg : ℤ) := by
  show HDiv.deg (Finsupp.single P (1 : ℤ)) = _
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem single_sub_single_mem_degreeZero {P Q : HPlace K FK} (hP : P.deg = 1) (hQ : Q.deg = 1) :
    (Finsupp.single P (1 : ℤ) - Finsupp.single Q 1) ∈ DegreeZeroDivisors K FK := by
  show _ ∈ (degHom K FK).ker
  rw [AddMonoidHom.mem_ker, map_sub, degHom_single_one, degHom_single_one, hP, hQ, sub_self]

end Deg

theorem towerKummerDivisibility_of_descent_completion (hG : KummerDescentNumberField) (hL : CompletionAtPlaceOverPrime) (hI : DegreeOnePlacesInjectPic)
    (hF : KummerPicZeroDivisibleFiniteOfPoint) : TowerKummerDivisibility := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 g hg hg2 V₀ W₀ s₀ pt W s α c hPts hinj G hGo
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, FK, _, _, _, _, hFK, hgK, P, hP1, hPinj, apply_eq_root_pow_mul⟩ :=
    hG L FL F E hT p hp hp2 g hg hg2 V₀ W₀ s₀ pt W s α c hPts hinj G hGo
  obtain ⟨E', FE', _, _, _, _, _, hFE, hgE, π, φ, hπ, hπinj, hdeg, hprin⟩ :=
    hL K FK hFK g hgK ⟨P 0, hP1 0⟩ p
  have hQ1 : ∀ i, (π (P i)).deg = 1 := fun i => (hπ _ (hP1 i)).1
  let dv : ℕ → DegreeZeroDivisors E' FE' := fun i =>
    ⟨Finsupp.single (π (P i)) 1 - Finsupp.single (π (P 0)) 1, single_sub_single_mem_degreeZero (hQ1 i) (hQ1 0)⟩
  refine ⟨PicardZero E' FE', inferInstance, fun i => (QuotientAddGroup.mk (dv i) : PicardZero E' FE'),
    ?_, ?_, ?_⟩
  · intro i j hij
    have h := (QuotientAddGroup.eq).1 hij
    rw [AddSubgroup.mem_addSubgroupOf] at h
    have h' : Finsupp.single (π (P j)) (1 : ℤ) - Finsupp.single (π (P i)) 1 ∈ Prin E' FE' := by
      have e : ((-dv i + dv j : DegreeZeroDivisors E' FE') : HDiv E' FE') =
          Finsupp.single (π (P j)) (1 : ℤ) - Finsupp.single (π (P i)) 1 := by
        simp only [dv, AddSubgroup.coe_add, AddSubgroup.coe_neg]
        abel
      rw [← e]; exact h
    have hg1 : 1 ≤ g := by omega
    exact (hPinj (hπinj _ _ (hP1 j) (hP1 i) (hI E' FE' hFE g hgE hg1 _ _ (hQ1 j) (hQ1 i) h'))).symm
  · refine (hF p E' FE' hFE ⟨π (P 0), hQ1 0⟩).subset ?_
    intro a ha
    refine Set.mem_iInter.2 fun n => ?_
    obtain ⟨a', e⟩ := ha n
    exact ⟨a', e.symm⟩
  · intro i i' hc n
    obtain ⟨b, hb0, hb⟩ := apply_eq_root_pow_mul i i' hc n
    have hb' : φ b ∈ DegreeZeroDivisors E' FE' := by
      show _ ∈ (degHom E' FE').ker
      rw [AddMonoidHom.mem_ker]
      show HDiv.deg (φ b) = 0
      rw [hdeg]; exact hb0
    refine ⟨QuotientAddGroup.mk (⟨φ b, hb'⟩ : DegreeZeroDivisors E' FE'), ?_⟩
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have hm := hprin _ hb
    rw [map_sub, map_sub, map_nsmul, (hπ _ (hP1 i')).2, (hπ _ (hP1 i)).2] at hm
    have e : ((-(dv i' - dv i) + p ^ n • (⟨φ b, hb'⟩ : DegreeZeroDivisors E' FE') : DegreeZeroDivisors E' FE') : HDiv E' FE') =
        -(Finsupp.single (π (P i')) 1 - Finsupp.single (π (P i)) 1 - p ^ n • φ b) := by
      simp only [dv, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_sub,
        AddSubgroup.coe_nsmul]
      abel
    rw [e]
    exact (Prin E' FE').neg_mem hm

end V
end PadicSections
