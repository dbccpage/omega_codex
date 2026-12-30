import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V PadicSections.G.V

def NonspecialReducedPointsExist : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique), 0 ≤ G.genus ∧
    ∃ (P : Fin G.genus.toNat → HPlace E F) (hP : ∀ i, (P i).deg = 1),
      Function.Injective (fun i => G.redPt2 h (P i) (hP i)) ∧
      Module.finrank (IsLocalRing.ResidueField O)
        (LSp (∑ i, Finsupp.single (G.redPt2 h (P i) (hP i)) (1 : ℤ))) = 1

def VanishingDiscParameterExists : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
      (hV : V.deg = 1), ∃ t : F, t ∈ G.discRing2 (G.redPt2 h V hV) ∧
      IsUnif (G.redPt2 h V hV) (G.red t) ∧ IsValueAtPlace V t 0

def DiscParameterValueInMaximalIdeal : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
      W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
      ∀ V : HPlace E F, V.deg = 1 → G.RedAt V W →
        ∃ a : E, a ∈ O ∧ O.valuation a < 1 ∧ IsValueAtPlace V t a

def DiscParameterValueInjective : Prop := ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F]
    [Algebra E F] (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O → PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (W : HPlace (IsLocalRing.ResidueField O) Fb),
      W.deg = 1 → ∀ t : F, t ∈ G.discRing2 W → IsUnif W (G.red t) →
      ∀ V V' : HPlace E F, V.deg = 1 → V'.deg = 1 → G.RedAt V W → G.RedAt V' W →
        ∀ a : E, a ∈ O → O.valuation a < 1 → IsValueAtPlace V t a → IsValueAtPlace V' t a → V = V'

theorem reduction_injective_on_torsion_of_kernel_estimate (hNS : NonspecialReducedPointsExist) (hPar : VanishingDiscParameterExists)
    (hVal : DiscParameterValueInMaximalIdeal) (hUni : DiscParameterValueInjective) (hRep : ReductionKernelRepAlgClosed) (hLin : ReductionKernelLinearEstAlgClosed) :
    Api_TorsInj5G.{0} := by
  intro E _ O F _ _ Fb _ _ hC hk hAll G hND h hd hp N hN x hx hred
  have : IsAlgClosed E := hC.1
  obtain ⟨hg0, P, hP, hinj, hl⟩ := hNS E O F Fb hC hk hAll G hND h
  have hgg : (G.genus : ℤ) = ((G.genus.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hg0).symm
  choose t ht1 ht2 ht3 using fun i => hPar E O F Fb hC hk hAll G hND h (P i) (hP i)
  obtain ⟨Q, ⟨hQ, hD, hxD⟩, -⟩ := hRep E O F Fb inferInstance hk hC G hND h _ P hP t hinj hl
    ht1 ht2 ht3 hgg hd hp x hred
  have hW : ∀ i, (G.redPt2 h (P i) (hP i)).deg = 1 := fun i => (h (P i) (hP i)).1.choose_spec.2
  have hPW : ∀ i, G.RedAt (P i) (G.redPt2 h (P i) (hP i)) :=
    fun i => (h (P i) (hP i)).1.choose_spec.1
  choose xs hxs1 hxs2 hxs3 using fun i => hVal E O F Fb hC hk hAll G hND _ (hW i) (t i) (ht1 i)
    (ht2 i) (Q i) (hQ i).1 (hQ i).2
  have hNS' : N • (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P i) 1)) ∈ Prin E F := by
    have h1 : N • x = 0 := hx
    rw [hxD] at h1
    have h2 : (QuotientAddGroup.mk (N • (⟨_, hD⟩ : DegreeZeroDivisors E F)) : PicardZero E F) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact h1
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    simpa using h2
  by_cases hz : ∀ i, xs i = 0
  · have hQP : ∀ i, Q i = P i := fun i =>
      hUni E O F Fb hC hk hAll G hND _ (hW i) (t i) (ht1 i) (ht2 i) (Q i) (P i) (hQ i).1 (hP i)
        (hQ i).2 (hPW i) 0 (zero_mem O) (by simp) (by simpa [hz i] using hxs3 i) (ht3 i)
    rw [hxD]
    have : (⟨_, hD⟩ : DegreeZeroDivisors E F) = 0 := by
      ext1
      simp [hQP]
    rw [this]
    rfl
  · exfalso
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (xs i))
      ⟨j, Finset.mem_univ j⟩
    have hmax' : ∀ i, O.valuation (xs i) ≤ O.valuation (xs i0) := fun i => hmax i (Finset.mem_univ i)
    have hrh0 : xs i0 ≠ 0 := by
      intro h0
      have := hmax' j
      rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact hj this
    have key := hLin E O F Fb inferInstance hk hC G hND h _ P hP t hinj hl ht1 ht2 ht3 1
      (fun _ => (N : ℤ)) (fun _ => Q) (fun _ => xs) 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
      Fin.elim0 Fin.elim0 Fin.elim0 (xs i0) (fun _ i => (hQ i).1) (fun _ i => (hQ i).2)
      (fun _ i => hxs3 i) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) hrh0
      (hxs2 i0) (fun _ i => hmax' i) (fun j => j.elim0) (fun j => j.elim0)
      (by simpa [natCast_zsmul] using hNS') i0
    simp only [Finset.univ_unique, Finset.sum_singleton] at key
    have hNv : O.valuation ((N : ℤ) : E) = 1 := by
      have hmem : ((N : ℤ) : E) = algebraMap O E (N : O) := by simp
      rw [hmem]
      by_contra hne
      have hlt : O.valuation (algebraMap O E (N : O)) < 1 :=
        lt_of_le_of_ne (O.valuation_le_one (N : O)) hne
      have hlt' : O.valuation (((N : O)) : E) < 1 := hlt
      rw [← ValuationSubring.valuation_lt_one_iff] at hlt'
      apply hN
      rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
      exact hlt'
    rw [map_mul, hNv, one_mul, pow_two] at key
    have hpos : O.valuation (xs i0) ≠ 0 := by simpa using hrh0
    have hlt : O.valuation (xs i0) * O.valuation (xs i0) < O.valuation (xs i0) * 1 := by
      exact mul_lt_mul_of_pos_left (hxs2 i0) (zero_lt_iff.2 hpos)
    rw [mul_one] at hlt
    exact absurd key (not_le.2 hlt)

end Z
end G
end PadicSections
