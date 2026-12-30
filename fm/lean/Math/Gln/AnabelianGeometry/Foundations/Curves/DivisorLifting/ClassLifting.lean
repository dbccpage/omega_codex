import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def TorsionClassReductionSurjective : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1G E O →
    PerfectField (IsLocalRing.ResidueField O) → AllDegOne E F →
    ∀ (G : GoodRed E O F Fb) (_ : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (N : ℕ), (N : IsLocalRing.ResidueField O) ≠ 0 →
    ∀ y ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb N,
      ∃ x ∈ Pic0Tors E F N, G.pic0Red2 h hd hp x = y

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem pic0_mk_eq_mk_iff {K L : Type} [Field K] [Field L] [Algebra K L] (X Y : DegreeZeroDivisors K L) :
    (QuotientAddGroup.mk X : PicardZero K L) = QuotientAddGroup.mk Y ↔ (Y : HDiv K L) - X ∈ Prin K L := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  simp [sub_eq_neg_add]

theorem exists_divisor_sub_smul_principal_of_red_principal (hTS : TorsionClassReductionSurjective) (hDiv : PadicSections.B.PicZeroDivisible.{0})
    (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hd : ∀ D ∈ DegreeZeroDivisors E F, G.redDiv2 h D ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) Fb)
    (hp : ∀ D ∈ Prin E F, G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb)
    (hall : AllDegOne E F) (l : ℕ) (hl : 1 ≤ l) (hlk : (l : IsLocalRing.ResidueField O) ≠ 0)
    (D : HDiv E F) (hD : D ∈ DegreeZeroDivisors E F)
    (hDb : G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb) :
    ∃ E2 : HDiv E F, D - l • E2 ∈ Prin E F ∧ G.redDiv2 h E2 ∈ Prin (IsLocalRing.ResidueField O) Fb := by
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨y, hy⟩ := hDiv E F G.fun_F l hl (QuotientAddGroup.mk ⟨D, hD⟩)
  obtain ⟨E1, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, pic0_mk_eq_mk_iff] at hy
  set z := G.pic0Red2 h hd hp (QuotientAddGroup.mk E1) with hz
  have hzt : z ∈ Pic0Tors (IsLocalRing.ResidueField O) Fb l := by
    change l • z = 0
    rw [hz, ← map_nsmul, ← QuotientAddGroup.mk_nsmul]
    have h2 : (QuotientAddGroup.mk (l • E1) : PicardZero E F) = QuotientAddGroup.mk ⟨D, hD⟩ :=
      (pic0_mk_eq_mk_iff _ _).2 hy
    rw [h2]
    change (QuotientAddGroup.mk _ : PicardZero (IsLocalRing.ResidueField O) Fb) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hDb
  obtain ⟨x, hx, hxz⟩ := hTS E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance hall G hnd h hd hp l hlk z hzt
  obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨(E1 : HDiv E F) - X, ?_, ?_⟩
  · have hX : (l • X : HDiv E F) ∈ Prin E F := by
      have : (QuotientAddGroup.mk (l • X) : PicardZero E F) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact hx
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at this
      simpa using this
    have := (Prin E F).add_mem hy hX
    convert this using 1
    push_cast
    simp only [smul_sub]
    abel
  · have h3 : G.pic0Red2 h hd hp (QuotientAddGroup.mk (E1 - X)) = 0 := by
      rw [QuotientAddGroup.mk_sub, map_sub, hxz, ← hz, sub_self]
    change (QuotientAddGroup.mk _ : PicardZero (IsLocalRing.ResidueField O) Fb) = 0 at h3
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h3
    exact h3

end

end G
end PadicSections
