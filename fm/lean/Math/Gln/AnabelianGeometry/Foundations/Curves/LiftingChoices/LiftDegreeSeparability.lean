import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.SimplePoleLift
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.PrimeDegreeSeparable

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem transcendental_red_and_finiteDimensional_adjoin (hset : IsClosedEquicharRankOneValuedField E O) (G : GoodRed E O F Fb) (m : ℕ) (hm0 : 0 < m)
    (hmc : ¬ ringChar (IsLocalRing.ResidueField O) ∣ m)
    (W' : Fin m → HPlace (IsLocalRing.ResidueField O) Fb) (hW' : Function.Injective W')
    (Zt : HDiv (IsLocalRing.ResidueField O) Fb) (t : F)
    (htb : IsDivOf _ Fb (G.red t) (Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ)))
    (hZ : ∀ V, 0 ≤ Zt V) (hZW : ∀ j, Zt (W' j) = 0)
    (P' : Fin m → HPlace E F) (hPinj : Function.Injective P') (Dt : HDiv E F)
    (hDt : IsDivOf E F t Dt) (hpole : PadicSections.O.DivisorPolePart₂ Dt = ∑ j, Finsupp.single (P' j) (1 : ℤ)) :
    Transcendental (IsLocalRing.ResidueField O) (G.red t) ∧
      FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F ∧
      Algebra.IsSeparable (IntermediateField.adjoin E ({t} : Set F)) F ∧
      FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb ∧
      Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
        Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb := by
  classical
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, -, -, -, hallE, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, hallB, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have hW1 : ∀ j, (∑ j, Finsupp.single (W' j) (1 : ℤ)) (W' j) = 1 := fun j =>
    PadicSections.G.V.sum_single_one_apply_self_of_injective W' j hW'
  have hW0 : ∀ V, (∀ j, V ≠ W' j) → (∑ j, Finsupp.single (W' j) (1 : ℤ)) V = 0 := fun V hV =>
    PadicSections.G.V.sum_single_one_apply_eq_zero₂ W' V (fun j hj => hV j hj.symm)
  have hP1 : ∀ j, (∑ j, Finsupp.single (P' j) (1 : ℤ)) (P' j) = 1 := fun j =>
    PadicSections.G.V.sum_single_one_apply_self_of_injective P' j hPinj
  have htP : t ∉ (P' ⟨0, hm0⟩).1 := by
    rw [mem_place_iff_div_nonneg hunifE hDt, not_le]
    have := congrArg (fun D => D (P' ⟨0, hm0⟩)) hpole
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply] at this
    rw [hP1] at this
    omega
  have htrE : Transcendental E t := transcendental_of_not_mem_place G.fun_F _ htP
  have htbW : G.red t ∉ (W' ⟨0, hm0⟩).1 := by
    rw [mem_place_iff_div_nonneg hunifB htb, not_le, Finsupp.sub_apply, hZW, hW1]
    norm_num
  have htrB := transcendental_of_not_mem_place G.isFunField_reduction _ htbW
  obtain ⟨hfdE, hrkE⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds E F G.fun_F t htrE).2 Dt hDt
  have hpoleB : PadicSections.O.DivisorPolePart₂ (Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ)) =
      ∑ j, Finsupp.single (W' j) (1 : ℤ) := by
    ext V
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply, Finsupp.sub_apply]
    by_cases hex : ∃ j, V = W' j
    · obtain ⟨j, rfl⟩ := hex
      rw [hZW, hW1]
      norm_num
    · push Not at hex
      rw [hW0 V hex]
      have := hZ V
      omega
  obtain ⟨hfdB, hrkB⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds _ Fb G.isFunField_reduction _ htrB).2 _ htb
  rw [hpole, hDiv_deg_sum_single_of_forall_deg_one hallE] at hrkE
  rw [hpoleB, hDiv_deg_sum_single_of_forall_deg_one hallB] at hrkB
  have e1 : Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F = m := by exact_mod_cast hrkE
  have e2 : Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O)
      ({G.red t} : Set Fb)) Fb = m := by exact_mod_cast hrkB
  refine ⟨htrB, hfdE, ?_, hfdB, ?_, by rw [e1, e2]⟩
  · apply isSeparable_of_not_ringChar_dvd_finrank
    rw [e1, ← Algebra.ringChar_eq (K := E) (L := ↥(IntermediateField.adjoin E ({t} : Set F))),
      hset.2.2.2.2]
    exact hmc
  · apply isSeparable_of_not_ringChar_dvd_finrank
    rw [e2, ← Algebra.ringChar_eq (K := IsLocalRing.ResidueField O)
      (L := ↥(IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)))]
    exact hmc

end G
end PadicSections
