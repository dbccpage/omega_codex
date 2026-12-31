import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.RiemannRochLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_lift_function_simple_poles (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (γ : ℕ)
    (hγ : IsGenus (IsLocalRing.ResidueField O) Fb γ) (m : ℕ) (hm : 2 * γ + 1 ≤ m)
    (W' : Fin m → HPlace (IsLocalRing.ResidueField O) Fb) (hW' : Function.Injective W')
    (tb : Fb) (Zt : HDiv (IsLocalRing.ResidueField O) Fb)
    (htb : IsDivOf _ Fb tb (Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ))) (hZ : ∀ V, 0 ≤ Zt V)
    (hZW : ∀ j, Zt (W' j) = 0) :
    ∃ (P' : Fin m → HPlace E F) (t : F) (Dt : HDiv E F),
      (∀ j, G.redPt2 h (P' j) (hall (P' j)) = W' j) ∧ Function.Injective P' ∧ t ∈ G.A ∧
      G.red t = tb ∧ IsDivOf E F t Dt ∧
      PadicSections.O.DivisorPolePart₂ Dt = ∑ j, Finsupp.single (P' j) (1 : ℤ) ∧
      ∀ V, t ∉ V.1 ↔ ∃ j, V = P' j := by
  classical
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, -, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  choose P' hP' using fun j => exists_redPt2_eq PadicSections.G.K.reductionOfUnits_holds hset hall G hnd h (W' j)
  have hPinj : Function.Injective P' := fun i j hij => by
    have := congrArg (fun V => G.redPt2 h V (hall V)) hij
    simp only [hP'] at this
    exact hW' this
  have hGd1 : ∀ j, (∑ j, Finsupp.single (P' j) (1 : ℤ)) (P' j) = 1 := fun j =>
    PadicSections.G.V.sum_single_one_apply_self_of_injective P' j hPinj
  have hGd0 : ∀ V, (∀ j, V ≠ P' j) → (∑ j, Finsupp.single (P' j) (1 : ℤ)) V = 0 := fun V hV =>
    PadicSections.G.V.sum_single_one_apply_eq_zero₂ P' V (fun j hj => hV j hj.symm)
  have hGdr : G.redDiv2 h (∑ j, Finsupp.single (P' j) (1 : ℤ)) =
      ∑ j, Finsupp.single (W' j) (1 : ℤ) := by
    rw [redDiv2_sum_single_one G h hall]
    simp only [hP']
  have hdeg : HDiv.deg (∑ j, Finsupp.single (P' j) (1 : ℤ)) = m := hDiv_deg_sum_single_of_forall_deg_one hall P'
  have htbL : tb ∈ LSp (G.redDiv2 h (∑ j, Finsupp.single (P' j) (1 : ℤ))) := by
    rw [hGdr]
    refine mem_riemannRochSpace_iff_inL₃.2 (PadicSections.G.V.inL_of_isDivOf_of_add_nonneg htb fun V => ?_)
    rw [Finsupp.sub_apply]
    have := hZ V
    omega
  obtain ⟨t, htL, htA, htr⟩ := exists_mem_lSp_red_eq hset hall G hnd h γ hγ _
    (by rw [hdeg]; omega) tb htbL
  have hm0 : 0 < m := by omega
  have htb0 : tb ≠ 0 := by
    rintro rfl
    obtain ⟨π, hπ⟩ := hunifB (W' ⟨0, hm0⟩)
    have := htb _ π hπ
    rw [map_zero] at this
    exact (zpow_ne_zero _ (Voc_unif_ne_zero _ hπ)) this.symm
  obtain ⟨-, Dt, hDt, hDtr⟩ := exists_isDivOf_red_redDiv2 hset hall G hnd h htA (by rw [htr]; exact htb0)
  rw [htr] at hDtr
  have hDe : G.redDiv2 h Dt = Zt - ∑ j, Finsupp.single (W' j) (1 : ℤ) :=
    PadicSections.G.V.isDivOf_unique_of_exists_unif hunifB hDtr htb
  have hnn : ∀ V, 0 ≤ (∑ j, Finsupp.single (P' j) (1 : ℤ)) V + Dt V :=
    PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunifE (mem_riemannRochSpace_iff_inL₃.1 htL) hDt
  have hoff : ∀ V, (∀ j, V ≠ P' j) → 0 ≤ Dt V := fun V hV => by
    have := hnn V
    rw [hGd0 V hV] at this
    omega
  have hon : ∀ j, Dt (P' j) = -1 := by
    intro j
    have h1 := hnn (P' j)
    rw [hGd1 j] at h1
    by_contra hne
    have hpos : 0 ≤ Dt (P' j) := by omega
    have hsum := congrArg (fun D => D (W' j)) hDe
    rw [PadicSections.G.V.redDiv_apply_eq_sum_support G h hall, Finsupp.sub_apply, hZW j,
      PadicSections.G.V.sum_single_one_apply_self_of_injective W' j hW'] at hsum
    have : 0 ≤ ∑ V ∈ Dt.support, if G.redPt2 h V (hall V) = W' j then Dt V else 0 := by
      refine Finset.sum_nonneg fun V _ => ?_
      split_ifs with hc
      · by_cases hex : ∃ i, V = P' i
        · obtain ⟨i, rfl⟩ := hex
          have hij : i = j := hW' (by rw [← hP' i]; exact hc)
          subst hij
          exact hpos
        · push Not at hex
          exact hoff V hex
      · exact le_refl 0
    omega
  refine ⟨P', t, Dt, hP', hPinj, htA, htr, hDt, ?_, ?_⟩
  · ext V
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply]
    by_cases hex : ∃ j, V = P' j
    · obtain ⟨j, rfl⟩ := hex
      rw [hon j, hGd1 j]
      norm_num
    · push Not at hex
      rw [hGd0 V hex]
      have := hoff V hex
      omega
  · intro V
    rw [mem_place_iff_div_nonneg hunifE hDt V, not_le]
    constructor
    · intro hlt
      by_contra hc
      push Not at hc
      exact absurd (hoff V hc) (not_le.2 hlt)
    · rintro ⟨j, rfl⟩
      rw [hon j]
      norm_num

end G
end PadicSections
