import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.RiemannRochLift
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_lift_effective_divisor (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (γ : ℕ)
    (hγ : IsGenus (IsLocalRing.ResidueField O) Fb γ) (l m N : ℕ) (hN : 2 * γ + l * γ ≤ N * m)
    (D : HDiv E F) (hD : D ∈ DegreeZeroDivisors E F)
    (W' : Fin m → HPlace (IsLocalRing.ResidueField O) Fb) (P' : Fin m → HPlace E F)
    (hP' : ∀ j, G.redPt2 h (P' j) (hall (P' j)) = W' j)
    (W : Fin γ → HPlace (IsLocalRing.ResidueField O) Fb)
    (Bb : HDiv (IsLocalRing.ResidueField O) Fb) (ψb : Fb) (hψb : ψb ≠ 0)
    (hdiv : IsDivOf _ Fb ψb (Bb - (N • ∑ j, Finsupp.single (W' j) (1 : ℤ) -
      l • ∑ i, Finsupp.single (W i) (1 : ℤ) + G.redDiv2 h D)))
    (hBb : ∀ V, 0 ≤ Bb V) :
    ∃ (Q : Fin γ → HPlace E F) (B : HDiv E F),
      (∀ i, G.redPt2 h (Q i) (hall (Q i)) = W i) ∧ (∀ V, 0 ≤ B V) ∧ G.redDiv2 h B = Bb ∧
      l • ∑ i, Finsupp.single (Q i) (1 : ℤ) - D - (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - B) ∈
        Prin E F ∧
      HDiv.deg (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - B) = (l : ℤ) * γ := by
  classical
  have : IsAlgClosed E := hset.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, -, -, -, hallE, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, hallB, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  choose Q hQ using fun i => exists_redPt2_eq PadicSections.G.K.reductionOfUnits_holds hset hall G hnd h (W i)
  set D1 : HDiv E F := N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - l • ∑ i, Finsupp.single (Q i) (1 : ℤ)
    + D with hD1
  have hr : G.redDiv2 h D1 = N • ∑ j, Finsupp.single (W' j) (1 : ℤ) -
      l • ∑ i, Finsupp.single (W i) (1 : ℤ) + G.redDiv2 h D := by
    rw [hD1, map_add, map_sub, map_nsmul, map_nsmul, redDiv2_sum_single_one G h hall,
      redDiv2_sum_single_one G h hall]
    simp only [hP', hQ]
  have hD0 : HDiv.deg D = 0 := AddMonoidHom.mem_ker.1 hD
  have hdeg1 : HDiv.deg D1 = (N : ℤ) * m - (l : ℤ) * γ := by
    rw [hD1, ← degHom_eq_hDiv_deg, map_add, map_sub, map_nsmul, map_nsmul, degHom_eq_hDiv_deg,
      degHom_eq_hDiv_deg, degHom_eq_hDiv_deg, hDiv_deg_sum_single_of_forall_deg_one hallE, hDiv_deg_sum_single_of_forall_deg_one hallE, hD0]
    simp
  have hψL : ψb ∈ LSp (G.redDiv2 h D1) := by
    rw [hr]
    refine mem_riemannRochSpace_iff_inL₃.2 (PadicSections.G.V.inL_of_isDivOf_of_add_nonneg hdiv fun V => ?_)
    rw [Finsupp.sub_apply]
    have := hBb V
    omega
  obtain ⟨ψ, hψL', hψA, hψr⟩ := exists_mem_lSp_red_eq hset hall G hnd h γ hγ D1
    (by rw [hdeg1]; have : ((2 * γ + l * γ : ℕ) : ℤ) ≤ ((N * m : ℕ) : ℤ) := by exact_mod_cast hN
        push_cast at this; linarith) ψb hψL
  obtain ⟨hψ0, Dψ, hDψ, hDψr⟩ := exists_isDivOf_red_redDiv2 hset hall G hnd h hψA (by rw [hψr]; exact hψb)
  rw [hψr] at hDψr
  have hDe : G.redDiv2 h Dψ = Bb - G.redDiv2 h D1 := by
    rw [hr]; exact PadicSections.G.V.isDivOf_unique_of_exists_unif hunifB hDψr hdiv
  have hnn := PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunifE (mem_riemannRochSpace_iff_inL₃.1 hψL') hDψ
  have hprin : Dψ ∈ Prin E F := ⟨ψ, hψ0, hDψ⟩
  have hdψ : HDiv.deg Dψ = 0 := PadicSections.K.deg_principal_eq_zero E F G.fun_F Dψ hprin
  refine ⟨Q, Dψ + D1, hQ, fun V => ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.add_apply]; have := hnn V; omega
  · rw [map_add, hDe, sub_add_cancel]
  · have e : l • ∑ i, Finsupp.single (Q i) (1 : ℤ) - D -
        (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - (Dψ + D1)) = Dψ := by
      rw [hD1]; abel
    rw [e]; exact hprin
  · have e2 : HDiv.deg (N • ∑ j, Finsupp.single (P' j) (1 : ℤ) - (Dψ + D1)) =
        (N : ℤ) * m - (HDiv.deg Dψ + HDiv.deg D1) := by
      rw [← degHom_eq_hDiv_deg, map_sub, map_add, map_nsmul, degHom_eq_hDiv_deg, degHom_eq_hDiv_deg,
        degHom_eq_hDiv_deg, hDiv_deg_sum_single_of_forall_deg_one hallE]
      simp
    rw [e2, hdψ, hdeg1]
    ring

end G
end PadicSections
