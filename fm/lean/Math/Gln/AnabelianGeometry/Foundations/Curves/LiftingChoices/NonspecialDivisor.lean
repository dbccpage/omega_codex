import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.DimensionBounds

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V
open Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sum_single_one_apply_nonneg {j : ℕ} (W : Fin j → HPlace k F) (V : HPlace k F) :
    0 ≤ (∑ i, Finsupp.single (W i) (1 : ℤ)) V := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i _ => by
    rw [Finsupp.single_apply]; split_ifs <;> omega

theorem single_one_apply_nonneg (P V : HPlace k F) : 0 ≤ (Finsupp.single P (1 : ℤ)) V := by
  rw [Finsupp.single_apply]; split_ifs <;> omega

theorem exists_succ_places_finrank_riemannRochSpace_eq_one [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    {j : ℕ} (hj : j < g) (W : Fin j → HPlace k F) (hW : Function.Injective W)
    (hl : Module.finrank k (LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) = 1) :
    ∃ W' : Fin (j + 1) → HPlace k F, Function.Injective W' ∧
      Module.finrank k (LSp (∑ i, Finsupp.single (W' i) (1 : ℤ))) = 1 := by
  obtain ⟨-, hunif, hdiv, h0, hinf, hall, -⟩ := CBaseT_base k F hK
  obtain ⟨K0, hK0⟩ := PadicSections.K.riemannRoch_algClosed k F hK g hg
  set D : HDiv k F := ∑ i, Finsupp.single (W i) (1 : ℤ) with hDdef
  have hdegD : HDiv.deg D = j := hDiv_deg_sum_single_one_eq_card hall W
  have e1 := hK0 D
  rw [hl, hdegD] at e1
  have hfd := finiteDimensional_lSp_of_isGenus hg
  have hpos : LSp (K0 - D) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at e1
    push_cast at e1
    omega
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  obtain ⟨Y, hY⟩ := hdiv ω hω0
  have hE := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 hω
  let T : Finset (HPlace k F) := ((K0 - D) + Y).support ∪ Finset.univ.image W
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset T
  have hPs : ((K0 - D) + Y) P = 0 := by
    by_contra h
    exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h))
  have hPW : P ∉ Set.range W := by
    rintro ⟨i, rfl⟩
    exact hP (Finset.mem_union_right _ (Finset.mem_image_of_mem W (Finset.mem_univ i)))
  have hnot : ω ∉ LSp (K0 - D - Finsupp.single P 1) := by
    intro h
    have := (mem_riemannRochSpace_iff_add_nonneg hunif hY).1 h P
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.single_eq_same] at this hPs
    omega
  have hle : LSp (K0 - D - Finsupp.single P 1) ≤ LSp (K0 - D) :=
    riemannRochSpace_mono₃ hunif hdiv fun V => by
      have := single_one_apply_nonneg P V
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      omega
  have hlt : LSp (K0 - D - Finsupp.single P 1) < LSp (K0 - D) :=
    lt_of_le_of_ne hle fun h => hnot (h ▸ hω)
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  refine ⟨Fin.cons P W, Fin.cons_injective_iff.2 ⟨hPW, hW⟩, ?_⟩
  have hsum : (∑ i, Finsupp.single ((Fin.cons P W : Fin (j + 1) → HPlace k F) i) (1 : ℤ)) =
      Finsupp.single P 1 + D := by
    rw [Fin.sum_univ_succ]; simp [hDdef]
  rw [hsum]
  have e2 := hK0 (Finsupp.single P 1 + D)
  have hdeg2 : HDiv.deg (Finsupp.single P 1 + D) = j + 1 := by
    rw [hDiv_deg_add, hdegD, hDiv_deg_single_eq_of_deg_one hall]; ring
  have hKD : K0 - (Finsupp.single P 1 + D) = K0 - D - Finsupp.single P 1 := by abel
  rw [hdeg2, hKD] at e2
  have hge : 1 ≤ Module.finrank k (LSp (Finsupp.single P 1 + D)) := by
    have hm : LSp (0 : HDiv k F) ≤ LSp (Finsupp.single P 1 + D) :=
      riemannRochSpace_mono₃ hunif hdiv fun V => by
        have := sum_single_one_apply_nonneg W V
        have := single_one_apply_nonneg P V
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, hDdef]
        omega
    have := Submodule.finrank_mono hm
    omega
  omega

theorem exists_injective_finrank_lSp_sum_single_eq_one [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g) :
    ∀ j ≤ g, ∃ W : Fin j → HPlace k F, Function.Injective W ∧
      Module.finrank k (LSp (∑ i, Finsupp.single (W i) (1 : ℤ))) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun a => Fin.elim0 a, ?_⟩
    rw [Fin.sum_univ_zero]
    exact (CBaseT_base k F hK).2.2.2.1
  | succ j ih =>
    intro hj
    obtain ⟨W, hW, hl⟩ := ih (by omega)
    exact exists_succ_places_finrank_riemannRochSpace_eq_one hK hg (by omega) W hW hl

end G
end PadicSections
