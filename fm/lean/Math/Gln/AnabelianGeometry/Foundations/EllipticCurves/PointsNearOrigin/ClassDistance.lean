import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Monomial
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Cl
variable {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData 0 O} (C : PolarGapLaurentChart D S K)

theorem coeff_discPoint_sub_one (w : S) (i : ℤ) :
    C.co (C.pt 0 w - 1) 0 i = if i = -1 then -w else 0 := by
  have e : C.pt 0 w = 1 - C.c w * SingleDiscMonomial C.toLr (-1) 1 := pt_eq_one_sub_const_mul_monomial C.toLr w
  rw [e, show (1 : K) - C.c w * SingleDiscMonomial C.toLr (-1) 1 - 1 = -(C.c w * SingleDiscMonomial C.toLr (-1) 1) by ring,
    map_neg, Pi.neg_apply, Pi.neg_apply]
  have h := coeff_const_mul_single_disc C.toLr w (SingleDiscMonomial C.toLr (-1) 1) i
  rw [coeff_discMonomial₂] at h
  change -(C.toLr.co _ 0 i) = _
  rw [h]; split_ifs <;> simp

theorem norm_discPoint_sub_one (w : S) : ‖C.pt 0 w - 1‖ = ‖w‖ := by
  apply le_antisymm
  · exact norm_pt_sub_one_le₂ C.toLr 0 w
  · have h := singleDisc_norm_coeff_le C.toLr (C.pt 0 w - 1) 0 (-1)
    change ‖C.co (C.pt 0 w - 1) 0 (-1)‖ ≤ _ at h
    rwa [coeff_discPoint_sub_one, if_pos rfl, norm_neg] at h

theorem discPoint_sub_one_sub (w w' : S) : (C.pt 0 w - 1) - (C.pt 0 w' - 1) = C.pt 0 (w - w') - 1 := by
  apply singleDisc_ext C.toLr
  intro i
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_discPoint_sub_one, coeff_discPoint_sub_one, coeff_discPoint_sub_one]
  split_ifs <;> ring

variable (hΓ : D.Γ = {(0, 0)})
include hΓ

theorem gapPart_discPoint_sub_one (w : S) : C.h (C.pt 0 w - 1) = C.pt 0 w - 1 := by
  rw [(C.ft _).2.2.2]
  refine ⟨fun j i hi => ?_, fun p hp => ?_⟩
  · rw [Fin.fin_one_eq_zero j, coeff_discPoint_sub_one, if_neg (by omega)]
  · obtain ⟨j, n⟩ := p
    rw [hΓ, Finset.mem_singleton] at hp
    have hn : n ≠ 0 := by
      intro h; apply hp; rw [Fin.fin_one_eq_zero j, h]
    unfold po
    rw [Fin.fin_one_eq_zero j, coeff_discPoint_sub_one, if_neg (by omega)]

theorem one_add_eq_discPoint_of_gapPart_eq {z : K} (hz : C.h z = z) : 1 + z = C.pt 0 (-C.co z 0 (-1)) := by
  rw [(C.ft z).2.2.2] at hz
  obtain ⟨h1, h2⟩ := hz
  apply singleDisc_ext C.toLr
  intro i
  rw [show C.pt 0 (-C.co z 0 (-1)) = 1 + (C.pt 0 (-C.co z 0 (-1)) - 1) by ring, map_add, map_add, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, Pi.add_apply, coeff_discPoint_sub_one, neg_neg]
  congr 1
  rcases lt_trichotomy i (-1) with hi | hi | hi
  · rw [if_neg hi.ne]
    have hp : ((0 : Fin (0 + 1)), (-i - 1).toNat) ∉ D.Γ := by
      rw [hΓ, Finset.mem_singleton]
      intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    have := h2 _ hp
    unfold po at this
    simp only at this
    rwa [show (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i by omega] at this
  · rw [hi, if_pos rfl]
  · rw [if_neg hi.ne']; exact h1 0 i (by omega)

theorem mem_radius_iff_exists_discPoint_class {ρ : ℝ} (hρ : 0 ≤ ρ) (g : C.toCe.Q) :
    g ∈ C.toCe.G ρ ↔ ∃ w : S, ‖w‖ < 1 ∧ ‖w‖ ≤ ρ ∧ g = C.toCe.cl (C.pt 0 w) := by
  obtain ⟨-, -, hN⟩ := oneUnitNormalForm_holds K C.toCe
  rw [((hN ρ hρ).1 g)]
  constructor
  · rintro ⟨z, hz, hz1, hzρ, rfl⟩
    have hc : ‖C.co z 0 (-1)‖ ≤ ‖z‖ := singleDisc_norm_coeff_le C.toLr z 0 (-1)
    refine ⟨-C.co z 0 (-1), ?_, ?_, by rw [one_add_eq_discPoint_of_gapPart_eq C hΓ hz]⟩
    · rw [norm_neg]; exact lt_of_le_of_lt hc hz1
    · rw [norm_neg]; exact hc.trans hzρ
  · rintro ⟨w, hw1, hwρ, rfl⟩
    refine ⟨C.pt 0 w - 1, gapPart_discPoint_sub_one C hΓ w, by rw [norm_discPoint_sub_one]; exact hw1,
      by rw [norm_discPoint_sub_one]; exact hwρ, by ring_nf⟩

theorem discPoint_class_sub_mem_iff_norm_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) {w w' : S} (hw : ‖w‖ < 1) (hw' : ‖w'‖ < 1) :
    C.toCe.cl (C.pt 0 w) - C.toCe.cl (C.pt 0 w') ∈ C.toCe.G ρ ↔ ‖w - w'‖ ≤ ρ := by
  obtain ⟨-, -, hN⟩ := oneUnitNormalForm_holds K C.toCe
  have h := (hN ρ hρ).2 (C.pt 0 w - 1) (C.pt 0 w' - 1) (gapPart_discPoint_sub_one C hΓ w) (gapPart_discPoint_sub_one C hΓ w')
    (by rw [norm_discPoint_sub_one]; exact hw) (by rw [norm_discPoint_sub_one]; exact hw')
  rw [show 1 + (C.pt 0 w - 1) = C.pt 0 w by ring, show 1 + (C.pt 0 w' - 1) = C.pt 0 w' by ring,
    discPoint_sub_one_sub, norm_discPoint_sub_one] at h
  exact h

end G1Cl
end PadicSections.G.LocalCurveModels
