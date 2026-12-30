import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Lattice
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.PlaneCubicComplement.WeierstrassUniformisation

noncomputable section
open UpperHalfPlane PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem two_mem_Lt_lattice (τ : ℍ) : (2 : ℂ) ∈ (DoubledPeriodPair τ).lattice :=
  (mem_Lt_iff τ 2).2 ⟨0, 1, by push_cast; ring⟩

theorem wp_eq_wp_iff (τ : ℍ) (v w : V) (hv : ¬ Pole v) (hw : ¬ Pole w) :
    wp τ v = wp τ w ↔ Lat 2 (v - w) ∨ Lat 2 (v + w) := by
  set L := DoubledPeriodPair τ with hL
  have hu : zz τ v - 1 ∉ L.lattice := fun h => hv ((zz_sub_one_mem_lattice_iff τ v).1 h)
  have hu' : zz τ w - 1 ∉ L.lattice := fun h => hw ((zz_sub_one_mem_lattice_iff τ w).1 h)
  have e1 : zz τ (v - w) = (zz τ v - 1) - (zz τ w - 1) := by rw [zz_map_sub]; ring
  have e2 : zz τ (v + w) = (zz τ v - 1) - (-(zz τ w - 1)) + 2 := by rw [zz_add]; ring
  rw [wp_eq, wp_eq, ← zz_mem_lattice_iff, ← zz_mem_lattice_iff, e1, e2]
  set u := zz τ v - 1
  set u' := zz τ w - 1
  have hn : -u' ∉ L.lattice := fun h => hu' (by simpa using neg_mem h)
  constructor
  · intro h
    have hsq : ℘'[L] u ^ 2 = ℘'[L] u' ^ 2 := by
      rw [L.derivWeierstrassP_sq u hu, L.derivWeierstrassP_sq u' hu', h]
    have hf : (℘'[L] u' - ℘'[L] u) * (℘'[L] u' + ℘'[L] u) = 0 := by
      linear_combination -hsq
    rcases mul_eq_zero.1 hf with h1 | h1
    · left
      exact PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.wp_inj L hu' hu h.symm (by linear_combination h1)
    · right
      refine add_mem (PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.wp_inj L hn hu ?_ ?_) (two_mem_Lt_lattice τ)
      · rw [L.weierstrassP_neg, h]
      · rw [L.derivWeierstrassP_neg]; linear_combination -h1
  · rintro (h | h)
    · have : u = u' + ((⟨u - u', h⟩ : L.lattice) : ℂ) := by simp
      rw [this, L.weierstrassP_add_coe]
    · have h2 : u - -u' ∈ L.lattice := by
        have := sub_mem h (two_mem_Lt_lattice τ); simpa using this
      have : u = -u' + ((⟨u - -u', h2⟩ : L.lattice) : ℂ) := by simp
      rw [this, L.weierstrassP_add_coe, L.weierstrassP_neg]

theorem exists_not_pole_wp_eq (τ : ℍ) (c : ℂ) : ∃ v, ¬ Pole v ∧ wp τ v = c := by
  obtain ⟨u, hu, hc⟩ := PadicSections.GrothendieckTeichmullerTheory.PlaneCubicComplement.WeierstrassUniformisation.wp_surj_x (DoubledPeriodPair τ) c
  obtain ⟨v, hv⟩ := zz_surjective τ (u + 1)
  have e : zz τ v - 1 = u := by rw [hv]; ring
  refine ⟨v, fun h => hu ?_, ?_⟩
  · rw [← e]; exact (zz_sub_one_mem_lattice_iff τ v).2 h
  · rw [wp_eq, e, hc]

end PadicSections.GrothendieckTeichmullerTheory.R
