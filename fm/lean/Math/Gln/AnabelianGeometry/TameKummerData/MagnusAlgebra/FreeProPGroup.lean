import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Substitution
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.GeneratorCentralizer

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem apply_nil_eq_one_of_mem_freeProP {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : g [] = 1 := const_of_F hg
theorem one_mem_freeProP : (one : NoncommPadicPowerSeries p ι) ∈ F p ι := one_mem_freeProP_aux
theorem gen_mem_freeProP (c : ι) : (gen c : NoncommPadicPowerSeries p ι) ∈ F p ι := gen_mem_freeProP_aux c
theorem mul_mem_freeProP {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (hh : h ∈ F p ι) : mul g h ∈ F p ι := mul_mem_freeProP_aux hg hh
theorem inv_mem_freeProP {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : inv g ∈ F p ι := inv_mem_freeProP_aux hg
theorem padicIntPow_mem_freeProP {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (a : ℤ_[p]) : padicIntPow g a ∈ F p ι := padicIntPow_mem_freeProP_aux hg a
theorem magnus_mem_freeProP (w : FreeGroup ι) : (magnus w : NoncommPadicPowerSeries p ι) ∈ F p ι := magnus_mem_freeProP_aux w
theorem mem_freeProP_of_forall_approx {g : NoncommPadicPowerSeries p ι}
    (h : ∀ N k : ℕ, ∃ g' ∈ F p ι, ∀ u : List ι, u.length ≤ N → (p : ℤ_[p]) ^ k ∣ g u - g' u) :
    g ∈ F p ι := mem_freeProP_of_forall_truncatedCongr h
theorem mem_freeProP_of_mem_lowerCentral {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) : g ∈ F p ι := hg.1
theorem one_mem_lowerCentral (j : ℕ) : (one : NoncommPadicPowerSeries p ι) ∈ gam p ι j :=
  ⟨one_mem_freeProP_aux, fun u hu _ => by simp [one, hu]⟩
theorem mem_lowerCentral_of_le {i j : ℕ} (hij : i ≤ j) {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) : g ∈ gam p ι i :=
  ⟨hg.1, fun u hu hlt => hg.2 u hu (by omega)⟩
theorem mul_mem_lowerCentral {j : ℕ} {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (hh : h ∈ gam p ι j) :
    mul g h ∈ gam p ι j := mul_mem_lowerCentral_aux hg hh
theorem inv_mem_lowerCentral {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) : inv g ∈ gam p ι j := inv_mem_lowerCentral_aux hg
theorem conj_mem_lowerCentral {j : ℕ} {b g : NoncommPadicPowerSeries p ι} (hb : b ∈ F p ι) (hg : g ∈ gam p ι j) :
    conj b g ∈ gam p ι j := conj_mem_lowerCentral_aux hb hg
theorem padicIntPow_mem_lowerCentral {j : ℕ} {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (a : ℤ_[p]) :
    padicIntPow g a ∈ gam p ι j := padicIntPow_mem_lowerCentral_aux hg a
theorem homog_mul_eq_add {j : ℕ} (hj : 1 ≤ j) {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j)
    (hh : h ∈ gam p ι j) : homog j (mul g h) = add (homog j g) (homog j h) :=
  homog_mul_eq_add_aux hj hg hh
theorem homog_conj {j : ℕ} (hj : 1 ≤ j) {b g : NoncommPadicPowerSeries p ι} (hb : b ∈ F p ι)
    (hg : g ∈ gam p ι j) : homog j (conj b g) = homog j g :=
  homog_conj_eq_homog hb hg
theorem homog_padicIntPow {j : ℕ} (hj : 1 ≤ j) {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j) (a : ℤ_[p]) :
    homog j (padicIntPow g a) = smul a (homog j g) := homog_padicIntPow_aux hj hg a
theorem mem_lowerCentral_succ_of_homog_eq_zero {j : ℕ} (hj : 1 ≤ j) {g : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι j)
    (h0 : homog j g = fun _ => 0) : g ∈ gam p ι (j + 1) :=
  mem_lowerCentral_succ_of_homog_eq_zero_aux hg h0
theorem commutator_mem_lowerCentral_and_homog {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ gam p ι i)
    (hh : h ∈ gam p ι j) :
    mul (inv (mul h g)) (mul g h) ∈ gam p ι (i + j) ∧
      homog (i + j) (mul (inv (mul h g)) (mul g h)) = br (homog i g) (homog j h) :=
  commutator_mem_lowerCentral_and_homog_aux hi hj hg hh
theorem exists_padicIntPow_of_commute_gen {c : ι} {z : NoncommPadicPowerSeries p ι} (hz : z ∈ F p ι) (hc : mul z (gen c) = mul (gen c) z) :
    ∃ a : ℤ_[p], z = padicIntPow (gen c) a :=
  exists_eq_pow_of_commute_gen hz hc
theorem centr_pow {c : ι} {z : NoncommPadicPowerSeries p ι} (hz : z ∈ F p ι) {a : ℤ_[p]} (ha : a ≠ 0)
    (hc : mul z (padicIntPow (gen c) a) = mul (padicIntPow (gen c) a) z) : mul z (gen c) = mul (gen c) z :=
  commute_gen_of_commute_padicIntPow_gen ha hc
theorem centr_gam2 {c : ι} {a : ℤ_[p]} (h : padicIntPow (gen c) a ∈ gam p ι 2) : a = 0 := by
  have := h.2 [c] (by simp) (by simp)
  rw [padicIntPow_apply_singleton] at this
  simpa [gen, add, one, var] using this
theorem coeff_singleton_mul_of_mem {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (hh : h ∈ F p ι) (f : ι) :
    mul g h [f] = g [f] + h [f] := by
  have h1 := const_of_F hg
  have h2 := const_of_F hh
  simp only [mul, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [h1, h2]
  try ring
theorem coeff_singleton_inv_of_mem {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (f : ι) : inv g [f] = - g [f] := by
  have h1 := const_of_F hg
  have e := congrFun (tr_inv_mul h1) [f]
  simp only [mul, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero] at e
  simp [h1, tr_inv_const h1, one] at e
  linear_combination e
theorem coeff_singleton_padicIntPow_of_mem {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (a : ℤ_[p]) (f : ι) :
    padicIntPow g a [f] = a * g [f] := padicIntPow_apply_singleton g a f

end NoncommPadicPowerSeries

end

end TameKummerData
