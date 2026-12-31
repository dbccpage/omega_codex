import Gln.AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

namespace PadicSections.G.RamifiedWittReduction

noncomputable section

open PadicSections.G.RamifiedWittVectors TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ)

theorem ramifiedTeichmuller_mul {k : Type} [CommRing k] (a b : k) : tc p E (a * b) = tc p E a * tc p E b := by
  simp only [tc, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem ramifiedTeichmuller_one {k : Type} [CommRing k] : tc p E (1 : k) = 1 := by
  simp only [tc, map_one]; rfl

theorem ramifiedTeichmuller_zero {k : Type} [CommRing k] : tc p E (0 : k) = 0 := by
  simp only [tc, WittVector.teichmuller_zero, TensorProduct.zero_tmul]

theorem wm_tc_eq_tc_map {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') (a : k) :
    wm p E f (tc p E a) = tc p E (f a) := by
  simp only [wm, tc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 1
  exact WittVector.map_teichmuller p f a

theorem wittMap_uniformizer {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') :
    wm p E f (pw p E k) = pw p E k' := by
  simp only [wm, pw, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 1
  exact map_one _

theorem wm_wm_eq_wm_comp {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] (f : k →+* k') (g : k' →+* k'')
    (x : RamifiedWittVector p E k) : wm p E g (wm p E f x) = wm p E (g.comp f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [wm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
  | add x y hx hy => simp only [map_add, hx, hy]

section rd
variable {k : Type} [CommRing k] (h3 : ∀ x, ∃! a : k, pw p E k ∣ x - tc p E a)
  (h4 : ∀ a b : k, pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b)


def rd : RamifiedWittVector p E k →+* k where
  toFun x := (h3 x).choose
  map_one' := (h3 1).unique (h3 1).choose_spec.1 (by rw [ramifiedTeichmuller_one, sub_self]; exact dvd_zero _)
  map_mul' x y := by
    refine (h3 (x * y)).unique (h3 (x * y)).choose_spec.1 ?_
    have hx := (h3 x).choose_spec.1
    have hy := (h3 y).choose_spec.1
    rw [ramifiedTeichmuller_mul]
    have : x * y - tc p E (h3 x).choose * tc p E (h3 y).choose =
      x * (y - tc p E (h3 y).choose) + tc p E (h3 y).choose * (x - tc p E (h3 x).choose) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  map_zero' := (h3 0).unique (h3 0).choose_spec.1 (by rw [ramifiedTeichmuller_zero, sub_self]; exact dvd_zero _)
  map_add' x y := by
    refine (h3 (x + y)).unique (h3 (x + y)).choose_spec.1 ?_
    have hx := (h3 x).choose_spec.1
    have hy := (h3 y).choose_spec.1
    have h := h4 (h3 x).choose (h3 y).choose
    have : x + y - tc p E ((h3 x).choose + (h3 y).choose) = (x - tc p E (h3 x).choose) + (y - tc p E (h3 y).choose) -
      (tc p E ((h3 x).choose + (h3 y).choose) - tc p E (h3 x).choose - tc p E (h3 y).choose) := by ring
    rw [this]; exact dvd_sub (dvd_add hx hy) h

theorem pw_dvd_sub_tc_rd (x : RamifiedWittVector p E k) : pw p E k ∣ x - tc p E (rd p E h3 h4 x) := (h3 x).choose_spec.1

theorem residue_eq_of_uniformizer_dvd_sub_teichmuller {x : RamifiedWittVector p E k} {a : k} (h : pw p E k ∣ x - tc p E a) : rd p E h3 h4 x = a :=
  (h3 x).unique (pw_dvd_sub_tc_rd p E h3 h4 x) h

theorem rd_tc_eq_self (a : k) : rd p E h3 h4 (tc p E a) = a := residue_eq_of_uniformizer_dvd_sub_teichmuller p E h3 h4 (by rw [sub_self]; exact dvd_zero _)

theorem residue_eq_zero_iff_uniformizer_dvd (x : RamifiedWittVector p E k) : rd p E h3 h4 x = 0 ↔ pw p E k ∣ x := by
  constructor
  · intro h; have := pw_dvd_sub_tc_rd p E h3 h4 x; rwa [h, ramifiedTeichmuller_zero, sub_zero] at this
  · intro h; exact residue_eq_of_uniformizer_dvd_sub_teichmuller p E h3 h4 (by rwa [ramifiedTeichmuller_zero, sub_zero])

theorem rd_wm_eq_map_rd {k' : Type} [CommRing k'] (h3' : ∀ x, ∃! a : k', pw p E k' ∣ x - tc p E a)
    (h4' : ∀ a b : k', pw p E k' ∣ tc p E (a + b) - tc p E a - tc p E b) (f : k →+* k') (x : RamifiedWittVector p E k) :
    rd p E h3' h4' (wm p E f x) = f (rd p E h3 h4 x) := by
  apply residue_eq_of_uniformizer_dvd_sub_teichmuller
  obtain ⟨q, hq⟩ := pw_dvd_sub_tc_rd p E h3 h4 x
  refine ⟨wm p E f q, ?_⟩
  rw [← wm_tc_eq_tc_map, ← map_sub, hq, map_mul, wittMap_uniformizer]

end rd

end

end PadicSections.G.RamifiedWittReduction
