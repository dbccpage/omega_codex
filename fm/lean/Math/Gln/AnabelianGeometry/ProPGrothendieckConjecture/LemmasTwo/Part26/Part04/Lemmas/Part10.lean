import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (place_algebraMap_mem₂ place_valuation_algebraMap_eq_one₄ place_aeval_mem₂ place_valuation_aeval_eq_one place_mem_of_valuation_sub_const_lt_one)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
  {L : IntermediateField (Qb p) F} {s : F} {W : ResidueDisc₂ F}

theorem valuation_lt_one_of_abs_lt_one {V : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v V) {a : F} (h : v a < 1) : V.valuation a < 1 := lt_of_not_ge fun q => by
  have a0 : a ≠ 0 := fun z => by simp [z] at q
  have h1 := pt.1 a⁻¹ ((V.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ q))
  rw [map_inv₀] at h1
  exact absurd ((inv_le_one₀ (v.pos a0)).1 h1) (not_le.2 h)

theorem valuation_eq_parameter_of_deriv_unit (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s) {S : F} (mS : S ∈ W.A) (l : W.valuation S < 1) (u : W.valuation (D S / D s) = 1) :
    W.valuation S = W.valuation s := by
  have vs : v s = 1 := absoluteValue_eq_one_of_valuation_eq dk rfl
  have s0 : s ≠ 0 := v.ne_zero_iff.1 (vs ▸ one_ne_zero)
  have D0 : D s ≠ 0 := fun o => by simp [o] at u
  obtain ⟨pt, un, hA, aW, fr, ms, φ, φs, h1, h2, h3⟩ := id dk
  obtain ⟨V, sz, lV⟩ := h2 0 (by simp)
  obtain ⟨b, -, b1, b2⟩ := (h3 V 0 sz lV).2 ⟨S, mS⟩
  simp only [map_zero, sub_zero] at b2
  obtain ⟨c, c1, c2⟩ := sz.2 S mS
  have hb : ‖b‖ < 1 := by
    obtain rfl := SurfaceActionLimitTower.A.place_residue_unique sz.1 c1 b1
    exact c2 l
  obtain ⟨b', mb', eb'⟩ := dk.dA b2
  have eS : S = algebraMap _ F b + s * ((S - algebraMap _ F b) / s) := by field_simp; ring
  have eD : D S / D s = (S - algebraMap _ F b) / s + s * b' := by
    have h4 : D S = s * D ((S - algebraMap _ F b) / s) + ((S - algebraMap _ F b) / s) * D s := by
      conv_lhs => rw [eS]
      rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h4, ← eb']
    field_simp
    ring
  have l2 : W.valuation (s * b') < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.W.valuation_le_one_iff _).2 (aW _ mb'))) un.2.1
  have u1 : W.valuation ((S - algebraMap _ F b) / s) = 1 := by
    refine (W.W.valuation.map_eq_of_sub_lt ?_).trans u
    rw [u, eD, sub_add_cancel_left, Valuation.map_neg]
    exact l2
  have l3 : W.valuation (algebraMap _ F b) < W.valuation (s * ((S - algebraMap _ F b) / s)) := by
    rw [map_mul, u1, mul_one]
    have h5 : W.valuation (algebraMap _ F b / s) < 1 := valuation_lt_one_of_abs_lt_one pt (by
      rw [map_div₀, vs, div_one, vc]
      exact hb)
    have h6 : 0 < W.valuation s := zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0)
    rwa [map_div₀, div_lt_one₀ h6] at h5
  conv_lhs => rw [eS]
  rw [Valuation.map_add_eq_of_lt_right _ l3, map_mul, u1, mul_one]

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
