import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Iterate
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical
namespace PadicSections.G.LtL_T0_A
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

section V
variable {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L)

theorem val_def {f : L} {c : K} : Val Q f c ↔ Q.1.valuation (f - algebraMap K L c) < 1 := Iff.rfl

theorem valuation_algebraMap_const_le_one (c : K) : Q.1.valuation (algebraMap K L c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)

theorem valuation_algebraMap_const_eq_one₂ {c : K} (hc : c ≠ 0) : Q.1.valuation (algebraMap K L c) = 1 := by
  apply le_antisymm (valuation_algebraMap_const_le_one Q c)
  have h1 := valuation_algebraMap_const_le_one Q c⁻¹
  have h2 : Q.1.valuation (algebraMap K L c) * Q.1.valuation (algebraMap K L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : _) = _ := h2.symm
    _ ≤ Q.1.valuation (algebraMap K L c) * 1 := mul_le_mul_right h1 _
    _ = _ := mul_one _

theorem val_uniq {f : L} {c c' : K} (h : Val Q f c) (h' : Val Q f c') : c = c' := by
  by_contra hne
  have : Q.1.valuation (algebraMap K L (c' - c)) < 1 := by
    have e : algebraMap K L (c' - c) = (f - algebraMap K L c) - (f - algebraMap K L c') := by
      rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  rw [valuation_algebraMap_const_eq_one₂ Q (sub_ne_zero.2 (Ne.symm hne))] at this
  exact lt_irrefl _ this

theorem val_const (c : K) : Val Q (algebraMap K L c) c := by
  rw [val_def, sub_self, map_zero]; exact zero_lt_one

theorem val_add {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f + g) (c + d) := by
  rw [val_def]
  have e : f + g - algebraMap K L (c + d) = (f - algebraMap K L c) + (g - algebraMap K L d) := by
    rw [map_add]; ring
  rw [e]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h h')

theorem val_neg {f : L} {c : K} (h : Val Q f c) : Val Q (-f) (-c) := by
  rw [val_def]
  have e : -f - algebraMap K L (-c) = -(f - algebraMap K L c) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact h

theorem val_sub {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f - g) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact val_add Q h (val_neg Q h')

theorem val_mem {f : L} {c : K} (h : Val Q f c) : Q.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap K L c) + algebraMap K L c := by ring
  rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h.le (valuation_algebraMap_const_le_one Q c))

theorem val_mul {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) : Val Q (f * g) (c * d) := by
  rw [val_def]
  have e : f * g - algebraMap K L (c * d) = (f - algebraMap K L c) * g + algebraMap K L c * (g - algebraMap K L d) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc _ ≤ Q.1.valuation (f - algebraMap K L c) * 1 := mul_le_mul_right (val_mem Q h') _
      _ < 1 := by rw [mul_one]; exact h
  · rw [map_mul]
    calc _ ≤ 1 * Q.1.valuation (g - algebraMap K L d) := mul_le_mul_left (valuation_algebraMap_const_le_one Q c) _
      _ < 1 := by rw [one_mul]; exact h'

theorem val_pow {f : L} {c : K} (h : Val Q f c) (n : ℕ) : Val Q (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using val_const Q 1
  | succ n ih => rw [pow_succ, pow_succ]; exact val_mul Q ih h

theorem val_one_of {f : L} {c : K} (h : Val Q f c) (hc : c ≠ 0) : Q.1.valuation f = 1 := by
  apply le_antisymm (val_mem Q h)
  have e : algebraMap K L c = f - (f - algebraMap K L c) := by ring
  have h1 : 1 ≤ max (Q.1.valuation f) (Q.1.valuation (f - algebraMap K L c)) := by
    have := Valuation.map_sub Q.1.valuation f (f - algebraMap K L c)
    rwa [← e, valuation_algebraMap_const_eq_one₂ Q hc] at this
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · exact absurd h (not_lt.2 h2)

theorem val_inv {f : L} {c : K} (h : Val Q f c) (hc : c ≠ 0) : Val Q f⁻¹ c⁻¹ := by
  have hf1 := val_one_of Q h hc
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf1
  rw [val_def]
  have e : f⁻¹ - algebraMap K L c⁻¹ = -(f - algebraMap K L c) * f⁻¹ * (algebraMap K L c)⁻¹ := by
    have hc' : algebraMap K L c ≠ 0 := by simpa using hc
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hf1, valuation_algebraMap_const_eq_one₂ Q hc, inv_one, mul_one, mul_one]
  exact h

theorem val_div {f g : L} {c d : K} (h : Val Q f c) (h' : Val Q g d) (hd : d ≠ 0) : Val Q (f / g) (c / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact val_mul Q h (val_inv Q h' hd)

theorem val_zero_c {c : K} (h : Val Q 0 c) : c = 0 := (val_uniq Q (by simpa using val_const Q (0 : K)) h).symm

theorem val_pol (v : Fin 2 → L) (v0 : Fin 2 → K) (hv : ∀ i, Val Q (v i) (v0 i)) (p : MvPolynomial (Fin 2) K) :
    Val Q (MvPolynomial.aeval v p) (MvPolynomial.eval v0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using val_const Q c
  | add p q hp hq => simpa using val_add Q hp hq
  | mul_X p i hp => simpa using val_mul Q hp (hv i)

end V

section C
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem legendre_nonsingular_of_equation {b x y : L} (hb : IsLegendreParameter b) (h : y ^ 2 = x * (x - 1) * (x - b)) : (LegendreAffineCurve b).Nonsingular x y := by
  rw [LegendreNegation.legendre_nonsingular_iff]
  refine ⟨h, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨h20, hb0, hb1⟩ := hb
  have hy : y = 0 := by
    have : (2 : L) * y = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 h20
    · exact h3
  rw [hy] at h
  have hx : x * (x - 1) * (x - b) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.1 hx with hx | hx
  · rcases mul_eq_zero.1 hx with hx | hx
    · apply hb0; rw [hx] at h1; linear_combination h1
    · have : x = 1 := by linear_combination hx
      apply hb1; rw [this] at h1; linear_combination -h1
  · have : x = b := by linear_combination hx
    rw [this] at h1
    have : b * (b - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h3 | h3
    · exact hb0 h3
    · exact hb1 (by linear_combination h3)

theorem admissible_parameter_algebraMap {a : K} (ha : IsLegendreParameter a) : IsLegendreParameter (algebraMap K L a) := by
  obtain ⟨h2, h0, h1⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply h2; apply (algebraMap K L).injective; rw [map_ofNat, map_zero]; exact h
  · intro h; apply h0; apply (algebraMap K L).injective; simpa using h
  · intro h; apply h1; apply (algebraMap K L).injective; simpa using h

theorem eqn_of_co {b : L} {P : Pt b} {x y : L} (h : HasAffineCoordinates₂ P x y) : y ^ 2 = x * (x - 1) * (x - b) := by
  obtain ⟨h, -⟩ := h
  exact ((LegendreNegation.legendre_nonsingular_iff b x y).1 h).1

theorem pt_infinite [IsAlgClosed K] {a : K} (ha : IsLegendreParameter a) : Infinite (Pt a) := by
  have hy : ∀ c : K, ∃ z : K, z ^ 2 = c * (c - 1) * (c - a) := fun c =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  let f : K → Pt a := fun c => Point.some c (hy c).choose (legendre_nonsingular_of_equation ha (hy c).choose_spec)
  refine Infinite.of_injective f fun c c' e => ?_
  exact (co_eq (⟨legendre_nonsingular_of_equation ha (hy c).choose_spec, e.symm⟩ : HasAffineCoordinates₂ (f c') c _) ⟨_, rfl⟩).1

theorem valueAtPlace_zero₂ (a : K) (Q : HPlace K L) : vp a (0 : PtL a L) Q = 0 := by
  have hn : ¬ ∃ P' : Pt a, ∃ x y x' y', HasAffineCoordinates₂ (0 : PtL a L) x y ∧ Val Q x x' ∧ Val Q y y' ∧ HasAffineCoordinates₂ P' x' y' := by
    rintro ⟨_, x, y, _, _, ⟨h, hc⟩, -⟩
    exact Point.some_ne_zero h hc.symm
  simp only [vp, im]
  rw [dif_neg hn]

theorem vp_eq_of_val_coords {a : K} (Q : HPlace K L) {u : PtL a L} {x y : L} {x0 y0 : K} {P : Pt a} (hu : HasAffineCoordinates₂ u x y)
    (hx : Val Q x x0) (hy : Val Q y y0) (hP : HasAffineCoordinates₂ P x0 y0) : vp a u Q = P := by
  have hex : ∃ P' : Pt a, ∃ x y x' y', HasAffineCoordinates₂ u x y ∧ Val Q x x' ∧ Val Q y y' ∧ HasAffineCoordinates₂ P' x' y' :=
    ⟨P, x, y, x0, y0, hu, hx, hy, hP⟩
  simp only [vp, im]
  rw [dif_pos hex]
  obtain ⟨x1, y1, x', y', h0, hx', hy', h1⟩ := hex.choose_spec
  obtain ⟨rfl, rfl⟩ := co_eq hu h0
  obtain rfl := val_uniq Q hx hx'
  obtain rfl := val_uniq Q hy hy'
  exact co_uniq h1 hP

theorem exists_coords_valueAtPlace_of_ne_zero {a : K} (Q : HPlace K L) {u : PtL a L} {x y : L} (hu : HasAffineCoordinates₂ u x y) (h0 : vp a u Q ≠ 0) :
    ∃ x0 y0, Val Q x x0 ∧ Val Q y y0 ∧ HasAffineCoordinates₂ (vp a u Q) x0 y0 := by
  by_cases hex : ∃ P' : Pt a, ∃ x y x' y', HasAffineCoordinates₂ u x y ∧ Val Q x x' ∧ Val Q y y' ∧ HasAffineCoordinates₂ P' x' y'
  · have e : vp a u Q = hex.choose := by simp only [vp, im]; rw [dif_pos hex]
    obtain ⟨x1, y1, x', y', h1, hx', hy', h2⟩ := hex.choose_spec
    obtain ⟨rfl, rfl⟩ := co_eq hu h1
    exact ⟨x', y', hx', hy', e ▸ h2⟩
  · exact absurd (by simp only [vp, im]; rw [dif_neg hex]) h0

theorem coords_constantPoint {a : K} {P : Pt a} {x0 y0 : K} (hP : HasAffineCoordinates₂ P x0 y0) :
    HasAffineCoordinates₂ (ct a P : PtL a L) (algebraMap K L x0) (algebraMap K L y0) := by
  have hns : (LegendreAffineCurve a).Nonsingular x0 y0 := by obtain ⟨h, -⟩ := hP; exact h
  have hns' : (LegendreAffineCurve (algebraMap K L a)).Nonsingular (algebraMap K L x0) (algebraMap K L y0) := by
    have := legendre_nonsingular_algHom a (Algebra.ofId K L) (L := K) (x := x0) (y := y0) (by simpa using hns)
    simpa using this
  have hex : ∃ P' : PtL a L, ∃ x y x' y', HasAffineCoordinates₂ P x y ∧ algebraMap K L x = x' ∧ algebraMap K L y = y' ∧ HasAffineCoordinates₂ P' x' y' :=
    ⟨_, x0, y0, _, _, hP, rfl, rfl, ⟨hns', rfl⟩⟩
  simp only [ct, im]
  rw [dif_pos hex]
  obtain ⟨x1, y1, x', y', h0, hx, hy, h1⟩ := hex.choose_spec
  obtain ⟨rfl, rfl⟩ := co_eq hP h0
  subst hx; subst hy; exact h1

theorem constantPoint_zero₂ (a : K) : (ct a (0 : Pt a) : PtL a L) = 0 := by
  have hn : ¬ ∃ P' : PtL a L, ∃ x y x' y', HasAffineCoordinates₂ (0 : Pt a) x y ∧ algebraMap K L x = x' ∧ algebraMap K L y = y' ∧ HasAffineCoordinates₂ P' x' y' := by
    rintro ⟨_, x, y, _, _, ⟨h, hc⟩, -⟩
    exact Point.some_ne_zero h hc.symm
  simp only [ct, im]
  rw [dif_neg hn]

theorem valueAtPlace_constantPoint {a : K} (Q : HPlace K L) (P : Pt a) : vp a (ct a P : PtL a L) Q = P := by
  rcases co_cases P with h0 | ⟨x0, y0, h⟩
  · rw [h0, constantPoint_zero₂, valueAtPlace_zero₂]
  · exact vp_eq_of_val_coords Q (coords_constantPoint h) (val_const Q x0) (val_const Q y0) h

theorem place_over {F F' : Type} [Field F] [Field F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F')
    (Q : HPlace K F) : ∃ P : HPlace K F', P.1.comap φ.toRingHom = Q.1 := by
  obtain ⟨V, hV⟩ := (LocalSubring.map φ.toRingHom Q.1.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have himg : ∀ x ∈ Q.1, φ.toRingHom x ∈ V := fun x hx => hle ⟨x, hx, rfl⟩
  have hcomap : V.comap φ.toRingHom = Q.1 := by
    ext x
    rw [ValuationSubring.mem_comap]
    refine ⟨fun hx => ?_, himg x⟩
    by_contra hxQ
    have hx0 : x ≠ 0 := fun h => hxQ (h ▸ Q.1.zero_mem)
    have hinv : x⁻¹ ∈ Q.1 := (Q.1.mem_or_inv_mem x).resolve_left hxQ
    let y : (LocalSubring.map φ.toRingHom Q.1.toLocalSubring).toSubring :=
      ⟨φ.toRingHom x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
    have hu : IsUnit (Subring.inclusion hle y) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨φ.toRingHom x, hx⟩, Subtype.ext ?_⟩
      change φ.toRingHom x⁻¹ * φ.toRingHom x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hu' : IsUnit y := hloc.map_nonunit y hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu'
    obtain ⟨w, hw, hwz⟩ := z.2
    have : φ.toRingHom x⁻¹ * φ.toRingHom w = 1 := by
      have := congrArg Subtype.val hz
      simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [hwz]; exact this
    rw [← map_mul, ← map_one φ.toRingHom] at this
    have h2 := φ.toRingHom.injective this
    have : w = x := by
      field_simp at h2; exact h2
    exact hxQ (this ▸ hw)
  refine ⟨⟨V, fun c => ?_, fun h => Q.2.2 ?_⟩, hcomap⟩
  · have := himg _ (Q.2.1 c)
    simpa using this
  · rw [← hcomap, h]; rfl

end C

theorem agree {G : Type} [AddCommGroup G] [Infinite G] (f g : G → G) (A : G →+ G) (c : G)
    (hf : ∀ P, f P = A P + c) (hg : ∀ P Q, g (P + Q) = g P + g Q) (hfin : {P | f P ≠ g P}.Finite) :
    ∀ P, f P = g P := by
  have hex : ∀ P, ∃ R, f R = g R ∧ f (P + R) = g (P + R) := by
    intro P
    have hfin2 := hfin.union (hfin.preimage (add_right_injective P).injOn)
    obtain ⟨R, hR⟩ := hfin2.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_not] at hR
    exact ⟨R, hR.1, hR.2⟩
  have hA : ∀ P, g P = A P := by
    intro P
    obtain ⟨R, h1, h2⟩ := hex P
    rw [hf] at h1 h2
    rw [hg, map_add, ← h1] at h2
    have : A P + (A R + c) = g P + (A R + c) := by rw [← h2]; abel
    exact (add_right_cancel this).symm
  obtain ⟨R, h1, -⟩ := hex 0
  have hc : c = 0 := by rw [hf, hA] at h1; exact add_eq_left.1 h1
  intro P; rw [hf, hA, hc, add_zero]

end PadicSections.G.LtL_T0_A
