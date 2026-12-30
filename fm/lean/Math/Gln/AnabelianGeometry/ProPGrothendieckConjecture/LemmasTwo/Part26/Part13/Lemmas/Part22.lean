import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
theorem s1_bd {k : Type} [Field k] [IsAlgClosed k] (Y : Fn k) (f : Y.F) : ∃ B : ℕ, ∀ V : Place k Y.F, |ord V f| ≤ B := by
  obtain ⟨B, h⟩ := ((ord_finite (k := k) f).image fun V => (ord V f).natAbs).bddAbove
  refine ⟨B, fun V => ?_⟩
  by_cases o : ord V f = 0
  · simp [o]
  · rw [← Int.natCast_natAbs]; exact_mod_cast h ⟨V, o, rfl⟩
theorem s1_of (hs : CurvesPositiveChar.HS) : S1 := by
  intro p hp k _ _ _ Y d x dx _ _ K _ _ kn m g h t m0 h0 mK gK ty hV
  have n1 : ∀ u, d u ≠ 0 → ((d u)⁻¹ • d) u = 1 := fun u o => inv_mul_cancel₀ o
  have g0 : d g ≠ 0 := fun o => by
    let δ : Derivation k Y.F Y.F := .mk' (((coeff 1).restrictScalars k).comp t.toLinearMap) fun a b => by
      simp [coeff_one_mul, ty.1, add_comm, mul_comm]
    have : coeff 1 (t g) = d g * δ x := ((hs p k Y d x dx).2.2.2.1 Y.F).2 (.id _ _) δ g
    simp [o, ty.2, coeff_C] at this
  have H := ((hs p k Y _ g (n1 g g0)).2.2.2.2 t ty).2
  replace mK := mK.resolve_left m0
  have key : ∀ V, ord V m = -K V → -K V ≤ ord V (d g) ∧ (ord V (d g) = -K V → ∃ c, IsUnif V (g - algebraMap k _ c)) := fun V o => by
    have gV : g ∈ V.1 := by
      have n : g ≠ 0 := fun z => g0 (by rw [z, map_zero])
      have := gK.resolve_left (mul_ne_zero n m0) V
      rw [ord_mul V n m0] at this
      rw [mem_iff_ord]; omega
    obtain ⟨u, hu⟩ := exists_isUnif_thm (k := k) V
    obtain ⟨u0, uK⟩ := kn V u hu
    obtain ⟨⟨θ, tθ⟩, -, -, -, b⟩ := hs p k Y _ u (n1 u u0)
    obtain ⟨b1, b2⟩ := b θ tθ
    obtain ⟨c, hc⟩ := exists_value_thm V gV
    obtain ⟨b3, b4⟩ := b2 V 0 (by simpa using hu) _ (sub_mem gV (V.2.1 c))
    have e : coeff 1 (θ (g - algebraMap k _ c)) = d g / d u := by
      have := b1 (g - algebraMap k _ c) 0
      rw [coeff_zero_eq_constantCoeff_apply, tθ.1] at this
      simpa [div_eq_inv_mul] using this.symm
    have r := (mem_iff_ord V _).1 (b3 1)
    rw [e, ord_div V g0 u0] at r
    refine ⟨by omega, fun q => ⟨c, isUnif_of_ord V ?_⟩⟩
    have n : g - algebraMap k _ c ≠ 0 := fun z => g0 (by rw [sub_eq_zero.1 z, d.map_algebraMap])
    have l := ((val_lt_one_iff V _).1 hc).resolve_left n
    refine le_antisymm (not_lt.1 fun z => ?_) l
    have := (b4 2).1 (.inr z) 1 one_lt_two
    rw [HasValueAtPlace₉, map_zero, sub_zero, e, val_lt_one_iff, ord_div V g0 u0, or_iff_right (div_ne_zero g0 u0)] at this
    omega
  have od : ∀ (V : Place k Y.F) (a A : ℕ) c, c ≠ 0 → m ^ p ^ a * (d g / m) ^ A * c ≠ 0 ∧ ord V (m ^ p ^ a * (d g / m) ^ A * c) = (p ^ a : ℕ) * ord V m + A * ord V (d g / m) + ord V c := fun V a A c o => by
    have x := pow_ne_zero (p ^ a) m0
    have y := pow_ne_zero A (div_ne_zero g0 m0)
    exact ⟨mul_ne_zero (mul_ne_zero x y) o, by rw [ord_mul V (mul_ne_zero x y) o, ord_mul V x y, ord_pow, ord_pow]⟩
  obtain ⟨J, hJ⟩ := s1_bd Y h
  refine ⟨J, fun e σ hσ => ⟨fun j => ?_, fun V o q => ?_⟩⟩
  · obtain ⟨B, hB⟩ := s1_bd Y (coeff j (t h) ^ e)
    obtain ⟨B', hB'⟩ := s1_bd Y (d g / m)
    filter_upwards [eventually_ge_atTop B] with A hA
    filter_upwards [eventually_ge_atTop (A * B' + B)] with a ha
    rw [hσ]
    refine (eq_or_ne (coeff j (t h) ^ e) 0).imp (fun z => by rw [z, mul_zero]) fun z V => ?_
    rw [(od V a A _ z).2, Finsupp.smul_apply, nsmul_eq_mul]
    have x := (abs_le.1 (hB V)).1
    have y := (abs_le.1 (hB' V)).1
    have a1 : (A : ℤ) * B' + B ≤ (p ^ a : ℕ) := by exact_mod_cast ha.trans (Nat.lt_pow_self hp.out.one_lt).le
    have a2 : (B : ℤ) ≤ A := by exact_mod_cast hA
    have a3 : (0 : ℤ) ≤ A := Int.natCast_nonneg A
    have a4 : (0 : ℤ) ≤ (p ^ a : ℕ) := Int.natCast_nonneg _
    rcases (mK V).eq_or_lt with o | o
    · obtain ⟨l, u⟩ := key V o.symm
      rw [ord_div V g0 m0, ← o]
      rcases l.eq_or_lt with l | l
      · obtain ⟨c, u⟩ := u l.symm
        have := (mem_iff_ord V _).1 (pow_mem ((H V c u h (hV V o.symm)).1 j) e)
        rw [← l]; nlinarith
      nlinarith
    nlinarith
  obtain ⟨c, u⟩ := (key V o).2 q
  obtain ⟨b3, b4⟩ := H V c u h (hV V o)
  have := mt (b4 (J + 1)).2 (not_or.2 ⟨h0, by have := (abs_le.1 (hJ V)).2; push_cast; omega⟩)
  push Not at this
  obtain ⟨j, j1, j2⟩ := this
  rw [HasValueAtPlace₉, map_zero, sub_zero, val_lt_one_iff, not_or] at j2
  refine ⟨j, by omega, fun A a z => ?_⟩
  have w := od V a A _ (pow_ne_zero e j2.1)
  have := (hσ j A a ▸ z).resolve_left w.1 V
  have r := (mem_iff_ord V _).1 (b3 j)
  rw [w.2, ord_pow, ord_div V g0 m0, o, q, show ord V (coeff j (t h)) = 0 by omega, Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_eq_same] at this
  nlinarith
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
