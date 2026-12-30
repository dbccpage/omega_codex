import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part13

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem exists_reduced_functions_separating (M : GaussModel b F) (w : M.SpecialFibrePlace) (hw : w.2.1.valuation (M.red w.1 M.t) < 1) : ∃ h : ∀ j, M.Fb j, Val w.2 (h w.1) 1 ∧
    ∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t ∈ w'.2.1 → h w'.1 ∈ w'.2.1 ∧
      (w' ≠ w → (¬ M.Gd w' ∨ w'.2.1.valuation (M.red w'.1 M.t) < 1) → w'.2.1.valuation (h w'.1) < 1) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨i, W⟩ := w
  have hF := (M.rd i).1
  have t0 : M.red i M.t ≠ 0 := red_ne_zero_of_valuation_eq_one M i (IntegralClosureSubalgebra.t_val i)
  obtain ⟨P, hP⟩ := exists_pole_of_valuation_lt_one hF t0 hw
  have hfin : {Z : HPlace κ (M.Fb i) | Z ≠ W ∧ M.red i M.t ∈ Z.1 ∧ (¬ M.Gd ⟨i, Z⟩ ∨ Z.1.valuation (M.red i M.t) < 1)}.Finite := by
    refine (((hM3 l Ω κ F b M).1.preimage (f := Sigma.mk i) sigma_mk_injective.injOn).union (ZeroSetFiniteness.finite_valuation_ne_one₂ hF t0)).subset ?_
    rintro Z ⟨-, -, h | h⟩
    exacts [Or.inl h, Or.inr h.ne]
  obtain ⟨y, hy1, hy2, hy3⟩ := exists_val_one_val_zero_regular_off_place hF W P hfin.toFinset (by simp)
    (by rintro rfl; exact hP ((ValuationSubring.valuation_le_one_iff _ _).1 hw.le)) (by simp [hP])
  refine ⟨Pi.single i y, by simpa using hy1, ?_⟩
  rintro ⟨j, Z⟩ hZ
  by_cases hj : j = i
  · subst hj
    simp only [Pi.single_eq_same]
    refine ⟨hy3 Z (by rintro rfl; exact hP hZ), fun h1 h2 => DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 (hy2 Z ?_)⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨by rintro rfl; exact h1 rfl, hZ, h2⟩
  · simp only [Pi.single_eq_of_ne hj]
    exact ⟨zero_mem _, fun _ _ => by simp⟩
theorem exists_mem_valuationSubrings_of_annulus (M : GaussModel b F) (w : M.SpecialFibrePlace) (hw : w.2.1.valuation (M.red w.1 M.t) < 1) : ∃ (u : F) (d : Ω) (N : ℕ), d ≠ 0 ∧ ‖b.j d‖ < 1 ∧
    (∀ i, u ∈ M.V i) ∧ Val w.2 (M.red w.1 u) 1 ∧ (∀ w' : M.SpecialFibrePlace, w' ≠ w → Val w'.2 (M.red w'.1 M.t) 0 → Val w'.2 (M.red w'.1 u) 0) ∧
    (∀ P : HPlace Ω F, M.t ∈ P.1 → M.t⁻¹ ∈ P.1 → u ∈ P.1) ∧
    ∀ V : ValuationSubring F, (∀ c ∈ b.O, algebraMap Ω F c ∈ V) → M.t ∈ V → algebraMap Ω F d * M.t⁻¹ ^ N ∈ V → u ∈ V := by
  obtain ⟨h, h1, h2⟩ := exists_reduced_functions_separating M w hw
  obtain ⟨-, m, hm⟩ := hM3 l Ω κ F b M
  have hwm : M.red w.1 M.t ∈ w.2.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hw.le
  have hH : Val w.2 (h w.1 * h w.1 ^ m) 1 := by
    rw [← pow_succ']; exact ZeroSetFiniteness.val_pow_one h1 (h2 w hwm).1 _
  obtain ⟨a, ha, ra⟩ := hm M.t (Or.inl rfl) (fun j => M.red j M.t ^ m * (h j * h j ^ m)) fun w' hw' => by
    have k := (h2 w' hw').1
    refine ⟨mul_mem (pow_mem hw' _) (mul_mem k (pow_mem k _)), fun hb => ?_⟩
    by_cases e : w' = w
    · subst e
      exact ZeroSetFiniteness.vanishesToOrder_mul_right (ZeroSetFiniteness.vanishesToOrder_pow hw) (mul_mem k (pow_mem k _))
    · exact ZeroSetFiniteness.vanishesToOrder_mul_left (pow_mem hw' _) (ZeroSetFiniteness.vanishesToOrder_mul_left k (ZeroSetFiniteness.vanishesToOrder_pow ((h2 w' hw').2 e (Or.inl hb))))
  obtain ⟨a', ha', ra'⟩ := hm M.t (Or.inl rfl) (fun j => (h j * h j ^ m) * (h j * h j ^ m - 1) ^ m) fun w' hw' => by
    have k := (h2 w' hw').1
    have k1 := mul_mem k (pow_mem k m)
    have k2 := pow_mem (sub_mem k1 w'.2.1.one_mem) m
    refine ⟨mul_mem k1 k2, fun hb => ?_⟩
    by_cases e : w' = w
    · subst e
      refine ZeroSetFiniteness.vanishesToOrder_mul_left k1 (ZeroSetFiniteness.vanishesToOrder_pow ?_)
      have := hH
      unfold ArtinSchreierPicard.Val PadicSections.V.IsValueAtPlace at this
      rwa [map_one] at this
    · exact ZeroSetFiniteness.vanishesToOrder_mul_right (ZeroSetFiniteness.vanishesToOrder_mul_left k (ZeroSetFiniteness.vanishesToOrder_pow ((h2 w' hw').2 e (Or.inl hb)))) k2
  have t0 := IntegralClosureSubalgebra.t_ne M
  have aV := ZeroSetFiniteness.itV M hM1 (Or.inl rfl) ha
  have aV' := ZeroSetFiniteness.itV M hM1 (Or.inl rfl) ha'
  set u := a * M.t⁻¹ ^ m with hu
  have uV : ∀ i, u ∈ M.V i := fun i => mul_mem (aV i) (pow_mem (IntegralClosureSubalgebra.u_mem i) _)
  have ru : ∀ i, M.red i u = h i * h i ^ m := fun i => by
    have := red_ne_zero_of_valuation_eq_one M i (IntegralClosureSubalgebra.t_val i)
    rw [hu, IntegralClosureSubalgebra.red_mul (aV i) (pow_mem (IntegralClosureSubalgebra.u_mem i) _), IntegralClosureSubalgebra.red_pow (IntegralClosureSubalgebra.u_mem i), ReductionValueUniqueness.red_inv M (IntegralClosureSubalgebra.t_mem i) (IntegralClosureSubalgebra.u_mem i) t0, ra,
      mul_right_comm, ← mul_pow, mul_inv_cancel₀ this, one_pow, one_mul]
  have ez : M.t ^ (m * (m + 1)) * (u * (u - 1) ^ m - a') = a * (a - M.t ^ m) ^ m - M.t ^ (m * (m + 1)) * a' := by
    have e1 : M.t ^ m * u = a := by rw [hu, mul_left_comm, ← mul_pow, mul_inv_cancel₀ t0, one_pow, mul_one]
    have e2 : a - M.t ^ m = M.t ^ m * (u - 1) := by rw [mul_sub, e1, mul_one]
    rw [e2, mul_pow, pow_mul, pow_succ]
    conv_rhs => rw [← e1]
    ring
  have tI : M.t ∈ IntegralClosureSubalgebra.I b M.t := IntegralClosureSubalgebra.mem_u M.t
  have hz : M.t ^ (m * (m + 1)) * (u * (u - 1) ^ m - a') ∈ IntegralOverChart b M.t := by
    rw [ez, IntegralClosureSubalgebra.mem_It_iff_mem_I]
    exact sub_mem (mul_mem ha (pow_mem (sub_mem ha (pow_mem tI _)) _)) (mul_mem (pow_mem tI _) ha')
  obtain ⟨d, d0, d1, d2⟩ := exists_inv_mul_mem_It_of_forall_red_eq_zero M w.1 hz fun i => by
    have k1 := sub_mem (uV i) (M.V i).one_mem
    have k2 := mul_mem (uV i) (pow_mem k1 m)
    rw [IntegralClosureSubalgebra.red_mul (pow_mem (IntegralClosureSubalgebra.t_mem i) _) (sub_mem k2 (aV' i)), IntegralClosureSubalgebra.red_sub k2 (aV' i), IntegralClosureSubalgebra.red_mul (uV i) (pow_mem k1 m),
      IntegralClosureSubalgebra.red_pow k1, IntegralClosureSubalgebra.red_sub (uV i) (M.V i).one_mem, IntegralClosureSubalgebra.red_one, ru, ra', sub_self, mul_zero]
  refine ⟨u, d, m * (m + 1), d0, d1, uV, by rw [ru]; exact hH, fun w' e hw' => ?_,
    fun P p1 p2 => mul_mem (mem_valuationSubring_of_mem_It (fun c _ => P.2.1 c) p1 ha) (pow_mem p2 _), fun V hV p1 p2 => ?_⟩
  · have k := DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 hw'
    obtain ⟨k1, k2⟩ := h2 w' ((ValuationSubring.valuation_le_one_iff _ _).1 k.le)
    rw [ru]
    exact ZeroSetFiniteness.val_mul_zero (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 (k2 e (Or.inr k))) (pow_mem k1 _)
  · have k := add_mem (mul_mem p2 (mem_valuationSubring_of_mem_It hV p1 d2)) (mem_valuationSubring_of_mem_It hV p1 ha')
    have dF : algebraMap Ω F d ≠ 0 := (_root_.map_ne_zero _).2 d0
    refine mem_valuationSubring_of_mul_sub_one_pow_mem V (m := m) ?_
    convert k using 1
    rw [map_inv₀, inv_pow]
    have := pow_ne_zero (m * (m + 1)) t0
    generalize M.t ^ (m * (m + 1)) = T at this ⊢
    field_simp
    ring
end ProPGrothendieck.PlaceModelReduction.L
