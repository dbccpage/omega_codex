import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.PointClasses
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerClassLevels
open NumberField IsDedekindDomain
variable {k : Type} [Field k] [NumberField k]

theorem b1_mul (v : HeightOneSpectrum (𝓞 k)) (y z : kˣ) : ord v (y * z) = ord v y + ord v z := by
  unfold ord
  rw [Units.val_mul, map_mul, WithZero.log_mul (by simp) (by simp)]
  ring

theorem b1_zpow (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) (n : ℤ) : ord v (y ^ n) = n * ord v y := by
  unfold ord
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem b1_div (v : HeightOneSpectrum (𝓞 k)) (y z : kˣ) : ord v (y / z) = ord v y - ord v z := by
  rw [div_eq_mul_inv, b1_mul, ← zpow_neg_one, b1_zpow]
  ring

theorem b1_unit (y : kˣ) (h : ∀ v, ord v y = 0) :
    ∃ ε : (𝓞 k)ˣ, y = Units.map (algebraMap (𝓞 k) k).toMonoidHom ε := by
  have h1 : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (y : k) = 1 := fun v => by
    have := h v
    rw [ord, neg_eq_zero] at this
    rw [← WithZero.exp_log (x := v.valuation k (y : k)) (by simp), this, WithZero.exp_zero]
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (y : k)
    fun v => (h1 v).le
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k (y : k)⁻¹
    fun v => by rw [map_inv₀, h1 v, inv_one]
  have hab : a * b = 1 := RingOfIntegers.coe_injective (by
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ y.ne_zero])
  exact ⟨Units.mkOfMulEqOne a b hab, Units.ext ha.symm⟩

theorem b1_gen (v : HeightOneSpectrum (𝓞 k)) : ∃ π : kˣ, ord v π = classNumber k ∧
    ∀ w, w ≠ v → ord w π = 0 := by
  classical
  have hv := mem_nonZeroDivisors_of_ne_zero (M₀ := Ideal (𝓞 k)) v.ne_bot
  have hp : (v.asIdeal ^ classNumber k).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv _)]
    have : (⟨v.asIdeal ^ classNumber k, pow_mem hv _⟩ : nonZeroDivisors (Ideal (𝓞 k))) =
      ⟨v.asIdeal, hv⟩ ^ classNumber k := rfl
    rw [this, map_pow]
    exact pow_card_eq_one
  obtain ⟨π, hπ⟩ := hp
  have hπ' : Ideal.span {π} = v.asIdeal ^ classNumber k := hπ.symm
  have h0 : π ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ v.ne_bot (hπ'.symm.trans (Ideal.span_singleton_eq_bot.2 rfl))
  refine ⟨Units.mk0 (π : k) (by simpa using h0), ?_, fun w hw => ?_⟩
  · have h1 : v.valuation k (π : k) = v.intValuation π := v.valuation_of_algebraMap π
    rw [ord, Units.val_mk0, h1, v.intValuation_if_neg h0, hπ', WithZero.log_exp, neg_neg,
      Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.2 v.ne_bot)
        v.associates_irreducible, Associates.count_self v.associates_irreducible, mul_one]
  · have h1 : w.valuation k (π : k) = 1 := w.valuation_eq_one_iff_notMem.2 fun h => by
      have h2 : v.asIdeal ^ classNumber k ≤ w.asIdeal := by
        rw [← hπ']
        exact (Ideal.span_singleton_le_iff_mem _).2 h
      have h3 := w.isPrime.le_of_pow_le h2
      exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h3).symm)
    rw [ord, Units.val_mk0, h1, WithZero.log_one, neg_zero]

theorem b1_vec (n : HeightOneSpectrum (𝓞 k) →₀ ℤ) :
    ∃ g : kˣ, ∀ v, ord v g = classNumber k * n v := by
  classical
  induction n using Finsupp.induction_linear with
  | zero => exact ⟨1, fun v => by simp [ord]⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a * b, fun v => by rw [b1_mul, ha, hb, Finsupp.add_apply, mul_add]⟩
  | single w c =>
    obtain ⟨π, h1, h2⟩ := b1_gen w
    refine ⟨π ^ c, fun v => ?_⟩
    rw [b1_zpow]
    by_cases h : v = w
    · rw [h, h1, Finsupp.single_eq_same, mul_comm]
    · rw [h2 v h, Finsupp.single_eq_of_ne h, mul_zero, mul_zero]

theorem b1_lev (y : kˣ) (n : HeightOneSpectrum (𝓞 k) →₀ ℤ) (M : ℕ)
    (h : ∀ v, ord v y ≡ n v [ZMOD ((M * classNumber k : ℕ) : ℤ)]) :
    ∃ g : kˣ, ∀ v, ord v (y / g ^ M) = n v := by
  obtain ⟨n', hn'⟩ : ∃ n' : HeightOneSpectrum (𝓞 k) →₀ ℤ, ∀ v, ord v y = n' v :=
    ⟨Finsupp.ofSupportFinite (fun v => ord v y) ((In.in_fin y).subset fun v hv h1 => hv (by
      simp only [ord, h1, WithZero.log_one, neg_zero])), fun v => rfl⟩
  obtain ⟨g, hg⟩ := b1_vec ((n' - n).mapRange (· / ((M * classNumber k : ℕ) : ℤ)) (by simp))
  refine ⟨g, fun v => ?_⟩
  have h1 := Int.mul_ediv_cancel' (h v).symm.dvd
  rw [b1_div, ← zpow_natCast, b1_zpow, hg, Finsupp.mapRange_apply, Finsupp.sub_apply, ← hn',
    ← mul_assoc, ← Nat.cast_mul, h1]
  ring

theorem b1_main : B1_Cut := by
  intro k _ _ x ⟨n, hn⟩
  let h : ℕ+ := ⟨classNumber k, classNumber_pos k⟩
  obtain ⟨g, hg⟩ := b1_lev (x.1 (1 * h)) n 1 fun v => hn v (1 * h)
  refine ⟨x.1 (1 * h) / g ^ 1, fun M => ?_⟩
  obtain ⟨g', hg'⟩ := b1_lev (x.1 (M * h)) n M fun v => hn v (M * h)
  obtain ⟨ε, hε⟩ := b1_unit (x.1 (M * h) / g' ^ (M : ℕ) / (x.1 (1 * h) / g ^ 1)) fun v => by
    rw [b1_div, hg, hg', sub_self]
  obtain ⟨w, hw⟩ := x.2 M (M * h) (dvd_mul_right _ _)
  refine ⟨ε, g' / w, ?_⟩
  rw [← hε, mul_div_cancel, div_pow, div_mul_div_cancel, hw, mul_div_cancel_right]
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.KummerClassLevels
