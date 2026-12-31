import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.TwistAwayFromPlaces
import Gln.AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.LevelCardinality
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem orthogonality_of_rankinSelberg_of_premises : RankinSelbergForAll → HOrth2 → _root_.PadicSections.G.FunctionFieldLanglands.B2.ChartPointsAndPlaces → CuspidalStrongMultiplicityOne := by
  intro hR hO hX l _ ka K _ _ _ C _ S j sq h hl hs k A A' cA cA'
  have t1 : ∀ (B : Sat ka K (PadicAlgCl l)) V, B.tw 1 V = B V := fun B V => by simp [Sat.tw]
  refine ⟨fun hf V hV => ?_, fun e he hf => ?_⟩
  · rw [← t1 A']
    refine eq_twist_away_of_eq_twist_away hR hX j h hl hs Set.subset_union_left (h.2.2.2.2.1.union (hf.image (·.1))) cA cA' one_ne_zero (fun W hW => ?_) V hV
    rw [t1]; by_contra t; exact hW (Or.inr ⟨W, t, rfl⟩)
  obtain ⟨S', h1, h2, h3⟩ : ∃ S' : ValuationSubringSet K, S ⊆ S' ∧ S'.Finite ∧ ∀ V : P ka K, V.1 ∉ S' → (A V).map (· ^ (e / Nat.gcd e V.deg)) = (A' V).map (· ^ (e / Nat.gcd e V.deg)) :=
    ⟨_, Set.subset_union_left, h.2.2.2.2.1.union (hf.image (·.1)), fun W hW => by by_contra t; exact hW (Or.inr ⟨W, t, rfl⟩)⟩
  have h' := ok_mono_of_finite h h1 h2
  have dA : Cusp k sq S' A := cusp_mono₂ (fun V a => h1 a) cA
  have dA' : Cusp k sq S' A' := cusp_mono₂ (fun V a => h1 a) cA'
  obtain ⟨io⟩ := padicAlgClEmbedsComplex_holds l ‹_›
  obtain ⟨-, pl, p0, p⟩ := hX l ka K C S' j sq h' hl hs
  have av : ∀ (B : Sat ka K (PadicAlgCl l)) n, ∀ z ∈ RationalChartPoints C S' n, B.av C n z = psm (B (pl z)) (n / (pl z).deg) := fun B n z ⟨⟨s, a, _⟩, _⟩ => sat_av_eq_psm h B n a (p0 z s a)
  have eq : ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S' n, A'.av C n z = A.av C n z := fun n hn hd z hz => by
    obtain ⟨a, b, -⟩ := (p n hn).2.1 z hz
    obtain ⟨m, hm⟩ : e / Nat.gcd e (pl z).deg ∣ n / (pl z).deg := by
      refine Nat.dvd_div_of_mul_dvd ?_
      rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm]
      exact Nat.lcm_dvd hd b
    rw [av _ n z hz, av _ n z hz, hm, ← powerSum_map_pow, ← powerSum_map_pow, h3 _ a]
  have r1 : 1 < ‖io sq‖ := by
    have : ‖io sq‖ ^ 2 = ((C.p ^ C.f : ℕ) : ℝ) := by rw [← norm_pow, ← map_pow, hs, map_natCast, Complex.norm_natCast]
    have q : (1 : ℝ) < ((C.p ^ C.f : ℕ) : ℝ) := by exact_mod_cast Nat.one_lt_pow (Nat.one_le_iff_ne_zero.1 (DegreeCharacterDensity.chr h).2.2) h.1.one_lt
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [this, one_pow]; exact q)
  obtain ⟨e₀, c₀, d₀, q1, -, q2, q3⟩ := hO l ka K C S' j sq h' hl hs k k A A io dA dA
  obtain ⟨q4, q5, -⟩ := q2 rfl
  obtain ⟨M, hM⟩ := eventually_mul_rpow_lt_pow_div_two (c := c₀) r1 q1
  have ge : ∀ m, m ≤ e * e₀ * m := fun m => Nat.le_mul_of_pos_left _ (Nat.mul_pos he q4)
  have big : ∀ n, 1 ≤ n → M ≤ n → e₀ ∣ n → ‖io sq‖ ^ (2 * n) / 2 < ‖∑ᶠ z ∈ RationalChartPoints C S' n, io (A.av C n z) * (starRingEnd ℂ) (io (A.av C n z))‖ := fun n a b c => by
    have u := (q3 (Or.inr rfl) n a fun _ => c).trans_lt (hM n b)
    have v := norm_sub_norm_le ((e₀ : ℂ) * io sq ^ (2 * n)) (∑ᶠ z ∈ RationalChartPoints C S' n, io (A.av C n z) * (starRingEnd ℂ) (io (A.av C n z)))
    rw [norm_sub_rev, norm_mul, norm_pow, Complex.norm_natCast] at v
    have w := le_mul_of_one_le_left (pow_nonneg (norm_nonneg (io sq)) (2 * n)) (show (1 : ℝ) ≤ e₀ by exact_mod_cast q4)
    linarith
  obtain ⟨c, hc⟩ : A.IsUnramifiedTwist₂ S' A' := by
    by_contra nt
    obtain ⟨e₁, c₁, d₁, s1, s2, -, s3⟩ := hO l ka K C S' j sq h' hl hs k k A A' io dA dA'
    obtain ⟨M', hM'⟩ := eventually_mul_rpow_lt_pow_div_two (c := c₁) r1 s1
    have g := ge (M + M' + 1)
    have u := (s3 (Or.inl nt) _ (le_trans (by omega) g) fun t => (nt ⟨1, fun V _ => by rw [t1, t]⟩).elim).trans_lt (hM' _ (le_trans (by omega) g))
    rw [s2 nt, Nat.cast_zero, zero_mul, sub_zero, finsum_mem_congr rfl fun z hz => by rw [eq _ (le_trans (by omega) g) ((dvd_mul_right _ _).mul_right _) z hz]] at u
    exact lt_asymm u (big _ (le_trans (by omega) g) (le_trans (by omega) g) ((dvd_mul_left _ _).mul_right _))
  have pw : ∀ m, M + 1 ≤ m → c ^ (e * e₀ * m) = 1 := fun m hm => by
    have g := ge m
    have n1 : 1 ≤ e * e₀ * m := by omega
    by_contra t
    have u := big _ n1 (by omega) ((dvd_mul_left _ _).mul_right _)
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_, norm_zero] at u
    · exact lt_asymm u (by positivity)
    have v := eq _ n1 ((dvd_mul_right _ _).mul_right _) z hz
    obtain ⟨a, b, -⟩ := (p _ n1).2.1 z hz
    have w : A'.av C (e * e₀ * m) z = c ^ (e * e₀ * m) * A.av C (e * e₀ * m) z := by
      rw [av _ _ z hz, av _ _ z hz, hc _ a]
      simp only [Sat.tw, psm, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, ← pow_mul, Nat.mul_div_cancel' b]
    have y : A.av C (e * e₀ * m) z = 0 := by_contra fun y => t (mul_right_cancel₀ y (by rw [← w, v, one_mul]))
    rw [y, map_zero, zero_mul]
  have pw1 : (c ^ e) ^ e₀ = 1 := by
    have := pw (M + 1 + 1) (by omega)
    rwa [mul_add_one, pow_add, pw _ le_rfl, one_mul, pow_mul] at this
  have c1 : c ^ e ≠ 0 := fun t => by rw [t, zero_pow (by omega)] at pw1; exact zero_ne_one pw1
  exact ⟨c, eq_twist_away_of_eq_twist_away hR hX j h hl hs h1 h2 cA' cA (fun t => c1 (by rw [t, zero_pow (by omega)])) hc,
    fun H => H _ (eq_twist_away_of_eq_twist_away hR hX j h hl hs h1 h2 cA cA c1 ((q5 _).2 pw1))⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
