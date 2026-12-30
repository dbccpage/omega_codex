import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part57
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.TameInertia

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter PowerSeries Finset IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem mem_valuationSubring_of_isIntegral₃ {K A : Type} [Field K] [CommRing A] [Algebra A K] (V : ValuationSubring K) (h : ∀ a, algebraMap A K a ∈ V) {e : K} (i : IsIntegral A e) : e ∈ V := by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.map_of_comp_eq ((algebraMap A K).codRestrict V h) (RingHom.id K) rfl)
  exact y.2
theorem eq_sum_kummer_eigencomponents {K : Type} [Field K] [CharZero K] {δ : RingAut K} {ξ Y : K} {N : ℕ} (N0 : 0 < N) (hξ : IsPrimitiveRoot ξ N) (Y0 : Y ≠ 0) (h : ∀ i : ℕ, (δ ^ i) Y = ξ ^ i * Y) (e : K) :
    e = ∑ j ∈ range N, ((N : K)⁻¹ * ∑ i ∈ range N, (δ ^ i) (e / Y ^ j)) * Y ^ j := by
  have x0 := hξ.ne_zero N0.ne'
  have n0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 N0.ne'
  have : ∀ i j : ℕ, (δ ^ i) (e / Y ^ j) * Y ^ j = (δ ^ i) e * (ξ⁻¹ ^ i) ^ j := fun i j => by
    rw [map_div₀, map_pow, h, mul_pow, inv_pow, inv_pow]; field_simp
  simp only [mul_assoc, ← mul_sum, sum_mul, this]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.2 N0)]
  · simp [n0]
  intro i m o
  have := mul_geom_sum (ξ⁻¹ ^ i) N
  rw [← pow_mul, mul_comm i, pow_mul, hξ.inv.pow_eq_one, one_pow, sub_self] at this
  rw [← mul_sum, (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hξ.inv.pow_ne_one_of_pos_of_lt o (mem_range.1 m))), mul_zero]
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_pow_dvd_natCast_iff (m j : ℕ) : (p : ℤ_[p]) ^ m ∣ j ↔ p ^ m ∣ j := by
  have := PadicInt.pow_p_dvd_int_iff (p := p) m j
  exact_mod_cast this
theorem primitiveRoot_pow_appr_eq_one_iff {F : Type} [CommMonoid F] {θ : F} {m : ℕ} (h : IsPrimitiveRoot θ (p ^ m)) (x : ℤ_[p]) : θ ^ x.appr m = 1 ↔ (p : ℤ_[p]) ^ m ∣ x := by
  rw [h.pow_eq_one_iff_dvd, ← padicInt_pow_dvd_natCast_iff]
  exact (dvd_iff_dvd_of_dvd_sub (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m x))).symm
theorem exists_pow_dvd_character_pow_iff_pow_dvd {O : Type} [Group O] (l : O →* Multiplicative ℤ_[p]) (h : ∃ a b, l a ≠ l b) : ∃ (d : O) (u : ℕ), (∀ e, (p : ℤ_[p]) ^ u ∣ (l e).toAdd) ∧
    ∀ m j, (p : ℤ_[p]) ^ (m + u) ∣ (l (d ^ j)).toAdd ↔ p ^ m ∣ j := by
  classical
  have : ∃ u, ∃ d, Associated (l d).toAdd ((p : ℤ_[p]) ^ u) := by
    obtain ⟨a, b, o⟩ := h
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (l (a / b)).toAdd) (by simpa [sub_eq_zero] using o) PadicInt.irreducible_p
    exact ⟨u, _, hu⟩
  obtain ⟨d, hd⟩ := Nat.find_spec this
  refine ⟨d, Nat.find this, fun e => ?_, fun m j => ?_⟩
  · rcases eq_or_ne (l e).toAdd 0 with o | o
    · simp [o]
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible o PadicInt.irreducible_p
    exact (pow_dvd_pow _ (Nat.find_min' this ⟨e, hu⟩)).trans hu.symm.dvd
  rw [map_pow, toAdd_pow, nsmul_eq_mul, (hd.mul_left _).dvd_iff_dvd_right, pow_add, mul_dvd_mul_iff_right (pow_ne_zero _ PadicInt.irreducible_p.ne_zero), padicInt_pow_dvd_natCast_iff]
theorem eventually_div_pow_lt {ε : ℝ} (e : 0 < ε) (A : ℝ) : ∀ᶠ m : ℕ in atTop, A / (p : ℝ) ^ m < ε :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hp.1.one_lt)).const_div_atTop A).eventually_lt_const e
theorem exists_small_dominant_linear_term (p2 : p ≠ 2) {ρ δ ε : ℝ} (A : ℝ) (ρ0 : 0 < ρ) (δ0 : 0 < δ) (ε0 : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ (ω t : ℕ → ℂ_[p]) (l : Qb p), l ≠ 0 → (1 + l) ^ p = 1 →
    (∀ n, ‖ω n - t n‖ * ρ ^ n ≤ A / p ^ m) → (∀ n, ‖t n‖ * ρ ^ n ≤ A) → ‖t 0‖ ≤ A / p ^ m → δ ≤ ‖t 1‖ → ∃ c : Qb p, c ≠ 0 ∧ ‖c‖ < ε ∧
      ‖c / p ^ m * (c ^ 1 * ω 1) + 2 * l‖ < ‖(l : ℂ_[p])‖ ∧ ∀ n ≠ 1, ‖c / p ^ m * (c ^ n * ω n)‖ * 3 ^ (n + 1) < ‖(l : ℂ_[p])‖ := by
  rcases le_or_gt A 0 with A0 | A0
  · refine .of_forall fun m ω t l _ _ _ h _ o => absurd ((h 1).trans A0) (not_le.2 (mul_pos (δ0.trans_le o) (by positivity)))
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  obtain ⟨e, e0, e1, e2, e3, e4⟩ : ∃ e > 0, e ≤ ε ∧ e ≤ (p : ℝ)⁻¹ / (3 * A) ∧ e ≤ ρ / 3 ∧ e ≤ δ * ρ ^ 2 / (27 * A) :=
    ⟨min ε (min ((p : ℝ)⁻¹ / (3 * A)) (min (ρ / 3) (δ * ρ ^ 2 / (27 * A)))), by positivity, by simp only [← le_min_iff]; exact le_rfl⟩
  filter_upwards [eventually_div_pow_lt (p := p) (mul_pos δ0 ρ0) A, eventually_div_pow_lt (p := p) (by positivity : 0 < e ^ 2 * δ) 1] with m m1 m2 ω t l l0 hl h1 h2 h3 h4
  have q1 : (1 : ℝ) ≤ p ^ m := one_le_pow₀ p1.le
  have l1 := AbsoluteGenusZero.N.norm_lt_one_of_one_add_pow_prime_eq_one hl
  have l2 : (p : ℝ)⁻¹ ≤ ‖l‖ := by
    rw [← norm_pow_pred_eq_inv_of_one_add_pow_eq_one ((map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 l0) (by rwa [← PadicComplex.coe_eq, PadicComplex.norm_extends]) (by simpa using congrArg (algebraMap _ ℂ_[p]) hl), ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact pow_le_of_le_one (norm_nonneg _) l1.le (by have := hp.1.two_le; omega)
  have w : ∀ n, ‖ω n‖ ≤ max ‖ω n - t n‖ ‖t n‖ := fun n => by simpa using IsUltrametricDist.norm_add_le_max (ω n - t n) (t n)
  have w0 : ‖ω 0‖ ≤ A / p ^ m := (w 0).trans (max_le (by simpa using h1 0) h3)
  have wn : ∀ n, ‖ω n‖ * ρ ^ n ≤ A := fun n => (mul_le_mul_of_nonneg_right (w n) (by positivity)).trans (by
    rw [max_mul_of_nonneg _ _ (by positivity)]; exact max_le ((h1 n).trans (div_le_self A0.le q1)) (h2 n))
  have w1 : δ ≤ ‖ω 1‖ := by
    have := IsUltrametricDist.norm_add_le_max (-(ω 1 - t 1)) (ω 1)
    rw [norm_neg, neg_sub, sub_add_cancel] at this
    exact (le_max_iff.1 (h4.trans this)).resolve_left (not_le.2 (lt_of_mul_lt_mul_right (lt_of_le_of_lt (by simpa using h1 1) m1) ρ0.le))
  obtain ⟨o, ho, no⟩ := exists_algebraic_norm_sub_lt_norm (norm_pos_iff.1 (δ0.trans_le w1))
  have o0 : 0 < ‖(o : ℂ_[p])‖ := by rw [PadicComplex.norm_extends, no]; exact δ0.trans_le w1
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * l * p ^ m / o)) two_pos
  replace hc : (c : ℂ_[p]) ^ 2 = -(2 * l * p ^ m / o) := by simpa [map_ofNat, PadicComplex.coe_eq] using congrArg (algebraMap _ ℂ_[p]) hc
  have n2 : ‖(2 : ℂ_[p])‖ = 1 := by
    have := norm_natCast_eq_inv_pow_padicValNat (p := p) two_ne_zero
    rwa [padicValNat.eq_zero_of_not_dvd fun o => p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 o), pow_zero, inv_one, Nat.cast_ofNat] at this
  have nc := congrArg norm hc
  simp only [norm_neg, norm_div, norm_mul, norm_pow, n2, norm_p_padicComplex_eq_inv, PadicComplex.norm_extends, no, one_mul, inv_pow] at nc ⊢
  have L0 := norm_pos_iff.2 l0
  have W0 := δ0.trans_le w1
  have ce : ‖c‖ < e := by
    refine lt_of_pow_lt_pow_left₀ 2 e0.le ?_
    rw [nc, div_lt_iff₀ W0]
    rw [one_div] at m2
    have : 0 < ((p : ℝ) ^ m)⁻¹ := by positivity
    nlinarith [pow_pos e0 2]
  refine ⟨c, fun e => ?_, ce.trans_le e1, ?_, ?_⟩
  · rw [e, norm_zero, zero_pow two_ne_zero] at nc
    exact absurd nc (ne_of_lt (by positivity))
  · have := norm_pos_iff.1 o0
    have : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
    rw [show c / p ^ m * (c ^ 1 * ω 1) + 2 * l = -(2 * l * ((ω 1 - o) / o)) by
      rw [show c / p ^ m * (c ^ 1 * ω 1) = c ^ 2 / p ^ m * ω 1 by ring, hc]; field_simp; ring]
    simp only [norm_neg, norm_div, norm_mul, n2, PadicComplex.norm_extends, no, one_mul]
    exact mul_lt_of_lt_one_right L0 ((div_lt_one W0).2 ho)
  rintro (_ | _ | n) o1
  · rw [le_div_iff₀ (by positivity)] at w0 e2
    calc _ = ‖c‖ * 3 * (‖ω 0‖ * p ^ m) := by field_simp; ring
      _ ≤ ‖c‖ * 3 * A := by gcongr
      _ < _ := by nlinarith
  · simp at o1
  rw [le_div_iff₀ (by positivity)] at e4
  calc _ = ‖c‖ ^ 2 * p ^ m * (27 * ‖c‖ / ρ ^ 2) * (3 * ‖c‖ / ρ) ^ n * (‖ω (n + 1 + 1)‖ * ρ ^ (n + 1 + 1)) := by rw [div_pow]; field_simp; ring
    _ ≤ ‖c‖ ^ 2 * p ^ m * (27 * ‖c‖ / ρ ^ 2) * 1 * A := by
      gcongr
      exacts [pow_le_one₀ (by positivity) ((div_le_one ρ0).2 (by linarith)), wn _]
    _ = ‖l‖ * (‖c‖ * (27 * A) / (‖ω 1‖ * ρ ^ 2)) := by rw [nc]; field_simp
    _ < _ := mul_lt_of_lt_one_right L0 ((div_lt_one (by positivity)).2 (by nlinarith [pow_pos ρ0 2]))
variable {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {x : T.KK} {W : ValuationSubring T.KK}
theorem action_mem_discRegularFunctions (q : Y.Q) {a : T.KK} (h : a ∈ DiscRegularFunctions₂ T x W) : T.af q a ∈ DiscRegularFunctions₂ T x W := by
  obtain ⟨c, c0, i⟩ := h
  have s : ModelLocalRing (fx (Qb p) T.af ⊤) x W ⊆ (fx (Qb p) T.af ⊤).toSubfield.toSubring := by
    rintro a ⟨y, _, _, b, m, o, e⟩
    have b0 : b ≠ 0 := by rintro rfl; simp at o
    simpa [b0] using div_mem e.1 m.1
  have := i.map_of_comp_eq (RingHom.id _) (T.af q).toRingHom (RingHom.ext fun b => ((tower_mem_fixedField_iff T ⊤ _).1 (Subring.closure_le.2 s b.2) q trivial).symm)
  exact ⟨c, c0, by simpa [Algebra.smul_def, T.lin.1] using this⟩
theorem exists_subring_discRegularFunctions (auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g) (h : ∀ a, a ∈ DiscRegularFunctions₂ T x W ↔ ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → a ∈ V) : ∃ R : Subalgebra (Qb p) T.KK, (∀ a, a ∈ R ↔ a ∈ DiscRegularFunctions₂ T x W) ∧ (∀ a n, n ≠ 0 → a ^ n ∈ R → a ∈ R) ∧
    ∀ (d : Derivation (Qb p) T.KK T.KK) z, ∀ r ∈ R, r ∈ fx (Qb p) T.af ⊤ → IsDiscPoint₂ T x W z → d r = 1 → (∀ a ∈ R, d a ∈ R) → tlP R d z r := by
  let R : Subalgebra (Qb p) T.KK :=
    { carrier := DiscRegularFunctions₂ T x W
      mul_mem' := fun o o' => (h _).2 fun V m => mul_mem ((h _).1 o V m) ((h _).1 o' V m)
      add_mem' := fun o o' => (h _).2 fun V m => add_mem ((h _).1 o V m) ((h _).1 o' V m)
      algebraMap_mem' := fun c => (h _).2 fun V m => m.1.2 _ (isAlgebraic_algebraMap c) }
  refine ⟨R, fun _ => Iff.rfl, fun a n o m => (h _).2 fun V s => ?_, fun d z r m mx pn dx dm => ?_⟩
  · have := (h _).1 m V s
    rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff o, V.valuation_le_one_iff] at this
  have ht : Transcendental (Qb p) r := fun h => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ r (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    simp at dx
  have al : Algebra.IsAlgebraic (Qb p)⟮r⟯ T.KK := ⟨fun w => let ⟨U, h⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 w; (MarkedExtensions₂.M.isAlgebraic_and_exists_primitive_element_fixed_field T auxiliaryFullCondition mx ht U.toOpenSubgroup).1 w ((tower_mem_fixedField_iff T _ w).2 h)⟩
  refine ⟨dm, pn.1, pn.2.1, m, dx, al, fun e => ?_⟩
  obtain ⟨⟨y, my⟩, y0, i⟩ := ((isAlgebraic_adjoin_iff_top.1 al).1 e).exists_integral_multiple
  obtain ⟨q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval (Qb p) r ▸ my
  exact ⟨q, fun o => y0 (Subtype.ext (by simp [o])), (h _).2 fun V s => mem_valuationSubring_of_isIntegral₃ V (fun a => (h _).1 (Algebra.adjoin_le (S := R) (Set.singleton_subset_iff.2 m) a.2) V s) i⟩
end ProPGrothendieck.CurveTowers.O
