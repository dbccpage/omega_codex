import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part08
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Finset
open AbsoluteGrothendieck.L0 (Qb)
def spS {K : Type} [Field K] (f : Cubic K) (a : K) : Cubic K := ⟨1, f.b + 3 * a, f.c + 2 * a * f.b + 3 * a ^ 2, a ^ 3 + f.b * a ^ 2 + f.c * a + f.d⟩
theorem sq_eq_cubic_of_onCubic {K : Type} [Field K] {f : Cubic K} {x y : K} (h : LiesOnCubicCurve f x y) : y ^ 2 = x ^ 3 + f.b * x ^ 2 + f.c * x + f.d := by simpa [Cubic.toPoly, h.1] using h.2.2
theorem onCubic_shift_sub {K : Type} [Field K] {f : Cubic K} {x y : K} (h : LiesOnCubicCurve f x y) (a : K) : LiesOnCubicCurve (spS f a) (x - a) y := by
  refine ⟨rfl, ?_, ?_⟩
  · convert h.2.1 using 1
    simp only [Cubic.discr, spS, h.1]; ring
  simp only [sq_eq_cubic_of_onCubic h, Cubic.toPoly, spS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {s s' x y : F}
theorem absoluteValue_derivation_eq_of_sm (h : IsSmoothWithCoordinate v D L s) (h' : IsSmoothWithCoordinate v D L s') : v (D s') = v (D s) :=
  le_antisymm ((h.2.2.2.2 _ h'.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) h'.1.2.1)) ((h'.2.2.2.2 _ h.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) h.1.2.1))
variable (p2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include p2 hv hc
section
variable (sw : BestShiftCoordinate) {e₁ e₂ : Qb p} {f : Cubic (Qb p)} (hf : f = ⟨1, -e₁ - e₂, e₁ * e₂, 0⟩) (S : IsSmoothWithCoordinate v D L s) (on : LiesOnCubicCurve (f.map (algebraMap _ F)) x y) (d : y = D x / 2) (ad : adjoin (Qb p) {x, y} = L)
include sw hf S on d ad
theorem absoluteValue_bounds_le_derivation_sq : ∃ a : Qb p, ∀ W, W = x - algebraMap _ F a → W ≠ 0 ∧ (∀ c : Qb p, v (W - algebraMap _ F c) = max (v W) ‖c‖) ∧ v y = v (D s) * v W ∧ v W ≤ v (D s) ^ 2 ∧ ‖a‖ ≤ v (D s) ^ 2 ∧ ‖e₁‖ ≤ v (D s) ^ 2 ∧ ‖e₂‖ ≤ v (D s) ^ 2 := by
  obtain ⟨a, b, h1, h2, -⟩ := sw p F v D L p2 hv hc s f x y S on ad
  refine ⟨a, fun W e => ?_⟩
  rw [← e] at h1
  have sm : ∀ z, v (b⁻¹ • z) = ‖b‖⁻¹ * v z := fun z => by rw [Algebra.smul_def, map_mul, hc, norm_inv]
  have v1 : ‖b‖⁻¹ * v W = 1 := by rw [← sm]; exact le_antisymm h1.1.2.1 (by simpa [hp.out.ne_zero] using h1.1.2.2 0 (zero_mem _))
  have v2 : ‖b‖ = v W := by simpa using (eq_inv_of_mul_eq_one_right v1).symm
  have r0 : 0 < v W := v.pos fun o => by simp [o] at v1
  have g : ∀ c : Qb p, v (W - algebraMap _ F c) = max (v W) ‖c‖ := fun c => by
    have l := h2 (a + c)
    rw [map_add, ← sub_sub, ← e, v2] at l
    refine le_antisymm (hc c ▸ s0_sub hv _ _) (max_le l ?_)
    simpa [hc, l] using s0_sub hv W (W - algebraMap _ F c)
  have vy : v y = v (D s) * v W := by
    have := s0_nat hc 2
    rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2), Nat.cast_ofNat] at this
    rw [← absoluteValue_derivation_eq_of_sm S h1, D.map_smul, sm, d, map_div₀, this, e, map_sub, D.map_algebraMap, sub_zero, ← e, mul_right_comm, v1, one_mul, div_one]
  have q : (v (D s) * v W) ^ 2 = max (v W) ‖-a‖ * max (v W) ‖e₁ - a‖ * max (v W) ‖e₂ - a‖ := by
    rw [← vy, ← map_pow, ← g, ← g, ← g, ← map_mul, ← map_mul, sq_eq_cubic_of_onCubic on, e, hf]
    congr 1
    simp only [Cubic.map, map_sub, map_neg, map_mul, map_zero]; ring
  have k : ∀ i j l : ℝ, (v (D s) * v W) ^ 2 = max (v W) i * max (v W) j * max (v W) l → v W ≤ v (D s) ^ 2 ∧ l ≤ v (D s) ^ 2 := fun i j l o => max_le_iff.1 (le_of_mul_le_mul_left (a := v W * v W) (by
    rw [show v W * v W * v (D s) ^ 2 = (v (D s) * v W) ^ 2 by ring, o]
    gcongr <;> exact le_max_left _ _) (by positivity))
  have k0 := k _ _ _ (q.trans (mul_rotate _ _ _))
  exact ⟨v.pos_iff.1 r0, g, vy, k0.1, by simpa using k0.2, by simpa using norm_sub_le_of_both_le (k _ _ _ (q.trans (mul_right_comm _ _ _))).2 k0.2, by simpa using norm_sub_le_of_both_le (k _ _ _ q).2 k0.2⟩
theorem norm_mul_sq_sub_one_and_mul_cube_sub_one_le (fs : SmallTranslationNearOrigin) {ξ η δ : Qb p} {ε : ℝ} (o : LiesOnCubicCurve f ξ η) (δ0 : δ ≠ 0) (ε1 : ε < 1) (l : ‖δ‖ * v (D s) ≤ ε) (H : ∀ i : ℤˣ, ∃ σ : F →ₐ[Qb p] F,
    σ x = spX (algebraMap _ F f.b) x y (algebraMap _ F ξ) (algebraMap _ F (i • η)) ∧ ∀ a ∈ L, v (σ a - a - (i • δ) • D a) ≤ ε * ‖δ‖ * (v (D s) * v a)) : ‖ξ * δ ^ 2 - 1‖ ≤ ε ∧ ‖η * δ ^ 3 - 1‖ ≤ ε := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
  obtain ⟨a, h⟩ := absoluteValue_bounds_le_derivation_sq p2 hv hc sw hf S on d ad
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := h _ rfl
  have l2 : ∀ r ≤ v (D s) ^ 2, r * ‖δ‖ ^ 2 ≤ ε := fun r k => (mul_le_mul_of_nonneg_right k (by positivity)).trans (by
    rw [← mul_pow, mul_comm]; exact (pow_le_of_le_one (by positivity) (l.trans ε1.le) two_ne_zero).trans l)
  obtain ⟨k1, k2⟩ := fs p F v D L p2 hv hc (spS f a) _ y _ η δ ε (by convert onCubic_shift_sub on (algebraMap _ F a) using 1; simp [spS, Cubic.map, map_ofNat]) (onCubic_shift_sub o a) h0 h1 ε1 δ0
    (by rw [h2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l (v.nonneg _)) (fun i => by
      obtain ⟨σ, σ1, σ2⟩ := H i
      rw [h2]
      convert σ2 _ (sub_mem (show x ∈ L from ad.le (subset_adjoin _ _ (by simp))) (L.algebraMap_mem a)) using 2
      simp only [map_sub, σ1, AlgHom.commutes, D.map_algebraMap, spX, spS, ph, sub_sub_sub_cancel_right, map_add, map_mul, map_ofNat, Units.smul_def, Algebra.smul_def, map_intCast, eq_intCast,
        show D x = 2 * y by rw [d]; ring]
      ring) (l2 _ h3)
  refine ⟨?_, k2⟩
  convert norm_sub_le_of_both_le k1 (y := -(a * δ ^ 2)) (by rw [norm_neg, norm_mul, norm_pow]; exact l2 _ h4) using 2
  ring
end
theorem abs_aut_sub_sub_smul_deriv_le (sz : SizesInStep) {ζ A : Qb p} {β τ : ℝ} (σ : F ≃ₐ[L] F) (e : σ y = ζ • y) (S : IsSmoothWithCoordinate v D L s) (z : IsPrimitiveRoot ζ p) (y0 : y ≠ 0) (m : y ^ p ∈ L) (eL : L' = L⟮y⟯.restrictScalars (Qb p))
    (A0 : A ≠ 0) (β1 : 1 ≤ β) (βτ : β < τ) (τp : τ ≤ p) (z1 : ‖ζ - 1‖ * τ = 1) (lA : v (D y / y - algebraMap _ F A) * τ ≤ ‖A‖) (lβ : (p * v (D s) / ‖A‖) ^ 2 ≤ β) : (∃ s', IsSmoothWithCoordinate v D L' s') ∧ ∀ s' ρ, IsSmoothWithCoordinate v D L' s' → ρ = v (D s') / ‖A‖ →
      ρ ^ p = p * v (D s) / ‖A‖ ∧ 1 ≤ ρ ∧ ρ ^ 2 ≤ β ∧ ∀ δ : Qb p, ‖ζ - 1 - δ‖ * τ ^ 2 ≤ 1 → ∀ a ∈ L', v (σ a - a - (δ / A) • D a) * τ ^ 2 ≤ β * v a := by
  have a0 := norm_pos_iff.2 A0
  have τ1 := β1.trans_lt βτ
  have p0 : (0 : ℝ) < p := by linarith
  have s0 := v.pos S.2.2.2.1
  have vl : v (D y / y) = ‖A‖ := by
    have l : v (D y / y - algebraMap _ F A) < v (algebraMap _ F A) := hc A ▸ not_le.1 fun o => by nlinarith
    rw [← hc, ← sub_add_cancel (D y / y) (algebraMap _ F A)]
    exact (CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt hv) l
  generalize hr : p * v (D s) / ‖A‖ = r at lβ
  have r0 : 0 < r := by rw [← hr]; positivity
  obtain ⟨t, T, -, h⟩ := sz p F v D L p2 hv hc s ζ y r⁻¹ L' σ e S z y0 m (by
    rw [mul_div_assoc, map_mul, vl, s0_nat hc, Padic.norm_p, ← hr]; field_simp) eL
  obtain ⟨h1, h2⟩ := h (by rw [inv_mul_eq_div, one_lt_div r0]; nlinarith)
  refine ⟨⟨t, T⟩, fun s' ρ S' eρ => ?_⟩
  have k1 : ρ ^ p = r := by rw [eρ, absoluteValue_derivation_eq_of_sm T S', div_pow, ← vl, h1]; have := v.pos T.2.2.2.1; field_simp
  have k2 : 1 ≤ ρ := by
    rw [eρ, one_le_div a0, ← vl]
    simpa using kummerBound_le S' (eL ▸ mem_adjoin_simple_self L y) y0 1
  have k3 : ρ ^ 2 ≤ β := (pow_le_pow_left₀ (by positivity) (k1 ▸ le_self_pow₀ k2 hp.out.ne_zero) 2).trans lβ
  refine ⟨k1, k2, k3, fun δ l a ma => ?_⟩
  have da : v (D a) / ‖A‖ ≤ β * v a := by
    refine (div_le_div_of_nonneg_right (S'.2.2.2.2 a ma).2 a0.le).trans ?_
    rw [mul_div_assoc, ← eρ, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (v.nonneg _)
  have h3 := h2 a ma
  have l0 : D y / y ≠ 0 := v.pos_iff.1 (vl ▸ a0)
  generalize D y / y = u at *
  have A1 : algebraMap _ F A ≠ 0 := (map_ne_zero _).2 A0
  rw [show σ a - a - (δ / A) • D a = σ a - a - (ζ - 1) • D a / u - (D a / algebraMap _ F A * (algebraMap _ F (ζ - 1) * ((u - algebraMap _ F A) / u)) - D a / algebraMap _ F A * algebraMap _ F (ζ - 1 - δ)) by
    simp only [Algebra.smul_def, map_sub, map_div₀]; field_simp; ring, ← le_div_iff₀ (by positivity)]
  refine (s0_sub hv _ _).trans (max_le ?_ ((s0_sub hv _ _).trans (max_le ?_ ?_))) <;> rw [le_div_iff₀ (by positivity)]
  · rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
    rw [show ‖ζ - 1‖ ^ 2 * v a * r ^ 2 * τ ^ 2 = (‖ζ - 1‖ * τ) ^ 2 * r ^ 2 * v a by ring, z1, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right lβ (v.nonneg _)
  · simp only [map_mul, map_div₀, hc, vl]
    rw [mul_assoc]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans da
    rw [show ‖ζ - 1‖ * (v (u - algebraMap _ F A) / ‖A‖) * τ ^ 2 = ‖ζ - 1‖ * τ * (v (u - algebraMap _ F A) * τ / ‖A‖) by ring, z1, one_mul]
    exact div_le_one_of_le₀ lA a0.le
  simp only [map_mul, map_div₀, hc]
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) l).trans da
end ProPGrothendieck.CurveTowers.U
