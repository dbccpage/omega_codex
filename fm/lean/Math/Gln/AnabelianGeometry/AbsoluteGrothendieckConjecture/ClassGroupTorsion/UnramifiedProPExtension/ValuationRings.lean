import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω]

theorem exists_valuationSubring_comap_eq₂ (V : ValuationSubring M) : ∃ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap M Ω).comp V.subtype)
  refine ⟨A, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩
  rcases V.mem_or_inv_mem x with h1 | h1
  · exact h1
  by_cases hx0 : x = 0
  · rw [hx0]; exact V.zero_mem
  have hu : IsUnit (⟨x⁻¹, h1⟩ : V) := hl.map_nonunit _ (IsUnit.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by
    show algebraMap M Ω x⁻¹ * algebraMap M Ω x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one])))
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h2 : x⁻¹ * (y : M) = 1 := congrArg Subtype.val hy
  have h3 : (y : M) = x := by
    have := congrArg (x * ·) h2
    simpa [hx0] using this
  rw [← h3]
  exact y.2

theorem valuation_algebraMap_eq_zpow_ord {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {t : M}
    (ht : ord V t = 1) {f : M} (hf : f ≠ 0) :
    O.valuation (algebraMap M Ω f) = O.valuation (algebraMap M Ω t) ^ ord V f := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ord_zero] at ht
    exact zero_ne_one ht
  have hw : f / t ^ ord V f ≠ 0 := div_ne_zero hf (zpow_ne_zero _ ht0)
  have h0 : ord V (f / t ^ ord V f) = 0 := by
    rw [ord_div V hf (zpow_ne_zero _ ht0), ord_zpow, ht, mul_one, sub_self]
  have hm : ∀ w : M, ord V w = 0 → O.valuation (algebraMap M Ω w) ≤ 1 := fun w h => by
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hO, mem_iff_ord, h]
  have h1 := hm _ h0
  have h2 := hm (f / t ^ ord V f)⁻¹ (by rw [ord_inv, h0, neg_zero])
  have h3 : O.valuation (algebraMap M Ω (f / t ^ ord V f)) ≠ 0 :=
    (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hw)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h3)] at h2
  have h4 := le_antisymm h1 h2
  have h5 : O.valuation (algebraMap M Ω t) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ht0)
  rw [map_div₀, map_div₀, map_zpow₀, map_zpow₀, div_eq_one_iff_eq (zpow_ne_zero _ h5)] at h4
  exact h4

theorem valuation_conj_eq_of_mem_adjoin {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1) {r : Ω}
    (hr0 : r ≠ 0) {F : M} (hF : algebraMap M Ω F = r ^ p)
    (hm : ¬ (p : ℤ) ∣ ord V F) (γ : Ω ≃ₐ[M] Ω) {ξ : Ω} (hξ : ξ ^ p = 1) (hγ : γ r = ξ * r)
    {x : Ω} (hx : x ∈ IntermediateField.adjoin M {r}) : O.valuation (γ x) = O.valuation x := by
  obtain ⟨t, ht0, ht1⟩ := exists_ord_eq V 1
  set v := O.valuation
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact hr0 (pow_eq_zero_iff hp0 |>.1 hF.symm)
  set m := ord V F
  set u := v (algebraMap M Ω t)
  have hvF := valuation_algebraMap_eq_zpow_ord hO ht1 hF0
  have hu0 : u ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ht0)
  have hu1 : u < 1 := by
    show O.valuation (algebraMap M Ω t) < 1
    rw [valuation_lt_one_iff_inv_not_mem₃ O ((_root_.map_ne_zero _).2 ht0), ← map_inv₀, ← ValuationSubring.mem_comap, hO,
      mem_iff_ord, ord_inv, ht1]
    norm_num
  have hupos : 0 < u := lt_of_le_of_ne zero_le (Ne.symm hu0)
  have hinj := zpow_right_injective₀ hupos (ne_of_lt hu1)
  have hvr : v r ^ p = u ^ m := by
    show O.valuation r ^ p = O.valuation (algebraMap M Ω t) ^ ord V F
    rw [← map_pow, ← hF, hvF]
  have hint : IsIntegral M r :=
    ⟨X ^ p - C F, monic_X_pow_sub_C F hp0, by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, hF, sub_self]⟩
  set L := IntermediateField.adjoin M {r}
  set pb := IntermediateField.adjoin.powerBasis hint
  have hdim : pb.dim ≤ p := by
    rw [IntermediateField.adjoin.powerBasis_dim]
    have := minpoly.min M r (monic_X_pow_sub_C F hp0) (by
      rw [map_sub, map_pow, aeval_X, aeval_C, hF, sub_self])
    have h2 := natDegree_le_natDegree this
    rwa [natDegree_X_pow_sub_C] at h2
  set y : L := ⟨x, hx⟩
  set c := pb.basis.repr y
  have hgen : (L.val pb.gen) = r := by
    rw [IntermediateField.adjoin.powerBasis_gen]; rfl
  have hxe : x = ∑ i : Fin pb.dim, algebraMap M Ω (c i) * r ^ (i : ℕ) := by
    have h : L.val y = L.val (∑ i, c i • pb.basis i) := by rw [pb.basis.sum_repr y]
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, pb.basis_eq_pow, map_pow, hgen]
  have hgx : γ x = ∑ i : Fin pb.dim, algebraMap M Ω (c i) * (ξ * r) ^ (i : ℕ) := by
    rw [hxe, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, AlgEquiv.commutes, hγ]
  rw [hgx, hxe]
  have hvξ : v ξ = 1 := valuation_eq_one_of_pow_eq_one₃ v hp0 hξ
  refine val_sum_eq v _ _ (fun i => by rw [map_mul, map_mul, map_pow, map_pow, map_mul, hvξ, one_mul]) ?_
  intro i j hij hTi hTj heq
  have hci : c i ≠ 0 := fun h => hTi (by rw [h, map_zero, zero_mul])
  have hcj : c j ≠ 0 := fun h => hTj (by rw [h, map_zero, zero_mul])
  rw [map_mul, map_mul, map_pow, map_pow, valuation_algebraMap_eq_zpow_ord hO ht1 hci, valuation_algebraMap_eq_zpow_ord hO ht1 hcj] at heq
  have h2 := congrArg (· ^ p) heq
  simp only [mul_pow] at h2
  rw [← pow_mul, ← pow_mul, mul_comm (i : ℕ) p, mul_comm (j : ℕ) p, pow_mul, pow_mul, hvr] at h2
  have key : ∀ (e : ℤ) (n : ℕ), (u ^ e) ^ p * (u ^ m) ^ n = u ^ (e * p + m * n) := by
    intro e n
    rw [zpow_add₀ hu0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  change (u ^ _) ^ p * _ = (u ^ _) ^ p * _ at h2
  rw [key, key] at h2
  have h3 := hinj h2
  have h4 : (p : ℤ) ∣ m * ((j : ℕ) - (i : ℕ) : ℤ) := ⟨ord V (c i) - ord V (c j), by
    linear_combination -h3⟩
  rcases hpp.dvd_or_dvd h4 with h5 | h5
  · exact hm h5
  · have hlt : |((j : ℕ) - (i : ℕ) : ℤ)| < p := by
      rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd h5 hlt
    exact hij (Fin.ext (by omega))

end
end AbsoluteGrothendieck.ClassGroupPTorsion
