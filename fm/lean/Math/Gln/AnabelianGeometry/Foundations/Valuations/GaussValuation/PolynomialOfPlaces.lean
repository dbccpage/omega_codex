import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PolynomialOfPlaces

theorem poly_of_places {k E : Type} [Field k] [Field E] [Algebra k E] [IsAlgClosed k] (x : E)
    (hx : Transcendental k x) (a : E) (ha : a ∈ IntermediateField.adjoin k ({x} : Set E))
    (hW : ∀ W : ValuationSubring E, (∀ c, algebraMap k E c ∈ W) → x ∈ W → a ∈ W) :
    ∃ f : k[X], a = aeval x f := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) a).mp ha
  by_cases hs0 : s = 0
  · exact ⟨0, by rw [hrs, hs0]; simp⟩
  have hev0 : ∀ q : k[X], q ≠ 0 → aeval x q ≠ 0 := fun q hq h => hx ⟨q, hq, h⟩
  set g := gcd r s with hgdef
  have hg0 : g ≠ 0 := fun h => hs0 ((gcd_eq_zero_iff r s).mp h).2
  have hr : r = g * (r / g) := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)).symm
  have hs : s = g * (s / g) := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)).symm
  set r' := r / g with hr'
  set s' := s / g with hs'
  have hcop : IsCoprime r' s' := isCoprime_div_gcd_div_gcd hs0
  have hs'0 : s' ≠ 0 := by intro h; apply hs0; rw [hs, h, mul_zero]
  have ha' : a = aeval x r' / aeval x s' := by
    rw [hrs, hr, hs, map_mul, map_mul, mul_div_mul_left _ _ (hev0 g hg0)]
  by_cases hd : s'.natDegree = 0
  · refine ⟨C (s'.coeff 0)⁻¹ * r', ?_⟩
    rw [ha', Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp [div_eq_mul_inv, mul_comm]
  exfalso
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root s' (by rw [Polynomial.degree_eq_natDegree hs'0]; exact_mod_cast hd)
  let A0 : Subring E := (aeval x : k[X] →ₐ[k] E).range.toSubring
  have memA0 : ∀ q : k[X], aeval x q ∈ A0 := fun q => ⟨q, rfl⟩
  let t : A0 := ⟨aeval x (X - C c), memA0 _⟩
  have hI : Ideal.span {t} ≠ ⊤ := by
    intro h
    have h1 : (1 : A0) ∈ Ideal.span {t} := h ▸ Submodule.mem_top
    obtain ⟨q0, hq0⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨q, hq⟩ := q0.2
    have h2 : aeval x (q * (X - C c) - 1) = 0 := by
      have h3 := congrArg Subtype.val hq0
      simp only [Subring.coe_mul, Subring.coe_one, t] at h3
      rw [map_sub, map_mul, map_one]
      have : (aeval x) q = (q0 : E) := hq
      rw [this, h3, sub_self]
    have h4 : q * (X - C c) - 1 = 0 := by
      by_contra h5; exact hev0 _ h5 h2
    have h5 : q * (X - C c) = 1 := sub_eq_zero.mp h4
    have hq0' : q ≠ 0 := by rintro rfl; simp at h5
    have h6 := congrArg Polynomial.natDegree h5
    rw [Polynomial.natDegree_mul hq0' (X_sub_C_ne_zero c), natDegree_X_sub_C, natDegree_one] at h6
    omega
  obtain ⟨W, hAW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {t}) hI
  have hWq : ∀ q : k[X], aeval x q ∈ W := fun q => hAW (memA0 q)
  have haW : a ∈ W := hW W (fun c' => by simpa using hWq (C c')) (by simpa using hWq X)
  have hmemI : ∀ q : k[X], W.valuation (aeval x ((X - C c) * q)) < 1 := by
    intro q
    have : aeval x ((X - C c) * q) ∈ W.nonunits := by
      apply hIW
      refine ⟨t * ⟨aeval x q, memA0 q⟩, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), ?_⟩
      simp [t, map_mul]
    exact (ValuationSubring.mem_nonunits_iff W).mp this
  have hsv : W.valuation (aeval x s') < 1 := by
    have := (mul_divByMonic_eq_iff_isRoot.mpr hc)
    rw [← this]; exact hmemI _
  obtain ⟨α, β, hαβ⟩ := hcop
  have hrc : r'.eval c ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval c) hαβ
    rw [eval_add, eval_mul, eval_mul, h0, hc.eq_zero, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have hroot : IsRoot (r' - C (r'.eval c)) c := by simp [IsRoot]
  have hrv : W.valuation (aeval x r') = 1 := by
    have hsplit : aeval x r' = algebraMap k E (r'.eval c) + aeval x ((X - C c) * ((r' - C (r'.eval c)) /ₘ (X - C c))) := by
      rw [mul_divByMonic_eq_iff_isRoot.mpr hroot]; simp
    rw [hsplit]
    have hcv : W.valuation (algebraMap k E (r'.eval c)) = 1 := by
      have h1 : algebraMap k E (r'.eval c) ∈ W := by simpa using hWq (C (r'.eval c))
      have h2 : algebraMap k E (r'.eval c)⁻¹ ∈ W := by simpa using hWq (C (r'.eval c)⁻¹)
      rw [map_inv₀] at h2
      have hne : algebraMap k E (r'.eval c) ≠ 0 := by simpa using hrc
      have hU : IsUnit (⟨_, h1⟩ : W) := ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
      exact (W.valuation_eq_one_iff _).mp hU
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hcv]; exact hmemI _), hcv]
  have hs'x : aeval x s' ≠ 0 := hev0 _ hs'0
  have key : a * aeval x s' = aeval x r' := by rw [ha', div_mul_cancel₀ _ hs'x]
  have h1 : W.valuation a * W.valuation (aeval x s') < 1 :=
    (mul_le_of_le_one_left' ((W.valuation_le_one_iff a).mpr haW)).trans_lt hsv
  rw [← map_mul, key, hrv] at h1
  exact lt_irrefl _ h1

end PadicSections.G.PolynomialOfPlaces
