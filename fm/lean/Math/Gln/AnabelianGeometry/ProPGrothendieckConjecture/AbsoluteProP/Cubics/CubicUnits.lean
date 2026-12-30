import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.CountableUnits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.ConjugateRepresentatives

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial
variable {K : Type} [Field K]

theorem natDegree_monicCubic (c : K × K × K) : (cb c).natDegree = 3 := by unfold cb; compute_degree!
theorem monic_monicCubic (c : K × K × K) : (cb c).Monic := by unfold cb; monicity!

theorem cubic_ne_zero_of_irreducible {c : K × K × K} (h : Irreducible (cb c)) (x : K) : x ^ 3 + c.1 * x ^ 2 + c.2.1 * x + c.2.2 ≠ 0 := fun e => by
  have := degree_eq_one_of_irreducible_of_root h (x := x) (by simpa [cb] using e)
  have := natDegree_eq_of_degree_eq_some (n := 1) this
  rw [natDegree_monicCubic] at this
  omega

theorem cubicForm_ne_const_of_nonconstant {a b c : K} (n : ∀ x, x ^ 3 + a * x ^ 2 + b * x + c ≠ 0) {h q : K[X]} (hq : 0 < q.natDegree) :
    ¬ IsUnit (h * h * h + C a * (h * h * q) + C b * (h * q * q) + C c * (q * q * q)) := fun u => by
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u
  set d := max h.natDegree q.natDegree with hd
  have h1 : h.natDegree ≤ d := le_max_left _ _
  have h2 : q.natDegree ≤ d := le_max_right _ _
  have k : ∀ x y z : K[X], x.natDegree ≤ d → y.natDegree ≤ d → z.natDegree ≤ d → (x * y * z).coeff (d + d + d) = x.coeff d * y.coeff d * z.coeff d := fun x y z hx hy hz => by
    rw [coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (add_le_add hx hy)) hz, coeff_mul_add_eq_of_natDegree_le hx hy]
  have e := congrArg (coeff · (d + d + d)) hr
  simp only [coeff_add, coeff_C_mul, k _ _ _ h1 h1 h1, k _ _ _ h1 h1 h2, k _ _ _ h1 h2 h2, k _ _ _ h2 h2 h2] at e
  rw [coeff_C, if_neg (by omega)] at e
  by_cases z : q.coeff d = 0
  · have z' : h.coeff d = 0 := by
      rw [z] at e
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination -e)
    rcases max_choice h.natDegree q.natDegree with m | m
    · rw [hd, m, coeff_natDegree, leadingCoeff_eq_zero] at z'
      rw [hd, m, z', natDegree_zero] at h2
      omega
    · rw [hd, m, coeff_natDegree, leadingCoeff_eq_zero] at z
      rw [z, natDegree_zero] at hq
      omega
  · apply n (h.coeff d / q.coeff d)
    field_simp
    linear_combination -e

theorem exists_polynomial_eq_of_isUnit_cubic {a b c : K} (n : ∀ x, x ^ 3 + a * x ^ 2 + b * x + c ≠ 0) {g : K[X]} (hg : Irreducible g) {T : Localization.Away g}
    (u : IsUnit (T ^ 3 + algebraMap K[X] _ (C a) * T ^ 2 + algebraMap K[X] _ (C b) * T + algebraMap K[X] _ (C c))) : ∃ h, algebraMap K[X] _ h = T := by
  obtain ⟨m, h, e⟩ := IsLocalization.Away.surj g T
  have gu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
  induction m generalizing h with
  | zero => exact ⟨h, by simpa using e.symm⟩
  | succ m ih =>
    set q := g ^ (m + 1) with hq
    have v : IsUnit (algebraMap K[X] (Localization.Away g) (h * h * h + C a * (h * h * q) + C b * (h * q * q) + C c * (q * q * q))) := by
      convert u.mul ((gu.pow (m + 1)).pow 3) using 1
      simp only [hq, map_add, map_mul, map_pow, ← e]
      ring
    obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff g).1 v
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow hg.prime k).1 hk
    have i0 : i ≠ 0 := by
      rintro rfl
      refine cubicForm_ne_const_of_nonconstant n ?_ (associated_one_iff_isUnit.1 (by simpa using hi))
      rw [hq, natDegree_pow]
      exact Nat.mul_pos m.succ_pos hg.natDegree_pos
    have d := (dvd_pow_self g i0).trans hi.symm.dvd
    have dq : g ∣ q := dvd_pow_self g m.succ_ne_zero
    have d3 : g ∣ h ^ 3 := by
      have := dvd_sub d (dq.mul_left (C a * h * h + C b * h * q + C c * q * q))
      convert this using 1
      ring
    obtain ⟨h', rfl⟩ := hg.prime.dvd_of_dvd_pow d3
    refine ih h' (gu.mul_right_cancel ?_)
    rw [mul_assoc, ← pow_succ, e, map_mul, mul_comm]

theorem exists_algHom_map_comp_eq_away {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (hRK : RingHomPreservesConstants) {g : K[X]} (hg : Irreducible g) {c : K × K × K} (hc : Irreducible (cb c))
    (ψ : Localization.Away (cb c) →+* Localization.Away g) : ∃ (η : K →ₐ[ℚ_[p]] K) (h : K[X]), ∀ q, ψ (algebraMap K[X] _ q) = algebraMap K[X] _ ((q.map (η : K →+* K)).comp h) := by
  have : Uncountable K := ⟨fun _ => not_countable_padicInt p (((algebraMap ℚ_[p] K).injective.comp Subtype.val_injective).countable)⟩
  have hx := unitsCountableModConstants_away hg.ne_zero
  have := (injective_algebraMap_polynomial_away hg.ne_zero).nontrivial
  let φ := ψ.comp (algebraMap K[X] _)
  choose θ hθ using ringHom_apply_mem_range_algebraMap hx (φ.comp C)
  have ai := (algebraMap K (Localization.Away g)).injective
  let θ' : K →+* K :=
    { toFun := θ
      map_one' := ai (by rw [hθ, map_one, map_one])
      map_zero' := ai (by rw [hθ, map_zero, map_zero])
      map_mul' := fun a b => ai (by rw [hθ, map_mul, map_mul, hθ, hθ])
      map_add' := fun a b => ai (by rw [hθ, map_add, map_add, hθ, hθ]) }
  let η : K →ₐ[ℚ_[p]] K := { θ' with commutes' := (hRK p K).2 K θ' }
  have hη : ∀ c, φ (C c) = algebraMap K[X] _ (C (η c)) := fun c => (hθ c).symm.trans (IsScalarTower.algebraMap_apply K K[X] _ _)
  have hu : IsUnit (φ (cb c)) := (IsLocalization.Away.algebraMap_isUnit (cb c)).map ψ
  simp only [cb, map_add, map_mul, map_pow, hη] at hu
  obtain ⟨h, e⟩ := exists_polynomial_eq_of_isUnit_cubic (fun x z => by
    obtain ⟨x, rfl⟩ := (Algebra.IsAlgebraic.algHom_bijective η).2 x
    exact cubic_ne_zero_of_irreducible hc x (η.injective (by simpa using z))) hg hu
  refine ⟨η, h, fun q => ?_⟩
  show φ q = _
  induction q using Polynomial.induction_on' with
  | add a b i j => simp only [map_add, Polynomial.map_add, add_comp, i, j]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial, hη, e]

theorem exists_algHom_cubic_invariant_eq {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (hRK : RingHomPreservesConstants) {a b c d : K} (hd : Irreducible (cb (a, b, d))) (hc : Irreducible (cb (a, b, c)))
    (ψ : Localization.Away (cb (a, b, c)) ≃+* Localization.Away (cb (a, b, d))) :
    ∃ η : K →ₐ[ℚ_[p]] K, η (2 * a ^ 3 - 9 * a * b + 27 * c) ^ 2 * (a ^ 2 - 3 * b) ^ 3 = η (a ^ 2 - 3 * b) ^ 3 * (2 * a ^ 3 - 9 * a * b + 27 * d) ^ 2 := by
  obtain ⟨η, h, e⟩ := exists_algHom_map_comp_eq_away (p := p) hRK hd hc ψ.toRingHom
  obtain ⟨η', h', e'⟩ := exists_algHom_map_comp_eq_away (p := p) hRK hc hd ψ.symm.toRingHom
  have x := e' X
  have y := e h'
  simp only [map_X, X_comp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at x y
  rw [← x, RingEquiv.apply_symm_apply] at y
  have z := congrArg natDegree (injective_algebraMap_polynomial_away hd.ne_zero y)
  rw [natDegree_X, natDegree_comp] at z
  have h1 : h.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left z.symm
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (cb (a, b, c))) (cb (a, b, c))).map ψ.toRingHom
  rw [e] at hu
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (cb (a, b, d))).1 hu
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow hd.prime k).1 hk
  have i1 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hi)
  rw [natDegree_comp, natDegree_map, natDegree_pow, natDegree_monicCubic, natDegree_monicCubic, h1] at i1
  obtain rfl : i = 1 := by omega
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hr, pow_one, eq_X_add_C_of_natDegree_le_one h1.le] at hu
  set α := h.coeff 1
  set β := h.coeff 0
  have w : C r * X ^ 3 + C (r * a) * X ^ 2 + C (r * b) * X + C (r * d) =
      C (α ^ 3) * X ^ 3 + C (3 * α ^ 2 * β + η a * α ^ 2) * X ^ 2 + C (3 * α * β ^ 2 + 2 * η a * α * β + η b * α) * X + C (β ^ 3 + η a * β ^ 2 + η b * β + η c) := by
    simp only [cb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, add_comp, mul_comp, pow_comp, X_comp, C_comp, RingHom.coe_coe] at hu
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination hu
  have w' := (Cubic.toPoly_injective ⟨_, _, _, _⟩ ⟨_, _, _, _⟩).1 w
  simp only [Cubic.mk.injEq] at w'
  obtain ⟨rfl, w1, w2, w3⟩ := w'
  have α0 : α ≠ 0 := by
    have := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (h1 ▸ one_pos : 0 < h.natDegree))
    rwa [leadingCoeff, h1] at this
  have v1 : η a = α * a - 3 * β := mul_left_cancel₀ (pow_ne_zero 2 α0) (by linear_combination -w1)
  have v2 : η b = α ^ 2 * b - 3 * β ^ 2 - 2 * η a * β := mul_left_cancel₀ α0 (by linear_combination -w2)
  have v3 : η c = α ^ 3 * d - (β ^ 3 + η a * β ^ 2 + η b * β) := by linear_combination -w3
  refine ⟨η, ?_⟩
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  rw [v3, v2, v1]
  ring

theorem isomorphicCubicComplements_of (hRK : RingHomPreservesConstants) : IsomorphicCubicComplements := by
  intro p _ K _ _ _ _ f a b hab
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  by_contra inf
  obtain ⟨d, hd, ⟨ψ⟩⟩ := Set.Infinite.nonempty inf
  apply inf
  have P0 : (a ^ 2 - 3 * b) ^ 3 ≠ 0 := pow_ne_zero 3 (sub_ne_zero.2 hab)
  have fin : ∀ r : K, {y : K | y ^ 2 = r}.Finite := fun r => by
    classical
    refine (nthRoots 2 r).toFinset.finite_toSet.subset fun y hy => ?_
    simpa [mem_nthRoots two_pos] using hy
  refine (Set.finite_iUnion fun η : K →ₐ[ℚ_[p]] K => (fin (η (a ^ 2 - 3 * b) ^ 3 * (2 * a ^ 3 - 9 * a * b + 27 * d) ^ 2 / (a ^ 2 - 3 * b) ^ 3)).preimage
    (f := fun c => η (2 * a ^ 3 - 9 * a * b + 27 * c)) fun x _ y _ e => ?_).subset ?_
  · have := η.injective e
    exact mul_left_cancel₀ (show (27 : K) ≠ 0 by norm_num) (add_left_cancel this)
  · rintro c ⟨hc, ⟨χ⟩⟩
    obtain ⟨η, e⟩ := exists_algHom_cubic_invariant_eq (p := p) hRK hd hc (χ.symm.trans ψ)
    exact Set.mem_iUnion.2 ⟨η, eq_div_of_mul_eq P0 e⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
