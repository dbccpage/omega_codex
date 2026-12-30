import Gln.ForMathlib.Compatibility02.Lemmas

namespace Polynomial

variable {R S F L : Type*} [CommRing R] [CommRing S] [Field F] [Field L] {P Q : R[X]} {n : ℕ}

theorem map_resultant_ne_zero_iff_isCoprime {φ : R →+* F} (leading : φ P.leadingCoeff ≠ 0)
    (le : Q.natDegree ≤ n) :
    φ (P.resultant Q P.natDegree n) ≠ 0 ↔ IsCoprime (P.map φ) (Q.map φ) := by
  have ne_zero : P.map φ ≠ 0 := fun zero =>
    leading (by simpa using congr(($zero).coeff P.natDegree))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((Q.natDegree_map_le (f := φ)).trans le)
  have value : φ (P.resultant Q P.natDegree ((Q.map φ).natDegree + k)) =
      φ P.leadingCoeff ^ k * (P.map φ).resultant (Q.map φ) := by
    rw [← resultant_map_map, resultant_add_right_deg _ _ _ _ _ le_rfl,
      natDegree_map_of_leadingCoeff_ne_zero _ leading, coeff_map, coeff_natDegree]
  rw [value, mul_ne_zero_iff_left (pow_ne_zero k leading), Ne, resultant_eq_zero_iff]
  simp [ne_zero]

theorem map_resultant_derivative_ne_zero_iff (pos : 0 < P.natDegree) {φ : R →+* F} :
    φ (P.resultant P.derivative P.natDegree (P.natDegree - 1)) ≠ 0 ↔
      φ P.leadingCoeff ≠ 0 ∧ (P.map φ).Separable := by
  by_cases leading : φ P.leadingCoeff = 0
  · simp [resultant_deriv (natDegree_pos_iff_degree_pos.1 pos), leading]
  · simp [map_resultant_ne_zero_iff_isCoprime leading P.natDegree_derivative_le, leading,
      separable_def]

theorem exists_mul_add_mul_eq_C_of_isCoprime_map (φ : R →+* F) (leading : φ P.leadingCoeff ≠ 0)
    (coprime : IsCoprime (P.map φ) (Q.map φ)) : ∃ δ ≠ 0, ∃ u v : R[X], u * P + v * Q = C δ := by
  obtain ⟨u, v, -, -, bezout⟩ :=
    P.exists_mul_add_mul_eq_C_resultant Q le_rfl Q.natDegree.le_succ (by simp)
  have ne := (map_resultant_ne_zero_iff_isCoprime leading Q.natDegree.le_succ).2 coprime
  exact ⟨_, ne_zero_of_map ne, u, v, by linear_combination bezout⟩

section Factorial

variable [IsDomain R] [UniqueFactorizationMonoid R]

variable (R) in
theorem exists_isPrimitive_map_eq_C_mul [Algebra R F] [IsFractionRing R F] {d : F[X]} (hd : d ≠ 0) :
    ∃ (e : R[X]) (c : F), e.IsPrimitive ∧ c ≠ 0 ∧ e.map (algebraMap R F) = C c * d := by
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let φ := algebraMap R F
  let g := IsLocalization.integerNormalization (nonZeroDivisors R) d
  obtain ⟨m, hm, multiple⟩ : ∃ m ∈ nonZeroDivisors R, g.map φ = m • d :=
    IsLocalization.integerNormalization_spec _ d
  have content_ne : φ g.content ≠ 0 := by
    simpa [φ, content_eq_zero_iff] using IsFractionRing.integerNormalization_eq_zero_iff.not.2 hd
  refine ⟨g.primPart, (φ g.content)⁻¹ * φ m, g.isPrimitive_primPart,
    mul_ne_zero (inv_ne_zero content_ne) (by simpa [φ] using hm),
    mul_left_cancel₀ (C_ne_zero.2 content_ne) ?_⟩
  calc C (φ g.content) * g.primPart.map φ = g.map φ := by
        rw [← map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart]
    _ = C (φ m) * d := by rw [multiple, C_mul', algebraMap_smul]
    _ = _ := by rw [← mul_assoc, ← C_mul, mul_inv_cancel_left₀ content_ne]

theorem _root_.Irreducible.resultant_ne_zero {a b : R[X]} (ha : Irreducible a) (not_dvd : ¬a ∣ b)
    (le : b.natDegree ≤ n) : a.resultant b a.natDegree n ≠ 0 := by
  by_cases constant : a.natDegree = 0
  · obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 constant
    simp [C_ne_zero.1 ha.ne_zero]
  let φ := algebraMap R (FractionRing R)
  have primitive := ha.isPrimitive constant
  have irreducible : Irreducible (a.map φ) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 ha
  have coprime : IsCoprime (a.map φ) (b.map φ) :=
    irreducible.coprime_iff_not_dvd.2 (mt primitive.dvd_of_fraction_map_dvd_fraction_map not_dvd)
  exact ne_zero_of_map
    ((map_resultant_ne_zero_iff_isCoprime (by simpa [φ] using ha.ne_zero) le).2 coprime)

theorem _root_.Irreducible.exists_mul_add_mul_eq_C {a b : R[X]} (ha : Irreducible a)
    (not_dvd : ¬a ∣ b) :
    ∃ r ≠ 0, ∃ u v : R[X], u * a + v * b = C r := by
  obtain ⟨u, v, -, -, bezout⟩ :=
    a.exists_mul_add_mul_eq_C_resultant b le_rfl b.natDegree.le_succ (by simp)
  exact ⟨_, ha.resultant_ne_zero not_dvd b.natDegree.le_succ, u, v, by linear_combination bezout⟩

theorem _root_.Irreducible.eval₂_eq_zero_iff_dvd {φ : R →+* S} {p : R[X]} {y : S}
    (hp : Irreducible p) (injective : Function.Injective φ) (root : p.eval₂ φ y = 0) (q : R[X]) :
    q.eval₂ φ y = 0 ↔ p ∣ q := by
  refine ⟨fun hq ↦ by_contra fun not_dvd ↦ ?_,
    fun dvd ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ y dvd root⟩
  obtain ⟨r, ne, u, v, bezout⟩ := hp.exists_mul_add_mul_eq_C not_dvd
  exact ne (injective (by simpa [root, hq] using congr(eval₂ φ y $bezout).symm))

end Factorial

end Polynomial
