import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AdditionLaw.Basic

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

open Filter Topology

namespace AddLaw
variable {ι : Type} [Fintype ι] (Θ : AddLaw g ι)

theorem exists_neighbourhood_sub_of_inertia : ∀ᶠ π in PlaceFilter, ∀ σ, Inert π.ι σ → ∀ (u w : Fin g → ℂ) (s s' : ℂ),
    (∀ i, s * Θ.θ i u ∈ Qb) → (∀ i, σ (s * Θ.θ i u) = s' * Θ.θ i w) → (∃ i, s * Θ.θ i u ≠ 0) →
    ∃ r, 0 ≤ r ∧ r < 1 ∧ Θ.IsNearOrigin π r (w - u) := by
  filter_upwards [eventually_all.2 fun x : ι × ι × ι × ι × ι × ι =>
    le_one_of_mem (Θ.B_alg x.1 x.2.1 x.2.2), eventually_all.2 fun x : ι × ι =>
    le_one_of_mem (Θ.Nu_alg x.1 x.2), eventually_all.2 fun i => le_one_of_mem (Θ.alg i)]
    with π hB hN h0 σ hσ u w s s' h1 h2 h3
  have : Nonempty ι := ⟨Θ.o⟩
  let v : ι → Qb := fun i => ⟨_, h1 i⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun i => ‖π.ι (v i)‖
  have va : v a ≠ 0 := fun z => by
    obtain ⟨i, hi⟩ := h3
    have := ha i
    rw [z, map_zero, norm_zero, norm_le_zero_iff, map_eq_zero] at this
    exact hi (congrArg Subtype.val this)
  have va' : s * Θ.θ a u ≠ 0 := fun z => va (Subtype.ext z)
  have n1 : ∀ i, ‖π.ι (v i / v a)‖ ≤ 1 := fun i => by
    rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (ha i) (norm_nonneg _)
  let x' : ι → Qb := fun i => ⟨σ (v i / v a : Qb), mem_algebraicClosure_iff.2
    ((mem_algebraicClosure_iff.1 (v i / v a).2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun i => ‖π.ι (x' i) - π.ι (v i / v a)‖
  have r1 := hσ (v b / v a) (x' b) rfl (n1 b)
  generalize ‖π.ι (x' b) - π.ι (v b / v a)‖ = r at hb r1
  have r0 : 0 ≤ r := (norm_nonneg _).trans (hb a)
  obtain ⟨l, hl⟩ : ∃ l, l = s / (s * Θ.θ a u) := ⟨_, rfl⟩
  obtain ⟨l', hl'⟩ : ∃ l', l' = s' / σ (s * Θ.θ a u) := ⟨_, rfl⟩
  have e1 : ∀ i, ((v i / v a : Qb) : ℂ) = l * Θ.θ i u := fun i => by
    show s * Θ.θ i u / (s * Θ.θ a u) = _
    rw [hl]; ring
  have e2 : ∀ i, (x' i : ℂ) = l' * Θ.θ i w := fun i => by
    show σ (s * Θ.θ i u / (s * Θ.θ a u)) = _
    rw [hl', map_div₀, h2 i]; ring
  have k1 : ∀ i, AbsAtPlaceLe π 1 (l * Θ.θ i u) := fun i => ⟨_, e1 i, n1 i⟩
  have k2 : ∀ i, AbsAtPlaceLe π r (l' * Θ.θ i w - l * Θ.θ i u) := fun i =>
    ⟨x' i - v i / v a, by rw [← e1, ← e2]; rfl, by rw [map_sub]; exact hb i⟩
  have k3 : ∀ i, AbsAtPlaceLe π 1 (l' * Θ.θ i w) := fun i => (((k2 i).mono r1.le).add (k1 i)).congr (by ring)
  have k4 : ∀ i j, AbsAtPlaceLe π r (l' ^ 2 * l ^ 2 * (Θ.θ i (w + u) * Θ.θ j (w - u))
      - l ^ 4 * (Θ.θ i (u + u) * Θ.θ j (u - u))) := fun i j => by
    rw [Θ.fe, Θ.fe, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact AbsAtPlaceLe.sum _ r0 fun x _ => ((hB (i, j, x)).mul1 ((((k3 x.1).mul1 (k2 x.2.1)).add
      ((k2 x.1).mul2 (k1 x.2.1))).mul2 ((k1 x.2.2.1).mul1 (k1 x.2.2.2)))).congr (by ring)
  have e3 : l ^ 4 * ∑ i, Θ.Nu a i * Θ.θ i (u + u) = 1 := by
    rw [← Θ.null, ← mul_pow, hl, div_mul_eq_mul_div, div_self va', one_pow]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = l' ^ 2 * l ^ 2 * ∑ i, Θ.Nu a i * Θ.θ i (w + u) := ⟨_, rfl⟩
  have k5 : ∀ j, AbsAtPlaceLe π r (κ * Θ.θ j (w - u) - Θ.θ j 0) := fun j => by
    refine (AbsAtPlaceLe.sum Finset.univ r0 fun i _ => (hN (a, i)).mul1 (k4 i j)).congr ?_
    rw [← one_mul (Θ.θ j 0), ← e3, hκ, sub_self]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have k6 := k5 Θ.o
  rw [Θ.one] at k6
  obtain ⟨q1, q2⟩ := AbsAtPlaceLe.inv one_ne_zero (by simpa using AbsAtPlaceLe.one) k6 r1
  obtain ⟨q3, q4⟩ := mul_ne_zero_iff.1 q1
  refine ⟨r, r0, r1, q4, fun j => (((k5 j).sub ((h0 j).mul1 k6)).mul2 q2).congr ?_⟩
  simp only [y, Θ.one]
  field_simp
  ring

open MvPolynomial in
theorem theta_eq_mul_origin_of_isNearOrigin (a : Matrix (Fin g) (Fin g) ℂ) (χ : Polynomial ℂ) (hχ : ∀ k, χ.coeff k ∈ Qb)
    (h0 : Polynomial.aeval a χ = 0) {S : Set (Fin g → ℂ)} (hS : Dense S)
    (ha : ∀ z ∈ S, ∀ i (k : ℕ), Θ.y i (a ^ k *ᵥ z) ∈ Qb)
    (dep : ∀ (k : ℕ) i (t : Fin g → ι), ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧
      ∀ z, Θ.θ Θ.o z * Θ.θ Θ.o (a ^ k *ᵥ z) ≠ 0 →
        eval (fun s => s.elim (Θ.y i (a ^ k *ᵥ z)) fun j => Θ.y (t j) z) Q = 0) :
    ∀ᶠ π in PlaceFilter, ∀ Q r (m : ℕ), r < 1 → Θ.IsNearOrigin π r Q →
      (∀ k : ℕ, ∃ c ≠ 0, ∀ i, Θ.θ i (a ^ k *ᵥ Q) = c * Θ.θ i (m ^ k • Q)) →
      χ.eval (m : ℂ) ≠ 0 → AbsAtPlaceLe π 1 (χ.eval (m : ℂ))⁻¹ → ∀ i, Θ.θ i Q = Θ.θ Θ.o Q * Θ.θ i 0 := by
  have lin := Θ.neighbourhood_linear_relation (κ := Fin (χ.natDegree + 1))
    (fun k => LinearMap.toContinuousLinearMap (a ^ (k : ℕ)).mulVecLin) (fun k => χ.coeff k)
    (fun k => hχ k) (by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at h0
      refine ContinuousLinearMap.ext fun z => ?_
      have := congrArg (· *ᵥ z) h0
      simpa [Matrix.sum_mulVec, Matrix.smul_mulVec] using this) hS
    (fun z hz i => ⟨by simpa using ha z hz i 0, fun k => ha z hz i k⟩) fun k => dep k
  filter_upwards [lin, Θ.neighbourhood_nsmul, (eventually_all (ι := Fin (χ.natDegree + 1))).2
    fun k => le_one_of_mem (hχ k)] with π h1 h2 h3 Q r m r1 q hc c0 c1
  have : Nonempty ι := ⟨Θ.o⟩
  choose u hu hu' using q.2
  obtain ⟨b, hb⟩ := Finite.exists_max fun i => ‖π.ι (u i)‖
  have s1 := (hu' b).trans_lt r1
  have s0 := norm_nonneg (π.ι (u b))
  have q' : Θ.IsNearOrigin π ‖π.ι (u b)‖ Q := ⟨q.1, fun i => ⟨_, hu i, hb i⟩⟩
  have e : ∀ (k : ℕ) i, Θ.y i (a ^ k *ᵥ Q) = Θ.y i (m ^ k • Q) := fun k i => by
    obtain ⟨c, d, e⟩ := hc k
    simp only [y, e, mul_div_mul_left _ _ d]
  have k1 := h1 Q _ s0 s1 ⟨q', fun k => ⟨by
    obtain ⟨c, d, e⟩ := hc k
    exact (e _).symm ▸ mul_ne_zero d (h2 _ s0 s1 Q q' _).1.1,
    fun i => (e k i).symm ▸ (h2 _ s0 s1 Q q' _).1.2 i⟩⟩ b
  have k2 := c1.mul1 (k1.sub (AbsAtPlaceLe.sum Finset.univ (mul_nonneg s0 s0) fun k _ =>
    (h3 k).mul1 ((h2 _ s0 s1 Q q' (m ^ (k : ℕ))).2 b)))
  obtain ⟨u', e1, e2⟩ := k2.congr (y := u b) (by
    rw [inv_mul_eq_iff_eq_mul₀ c0, Polynomial.eval_eq_sum_range, Finset.sum_range, Finset.sum_mul,
      ← Finset.sum_sub_distrib, hu]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e]
    push_cast
    show _ * (Θ.y b (a ^ (k : ℕ) *ᵥ Q) - _) - _ = _
    ring)
  rw [Subtype.ext e1] at e2
  intro i
  have z : u i = 0 := by
    have : ‖π.ι (u i)‖ ≤ 0 := (hb i).trans (by nlinarith)
    rwa [norm_le_zero_iff, map_eq_zero] at this
  have := hu i
  rw [z, eq_comm] at this
  have e4 : Θ.θ i Q / Θ.θ Θ.o Q = Θ.θ i 0 / Θ.θ Θ.o 0 := sub_eq_zero.1 this
  rw [Θ.one, div_one, div_eq_iff q.1] at e4
  rw [e4, mul_comm]

end AddLaw

theorem charpoly_coeff_mem {a : Matrix (Fin g) (Fin g) ℂ} {P : Polynomial ℤ} (hP : P.Monic)
    (h : Polynomial.aeval a P = 0) (k) : a.charpoly.coeff k ∈ Qb := by
  obtain ⟨q, hq⟩ := (IsAlgClosed.splits a.charpoly).mem_lift_of_roots_mem_range a.charpoly_monic
    (algebraMap Qb ℂ) fun x hx => by
      have h1 : x ∈ spectrum ℂ a :=
        Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx)
      have h2 := spectrum.subset_polynomial_aeval a (P.map (algebraMap ℤ ℂ)) ⟨x, h1, rfl⟩
      rw [Polynomial.aeval_map_algebraMap, h] at h2
      have h3 : (P.map (algebraMap ℤ ℂ)).eval x = 0 := by
        by_contra k
        exact spectrum.mem_iff.1 h2 (by
          rw [sub_zero]; exact (IsUnit.mk0 _ k).map _)
      have : IsIntegral ℤ x := ⟨P, hP, by rwa [Polynomial.eval_map] at h3⟩
      exact ⟨⟨x, mem_algebraicClosure_iff'.2 this.tower_top⟩, rfl⟩
  rw [← hq, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (q.coeff k).2

end MumfordTateTateForms
