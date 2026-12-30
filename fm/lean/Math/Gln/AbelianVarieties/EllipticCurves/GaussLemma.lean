import Gln.AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

lemma aeval_map_toMvPolynomial {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra S T]
    (f : R →+* S) (x y : T) (q : R[X]) :
    MvPolynomial.aeval ![x, y] ((q.toMvPolynomial 0).map f) = aeval x (q.map f) := by
  induction q using Polynomial.induction_on' <;> simp_all [← C_mul_X_pow_eq_monomial]

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (W : WeierstrassCurve K)

lemma exists_basis (p : MvPolynomial (Fin 2) K) : ∃ p₀ p₁ : K[X], ∀ P : Pt W L, P ≠ 0 →
    MvPolynomial.aeval ![xc P, yc P] p = aeval (xc P) p₀ + aeval (xc P) p₁ * yc P := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨⟨p₀, p₁, hp⟩, q₀, q₁, hq⟩ := And.intro hp hq
    exact ⟨p₀ + q₀, p₁ + q₁, fun P h => by simp only [map_add, hp P h, hq P h]; ring⟩
  | mul_X p i hp =>
    obtain ⟨p₀, p₁, hp⟩ := hp
    fin_cases i
    · exact ⟨p₀ * X, p₁ * X, fun P h => by simp [hp P h]; ring⟩
    · refine ⟨p₁ * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆),
        p₀ - p₁ * (C W.a₁ * X + C W.a₃), fun P h => ?_⟩
      have := equation h
      simp [hp P h] at this ⊢
      linear_combination aeval (xc P) p₁ * this

lemma tendsto_xCoord_cofinite : Filter.Tendsto (xc : Pt W L → L) .cofinite .cofinite := by
  refine .cofinite_of_finite_preimage_singleton fun x => ?_
  by_cases h : ∃ Q : Pt W L, Q ≠ 0 ∧ xc Q = x
  · obtain ⟨Q, h, rfl⟩ := h
    exact (Set.toFinite {0, Q, -Q}).subset fun P hP =>
      (eq_or_ne P 0).imp_right (eq_or_eq_neg · h hP)
  · exact (Set.finite_singleton 0).subset fun P hP => by_contra fun h' => h ⟨P, h', hP⟩

lemma eventually_ne_zero {p₀ p₁ : K[X]} (h : p₀ ≠ 0 ∨ p₁ ≠ 0) :
    ∀ᶠ P : Pt W L in Filter.cofinite, aeval (xc P) p₀ + aeval (xc P) p₁ * yc P ≠ 0 := by
  have hN := Affine.CoordinateRing.degree_norm_smul_basis (W' := W.toAffine) p₀ p₁
  rw [Affine.CoordinateRing.norm_smul_basis] at hN
  set N := _ - p₁ ^ 2 * _ with e
  have h₀ : N ≠ 0 := fun e => by
    rw [e, degree_zero, eq_comm, max_eq_bot] at hN
    simp_all [two_smul]
  filter_upwards [(tendsto_xCoord_cofinite W).eventually (N.rootSet_finite L).compl_mem_cofinite,
    Filter.eventually_cofinite_ne 0] with P hx h hP
  refine hx ((mem_rootSet_of_ne h₀).2 ?_)
  have := equation h
  simp [e] at this hP ⊢
  grind
end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (V : WeierstrassCurve R)

theorem exists_gauss (p : MvPolynomial (Fin 2) K) : ∃ (c : K) (p' : MvPolynomial (Fin 2) R),
    (∀ P : Pt (V.baseChange K) (AlgebraicClosure K), P ≠ 0 →
      MvPolynomial.aeval ![xc P, yc P] p =
        algebraMap K _ c * MvPolynomial.aeval ![xc P, yc P] (p'.map (algebraMap R K))) ∧
    ∀ᶠ Q : Pt (V.map (residue R)) (AlgebraicClosure (ResidueField R)) in Filter.cofinite,
      MvPolynomial.aeval ![xc Q, yc Q] (p'.map (residue R)) ≠ 0 := by
  obtain ⟨p₀, p₁, hp⟩ := exists_basis (L := AlgebraicClosure K) (V.baseChange K) p
  rcases (p₀.coeffs ∪ p₁.coeffs).eq_empty_or_nonempty with h | h
  · exact ⟨0, 1, fun P h' => by simp_all, by simp⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image _ (val R K) h
  have h₀ : c ≠ 0 := by rintro rfl; simp [mem_coeffs_iff, eq_comm] at hc
  have lift (p : K[X]) (hp : p.coeffs ⊆ p₀.coeffs ∪ p₁.coeffs) : ∃ q : R[X],
      p = C c * q.map (algebraMap R K) ∧ (c ∈ p.coeffs → q.map (residue R) ≠ 0) := by
    obtain ⟨q, hq⟩ : C c⁻¹ * p ∈ lifts (algebraMap R K) := (lifts_iff_coeff_lifts _).2 fun n => by
      by_cases hn : p.coeff n = 0
      · exact ⟨0, by simp [hn]⟩
      refine IsDiscreteValuationRing.exists_lift_of_le_one ?_
      simpa [inv_mul_le_iff₀, pos_iff_ne_zero, h₀] using hmax _ (hp (coeff_mem_coeffs hn))
    refine ⟨q, by simp [show q.map _ = _ from hq, ← mul_assoc, ← C_mul, h₀], fun h e => ?_⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 h
    have : q.coeff n = 1 := IsFractionRing.injective R K (by simpa [h₀] using congrArg (coeff · n) hq)
    simpa [this] using congrArg (coeff · n) e
  obtain ⟨q₀, h₀, e₀⟩ := lift p₀ Finset.subset_union_left
  obtain ⟨q₁, h₁, e₁⟩ := lift p₁ Finset.subset_union_right
  refine ⟨c, q₀.toMvPolynomial 0 + q₁.toMvPolynomial 0 * MvPolynomial.X 1, fun P h => ?_, ?_⟩
  · rw [hp P h, h₀, h₁]
    simp [aeval_map_toMvPolynomial, mul_add, mul_assoc]
  · simpa [aeval_map_toMvPolynomial] using eventually_ne_zero _ ((Finset.mem_union.1 hc).imp e₀ e₁)

end Map
