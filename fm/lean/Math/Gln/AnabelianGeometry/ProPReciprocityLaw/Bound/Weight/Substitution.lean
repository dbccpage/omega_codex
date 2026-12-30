import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Operations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Weight.Cauchy

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound

variable {σ ι R : Type} [Fintype σ] [Fintype ι] [CommRing R] {t : σ → R} {H h : ℕ} {α : R}

theorem Weight.exists_homogenization {Q : MvPolynomial ι ℤ} (hQ : Q.totalDegree ≤ H) :
    ∃ G : MvPolynomial (Option ι) ℤ, ∀ (S : Type) [CommRing S] (q : S) (y : ι → S),
      eval₂Hom (Int.castRingHom S) (fun o => o.elim q fun i => q * y i) G =
        q ^ H * eval₂Hom (Int.castRingHom S) y Q := by
  refine ⟨∑ μ ∈ Q.support, C (Q.coeff μ) * X none ^ (H - ∑ i, μ i) * ∏ i, X (some i) ^ μ i,
    fun S _ q y => ?_⟩
  rw [map_sum, coe_eval₂Hom _ y, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have := (le_totalDegree hμ).trans hQ
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  rw [← pow_sub_mul_pow q this]
  simp only [map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', Option.elim, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem Weight.exists_monic_homogenization {P : Polynomial (MvPolynomial ι ℤ)} (hP : P.Monic)
    (hd : ∀ k, (P.coeff k).totalDegree ≤ H * (P.natDegree - k)) :
    ∃ G : Polynomial (MvPolynomial (Option ι) ℤ), G.Monic ∧
      ∀ (S : Type) [CommRing S] (q z : S) (y : ι → S),
        G.eval₂ (eval₂Hom (Int.castRingHom S) fun o => o.elim q fun i => q * y i) (q ^ H * z) =
          (q ^ H) ^ P.natDegree * P.eval₂ (eval₂Hom (Int.castRingHom S) y) z := by
  choose G hG using fun k : Fin P.natDegree => exists_homogenization (hd k)
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt G), fun S _ q z y => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range (p := P), Finset.sum_range_succ_comm, Finset.sum_range]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, hG, hP.coeff_natDegree, map_one, one_mul, mul_add,
    Finset.mul_sum, mul_pow, add_right_inj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_sub_mul_pow (q ^ H) k.2.le]
  ring

theorem HasWeight.subst {y : ι → R} {q : R} (hα : HasWeight y H α)
    (hq : HasWeight t h q) (hy : ∀ i, HasWeight t h (q * y i)) :
    HasWeight t (H * (h + 2)) (q ^ H * α) := by
  obtain ⟨P, hP, h0, hb⟩ := hα
  obtain ⟨G, hG, e⟩ := Weight.exists_monic_homogenization hP fun k =>
    Weight.totalDegree_le_of_growth (Int.castRingHom ℂ).injective_int (Nat.cast_nonneg _)
      (Weight.norm_eval₂_coeff_le hP hb k)
  have key : ∀ u z, G.eval₂ (eval₂Hom (Int.castRingHom ℂ) u) z = 0 →
      ‖z‖ ≤ (2 * ‖u none‖ + ‖fun i => u (some i)‖) ^ H := by
    refine ((dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval none)).induction
      (fun u (hu : u none ≠ 0) z hz => ?_) (Weight.isClosed_setOf_norm_root_le hG _ (by fun_prop))
    obtain ⟨c, hc, v, rfl⟩ : ∃ c ≠ 0, ∃ v : ι → ℂ, u = fun o => o.elim c fun i => c * v i :=
      ⟨_, hu, fun i => u (some i) / u none, funext fun o => by
        cases o <;> simp [mul_div_cancel₀ _ hu]⟩
    obtain ⟨w, rfl⟩ := mul_left_surjective₀ (pow_ne_zero H hc) z
    rw [e, mul_eq_zero_iff_left (by simp [hc])] at hz
    change ‖c ^ H * w‖ ≤ (2 * ‖c‖ + ‖c • v‖) ^ H
    rw [norm_smul, mul_comm 2, ← mul_add, mul_pow]
    exact norm_mul_le_of_le (norm_pow_le _ _) (hb v w hz)
  refine hasWeight_of_root (y := fun o : Option ι => o.elim q fun i => q * y i) (w := fun _ => h)
    (Option.forall.2 ⟨hq, hy⟩) hG (by rw [e, h0, mul_zero]) fun r hr u hu z hz => ?_
  have hpos : 0 ≤ r ^ h := by positivity
  have := (pi_norm_le_iff_of_nonneg hpos).2 fun i => hu (some i)
  have h4 : 4 ≤ r ^ 2 := by nlinarith
  rw [pow_mul', pow_add]
  exact (key u z hz).trans (pow_le_pow_left₀ (by positivity) (by nlinarith [hu none]) H)

theorem HasWeight.trans {y : ι → R} (hα : HasWeight y H α) (hy : ∀ i, HasWeight t h (y i)) :
    HasWeight t (H * (h + 2)) α := by
  simpa using hα.subst (t := t) (h := h) hasWeight_one (by simpa using hy)

end MainClauses.AnabelianReciprocity.ProP.Bound
