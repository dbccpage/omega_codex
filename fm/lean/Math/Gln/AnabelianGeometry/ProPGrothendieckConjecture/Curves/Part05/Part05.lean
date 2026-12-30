import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F

theorem a3_int {R S F : Type} [CommRing R] [CommRing S] [Field F] [Algebra R F] [Algebra S F] (h : ∀ s : S, IsIntegral R (algebraMap S F s)) {a : F} (ha : IsIntegral S a) : IsIntegral R a :=
  isIntegral_trans (A := integralClosure R F) a (ha.map_of_comp_eq ((algebraMap S F).codRestrict (integralClosure R F) h) (RingHom.id F) rfl)

theorem a3_co (A : Type) {K F : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] [Field F] [Algebra K F] [Algebra A F]
    [IsScalarTower A K F] (N : IntermediateField K F) [FiniteDimensional K N] (φ : N →ₗ[K] K) : ∃ h : K, h ≠ 0 ∧ ∀ a : N, IsIntegral A (a : F) → ∃ r : A, algebraMap A K r = h * φ a := by
  let m := ((Algebra.traceForm K N).toDual (traceForm_nondegenerate K N)).symm φ
  have hm : ∀ a, Algebra.trace K N (m * a) = φ a := fun a => LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm K N) φ a
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff A K N).2 (Algebra.IsAlgebraic.isAlgebraic m)).exists_integral_multiple
  refine ⟨algebraMap A K y, (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 y0, fun a ha => ?_⟩
  have ha' : IsIntegral A a := (isIntegral_algHom_iff (N.val.restrictScalars A) Subtype.val_injective).1 ha
  refine IsIntegrallyClosed.isIntegral_iff.1 ?_
  have := Algebra.isIntegral_trace (L := K) (hy.mul ha')
  rwa [smul_mul_assoc, ← algebraMap_smul K y, map_smul, hm, smul_eq_mul] at this

theorem a3_closed {K F : Type} [NontriviallyNormedField K] [CompleteSpace K] [Field F] [Algebra K F] (v : AbsoluteValue F ℝ) (vc : ∀ c : K, v (algebraMap K F c) = ‖c‖)
    (E : Submodule K F) [FiniteDimensional K E] {y : F} (h : ∀ ε > 0, ∃ f ∈ E, v (y - f) < ε) : y ∈ E := by
  let _ := v.toNormedField
  let _ : NormedSpace K F := ⟨fun c a => by
    show v (c • a) ≤ ‖c‖ * v a
    rw [Algebra.smul_def, map_mul, vc]⟩
  refine E.closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨f, m, o⟩ := h ε e
  exact ⟨f, m, by rwa [dist_eq_norm]⟩

theorem a3_sum {F I : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {r : ℝ} (r0 : 0 ≤ r) (S : Finset I) {g : I → F} (h : ∀ i ∈ S, v (g i) ≤ r) : v (∑ i ∈ S, g i) ≤ r :=
  abv_multiset_sum_induction na (R := (· ≤ r)) r0 S.1 (fun _ _ => le_trans) h
theorem nonarchimedean_sum_lt {F I : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {r : ℝ} (r0 : 0 < r) (S : Finset I) {g : I → F} (h : ∀ i ∈ S, v (g i) < r) : v (∑ i ∈ S, g i) < r :=
  abv_multiset_sum_induction na (R := (· < r)) r0 S.1 (fun _ _ => lt_of_le_of_lt) h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {t : F} (t1 : v t ≤ 1)
variable (K v t) in
def isGaussNormValuation : Prop := ∀ (P : K[X]) n, v (algebraMap K F (P.coeff n)) ≤ v (aeval t P)
include na t1
theorem a3_up {r : ℝ} (r0 : 0 ≤ r) {P : K[X]} (h : ∀ n, v (algebraMap K F (P.coeff n)) ≤ r) : v (aeval t P) ≤ r := by
  rw [aeval_eq_sum_range]
  refine a3_sum na r0 _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.nonneg _) (pow_le_one₀ (v.nonneg _) t1)).trans (h i)
theorem a3_low [IsAlgClosed K] (h : ∀ c, 1 ≤ v (t + algebraMap K F c)) : isGaussNormValuation K v t := fun P => by
  have := IsAlgClosed.splits P
  induction this using Submonoid.closure_induction_left with
  | one => intro n; rw [coeff_one]; split_ifs <;> simp
  | mul_left f hf Q _ ih =>
    intro n
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hf
    · simp only [coeff_C_mul, map_mul, aeval_C]
      exact mul_le_mul_of_nonneg_left (ih n) (v.nonneg _)
    · have u : v (algebraMap K F a) ≤ v (t + algebraMap K F a) := by simpa using abv_sub_le_of_le_of_le na le_rfl (t1.trans (h a))
      simp only [map_mul, map_add, aeval_X, aeval_C]
      rw [add_mul, coeff_add, coeff_C_mul, map_add, map_mul]
      refine abv_add_le_of_le_of_le na (le_trans ?_ (le_mul_of_one_le_left (v.nonneg _) (h a))) ?_
      · cases n with
        | zero => simp
        | succ n => rw [coeff_X_mul]; exact ih n
      · rw [map_mul]
        exact mul_le_mul u (ih n) (v.nonneg _) (v.nonneg _)
theorem a3_max (g : isGaussNormValuation K v t) {P : K[X]} (h : P ≠ 0) : ∃ c : K, c ≠ 0 ∧ v (aeval t (C c * P)) = 1 := by
  obtain ⟨n, hn, m⟩ := P.support.exists_max_image (fun n => v (algebraMap K F (P.coeff n))) (support_nonempty.2 h)
  have c0 := mem_support_iff.1 hn
  have e : v (aeval t P) = v (algebraMap K F (P.coeff n)) := le_antisymm (a3_up na t1 (v.nonneg _) fun i => by
    by_cases o : i ∈ P.support
    · exact m i o
    · simp [notMem_support_iff.1 o]) (g P n)
  refine ⟨_, inv_ne_zero c0, ?_⟩
  rw [map_mul, aeval_C, map_mul, e, ← map_mul, ← map_mul, inv_mul_cancel₀ c0, map_one, map_one]
omit na t1
theorem a3_fr (h : K⟮t⟯ = ⊤) : IsFractionRing (Algebra.adjoin K {t}) F ∧ IsIntegrallyClosed (Algebra.adjoin K {t}) := by
  refine ⟨.of_field _ _ fun z => ?_, ?_⟩
  · obtain ⟨A, B, e⟩ := (mem_adjoin_simple_iff K z).1 (h ▸ mem_top)
    exact ⟨⟨_, Polynomial.aeval_mem_adjoin_singleton K t⟩, ⟨_, Polynomial.aeval_mem_adjoin_singleton K t⟩, e⟩
  · have : IsPrincipalIdealRing (Algebra.adjoin K {t}) := IsPrincipalIdealRing.of_surjective ((aeval (R := K) t).codRestrict _ fun _ => Polynomial.aeval_mem_adjoin_singleton K t) fun ⟨a, m⟩ => by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at m
      obtain ⟨P, rfl⟩ := m
      exact ⟨P, rfl⟩
    infer_instance
end

section
variable {K K₀ F : Type} [NontriviallyNormedField K] [Field K₀] [CharZero K₀] [Algebra K K₀] [Field F] [Algebra K F] [Algebra K₀ F] [IsScalarTower K K₀ F] {v : AbsoluteValue F ℝ} {w : AbsoluteValue K₀ ℝ}
  (na : IsNonarchimedean v) (vc : ∀ c : K, v (algebraMap K F c) = ‖c‖) (hw : ∀ r, v (algebraMap K₀ F r) = w r) {t : K₀} (t1 : w t = 1) (g : isGaussNormValuation K w t) (ht : K⟮t⟯ = ⊤)
  {V : ValuationSubring K₀} (hV : ∀ r ∈ V, w r ≤ 1) (N : IntermediateField K₀ F) [FiniteDimensional K₀ N] (hN : ∀ a ∈ N, v a ≤ 1 → IsIntegral V a)
omit [CharZero K₀] in
include ht in
theorem a3_inv : K⟮t⁻¹⟯ = ⊤ := eq_top_iff.2 (ht.ge.trans (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹))))
include na vc hw t1 g ht hV hN
theorem a3_cut (φ : N →ₗ[K₀] K₀) {r₁ r₂ : K₀} (o1 : r₁ ≠ 0) (o2 : r₂ ≠ 0) : ∃ (E : Submodule K K₀) (D : ℝ), FiniteDimensional K E ∧ ∀ (s s' : N) (c : K), c ≠ 0 →
    IsIntegral (Algebra.adjoin K {t}) (r₁ • s.1) → IsIntegral (Algebra.adjoin K {t⁻¹}) (r₂ • s'.1) → v (s - s') ≤ ‖c‖ → ∃ f ∈ E, w (φ s - f) ≤ D * ‖c‖ := by
  have nw : IsNonarchimedean w := fun a b => by simpa only [← hw, map_add] using na _ _
  obtain ⟨_, _⟩ := a3_fr ht
  obtain ⟨_, _⟩ := a3_fr (a3_inv ht)
  obtain ⟨h₁, p1, q1⟩ := a3_co (Algebra.adjoin K {t}) N φ
  obtain ⟨h₂, p2, q2⟩ := a3_co (Algebra.adjoin K {t⁻¹}) N φ
  obtain ⟨h₃, p3, q3⟩ := a3_co V N φ
  obtain ⟨A, B, e⟩ := (mem_adjoin_simple_iff K (h₁ * r₁ / (h₂ * r₂))).1 (ht ▸ mem_top)
  have B0 : aeval t B ≠ 0 := fun z => by simp [z, p1, p2, o1, o2] at e
  have t0 : t ≠ 0 := fun z => by simp [z] at t1
  set r := h₁ * r₁ * aeval t B with hr
  have r0 : r ≠ 0 := by simp [hr, p1, o1, B0]
  have e' : r = h₂ * r₂ * aeval t A := by rw [div_eq_div_iff (mul_ne_zero p2 o2) B0] at e; rw [hr, e]; ring
  refine ⟨Submodule.span K (Set.range fun i : Fin (A.natDegree + 1) => t ^ i.1 / r), (w h₃)⁻¹, FiniteDimensional.span_of_finite K (Set.finite_range _), fun s s' c c0 i1 i2 d => ?_⟩
  obtain ⟨⟨_, m1⟩, e1⟩ := q1 (r₁ • s) i1
  obtain ⟨⟨_, m2⟩, e2⟩ := q2 (r₂ • s') i2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 m2
  obtain ⟨P, rfl⟩ := m1
  obtain ⟨Q, rfl⟩ := m2
  have c1 : w (algebraMap K K₀ c) = ‖c‖ := by rw [← hw, ← IsScalarTower.algebraMap_apply, vc]
  have c2 := norm_pos_iff.2 c0
  obtain ⟨⟨_, m3⟩, rfl⟩ := q3 ((algebraMap K K₀ c)⁻¹ • (s - s')) (hN _ (Subtype.prop _) (by
    rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, hw, map_inv₀, c1]
    exact inv_mul_le_one_of_le₀ d c2.le))
  have m4 := hV _ m3
  rw [map_smul, smul_eq_mul, map_mul, map_mul, map_inv₀, c1, ← le_inv_mul_iff₀ (w.pos p3), inv_mul_le_iff₀ c2, mul_one, mul_comm, map_sub] at m4
  replace e1 : aeval t P = h₁ * (r₁ * φ s) := by simpa using e1
  replace e2 : aeval t⁻¹ Q = h₂ * (r₂ * φ s') := by simpa using e2
  have rv : aeval t Q.reverse = t ^ Q.natDegree * aeval t⁻¹ Q := by
    have := invertibleOfNonzero (inv_ne_zero t0)
    have u := eval₂_reverse_mul_pow (algebraMap K K₀) t⁻¹ Q
    rw [invOf_eq_inv, inv_inv] at u
    rw [aeval_def, aeval_def, ← u, inv_pow]
    field_simp
  have U : w (aeval t (X ^ Q.natDegree * (B * P) - A * Q.reverse)) = w r * w (φ s - φ s') := by
    have : aeval t (X ^ Q.natDegree * (B * P) - A * Q.reverse) = t ^ Q.natDegree * (r * (φ s - φ s')) := by
      simp only [map_sub, map_mul, map_pow, aeval_X, rv, e1, e2]
      linear_combination t ^ Q.natDegree * φ s' * e' - t ^ Q.natDegree * φ s * hr
    rw [this, map_mul, map_mul, map_pow, t1, one_pow, one_mul]
  let P₀ : K[X] := ∑ i ∈ Finset.range (A.natDegree + 1), monomial i ((B * P).coeff i)
  refine ⟨aeval t P₀ / r, ?_, le_trans ?_ m4⟩
  · simp only [P₀, map_sum, aeval_monomial, Finset.sum_div]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [mul_div_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨i, Finset.mem_range.1 hi⟩ : Fin _)))
  · have : φ s - aeval t P₀ / r = aeval t (B * P - P₀) / r := by
      rw [map_sub, map_mul, e1, sub_div, sub_left_inj, eq_div_iff r0, hr]; ring
    rw [this, map_div₀, div_le_iff₀' (w.pos r0), ← U]
    refine a3_up nw t1.le (w.nonneg _) fun n => ?_
    simp only [P₀, coeff_sub, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with o
    · simp
    · convert g _ (n + Q.natDegree) using 3
      rw [coeff_sub, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt (p := A * _) ((natDegree_mul_le.trans (add_le_add_right (reverse_natDegree_le Q) _)).trans_lt (by omega))]
theorem mem_field_of_limit_of_regular_on_charts [CompleteSpace K] {y : F} (al : IsAlgebraic K₀ y) (h : ∀ ε > 0, ∃ s ∈ N, ∃ s' ∈ N, v (y - s) < ε ∧ v (y - s') < ε ∧ (∀ r : K₀, IsIntegral (Algebra.adjoin K {t}) (r • y) → IsIntegral (Algebra.adjoin K {t}) (r • s)) ∧
    ∀ r : K₀, IsIntegral (Algebra.adjoin K {t⁻¹}) (r • y) → IsIntegral (Algebra.adjoin K {t⁻¹}) (r • s')) : y ∈ N := by
  obtain ⟨_, _⟩ := a3_fr ht
  obtain ⟨_, _⟩ := a3_fr (a3_inv ht)
  obtain ⟨r₁, o1, i1⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K {t}) K₀ F).2 al).exists_integral_multiple
  obtain ⟨r₂, o2, i2⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin K {t⁻¹}) K₀ F).2 al).exists_integral_multiple
  let b := Module.finBasis K₀ N
  choose E D fd hE using fun j => a3_cut na vc hw t1 g ht hV N hN (b.coord j) (r₁ := r₁) (r₂ := r₂) (by simpa using o1) (by simpa using o2)
  let l : _ → K₀ →ₗ[K] F := fun j => (LinearMap.toSpanSingleton K₀ F (b j)).restrictScalars K
  have le : (⨆ j, (E j).map (l j)) ≤ N.toSubalgebra.toSubmodule.restrictScalars K := iSup_le fun j => by
    rintro _ ⟨r, -, rfl⟩
    exact N.smul_mem (b j).2
  refine le (a3_closed v vc _ fun ε ε0 => ?_)
  obtain ⟨M, hM⟩ := (Set.finite_range fun j => D j * v (b j)).bddAbove
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt K (show 0 < ε / (|M| + 1) by positivity)
  obtain ⟨s, m, s', m', d, d', j1, j2⟩ := h _ (lt_min ε0 c0)
  choose f mf hf using fun j => hE j ⟨s, m⟩ ⟨s', m'⟩ c (norm_pos_iff.1 c0) (j1 _ i1) (j2 _ i2) (by simpa using (abv_sub_lt_of_lt_of_lt na d' d).le.trans (min_le_right _ _))
  refine ⟨∑ j, f j • (b j).1, Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, mf j, rfl⟩, ?_⟩
  have u : s = ∑ j, b.coord j ⟨s, m⟩ • (b j).1 := by
    have := congrArg N.val (b.sum_repr ⟨s, m⟩).symm
    simp only [map_sum, map_smul] at this
    exact this
  rw [← sub_add_sub_cancel y s]
  refine abv_add_lt_of_lt_of_lt na (d.trans_le (min_le_left _ _)) ?_
  rw [u, ← Finset.sum_sub_distrib]
  refine nonarchimedean_sum_lt na ε0 _ fun j _ => ?_
  rw [← sub_smul, Algebra.smul_def, map_mul, hw]
  rw [lt_div_iff₀ (by positivity)] at c1
  have := (hM ⟨j, rfl⟩).trans (le_abs_self M)
  nlinarith [mul_le_mul_of_nonneg_right (hf j) (v.nonneg (b j))]
end
end ProPGrothendieck.CurveTowers.G
