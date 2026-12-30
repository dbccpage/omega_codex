import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Diagonal
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.BrianconSkoda

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.MeanValue
open Filter
open scoped Pointwise

variable {W : Type} [Field W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem exists_scaled_equation (B : Subring W) {E : Polynomial W} (hE : E.Monic) {b c : W} (hb : E.eval b = 0)
    (h : ∀ k < E.natDegree, E.coeff k * c ^ (E.natDegree - k) ∈ B) :
    ∃ E' : Polynomial B, E'.Monic ∧ E'.eval₂ B.subtype (c * b) = 0 ∧ E'.natDegree = E.natDegree ∧
      ∀ k, (E'.coeff k : W) = E.coeff k * c ^ (E.natDegree - k) := by
  obtain ⟨E', h1, h2, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := B.subtype) (p := E.scaleRoots c)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun k => ⟨⟨(E.scaleRoots c).coeff k, by
      rw [Polynomial.coeff_scaleRoots]
      rcases lt_trichotomy k E.natDegree with hk | rfl | hk
      · exact h k hk
      · simp [hE.leadingCoeff]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]⟩, rfl⟩) ((Polynomial.monic_scaleRoots_iff c).2 hE)
  refine ⟨E', h3, ?_, by simpa using h2, fun k => by simpa using congrArg (·.coeff k) h1⟩
  rw [← Polynomial.eval_map, h1, Polynomial.scaleRoots_eval_mul, hb, mul_zero]

theorem sum_le_totalDegree {R : Type} [CommRing R] {Q : MvPolynomial (Fin d) R} {α : Fin d →₀ ℕ}
    (h : α ∈ Q.support) : ∑ i, α i ≤ Q.totalDegree := by
  simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree h

variable [Algebra Qbar W] (C : Coordinates W d)

variable (v) in
def Near (x : Fin d → W) (a : Fin d → Qbar) (r : ℝ) (z : Point W) : Prop :=
  ∀ i, x i ∈ z.ring ∧ v (z (x i) - a i) ≤ r

theorem adjoin_rescale (x : Fin d → W) (a : Fin d → Qbar) {t : Qbar} (ht : t ≠ 0) :
    Algebra.adjoin Qbar (Set.range fun i => t⁻¹ • (x i - algebraMap Qbar W (a i))) =
      Algebra.adjoin Qbar (Set.range x) := by
  apply le_antisymm <;> refine Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_)
  · exact Subalgebra.smul_mem _
      (sub_mem (Algebra.subset_adjoin (Set.mem_range_self i)) (Subalgebra.algebraMap_mem _ _)) _
  · rw [show x i = t • t⁻¹ • (x i - algebraMap Qbar W (a i)) + algebraMap Qbar W (a i) by simp [ht]]
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ ?_ _) (Subalgebra.algebraMap_mem _ _)
    exact Algebra.subset_adjoin ⟨i, rfl⟩

theorem exists_rescale (v : AbsoluteValue Qbar ℝ) (a : Fin d → Qbar) {t : Qbar} (ht : t ≠ 0) :
    ∃ C' : Coordinates W d, (∀ i, C'.x i = t⁻¹ • (C.x i - algebraMap Qbar W (a i))) ∧
      regular C'.x = regular C.x ∧ ∀ z, InPolydisc v C'.x 1 z ↔ Near v C.x a (v t) z := by
  have h := adjoin_rescale C.x a ht
  refine ⟨⟨fun i => t⁻¹ • (C.x i - algebraMap Qbar W (a i)), fun i => t • C.D i, ?_, fun i j => ?_⟩,
    fun _ => rfl, congrArg (fun A : Subalgebra Qbar W => (integralClosure A W).restrictScalars Qbar) h,
    fun z => forall_congr' fun i => ?_⟩
  · rw [show IntermediateField.adjoin Qbar (Set.range fun i => t⁻¹ • (C.x i - algebraMap Qbar W (a i))) =
      IntermediateField.adjoin Qbar (Set.range C.x) by ext; simp only [IntermediateField.mem_adjoin_iff_div, h]]
    exact C.isAlgebraic
  · rw [Derivation.smul_apply, Derivation.map_smul, smul_inv_smul₀ ht, map_sub, Derivation.map_algebraMap,
      sub_zero, C.D_x]
  · have h1 : t⁻¹ • (C.x i - algebraMap Qbar W (a i)) ∈ z.ring ↔ C.x i ∈ z.ring :=
      ⟨fun h => by simpa [ht] using add_mem (z.smul_mem t h) (z.algebraMap_mem (a i)),
        fun h => z.smul_mem _ (sub_mem h (z.algebraMap_mem _))⟩
    dsimp only
    rw [h1]
    refine and_congr_right fun h => ?_
    rw [z.value_smul, z.value_sub h (z.algebraMap_mem _), z.value_algebraMap, map_mul, map_inv₀,
      inv_mul_le_one₀ (v.pos ht)]

theorem eventually_bound (hv : IsAbove v ℓ) (a : Fin d → Qbar) {t : Qbar} (ht : t ≠ 0) {b : W}
    (hb : b ∈ regular C.x) : ∀ᶠ M in atTop, ∀ z, Near v C.x a (v t) z → v (z b) ≤ M := by
  obtain ⟨C', -, h1, h2⟩ := exists_rescale C v a ht
  obtain ⟨M, hM⟩ := exists_gaussLE C' hv b
  filter_upwards [eventually_ge_atTop M] with M' hM' z hz
  exact ((gaussLE_iff C' hv (h1 ▸ hb)).1 hM z ((h2 z).2 hz)).trans hM'

theorem isLinearSystem_x : IsLinearSystem ⊤ (insert 1 (Set.range C.x)) := by
  refine ⟨Set.toFinite _, Set.insert_nonempty _ _, ?_, fun _ _ => trivial⟩
  rintro (h | ⟨i, h⟩)
  · exact zero_ne_one h
  · simpa [h] using C.D_x i i

theorem polynomials_le {n : ℕ} {x : Fin n → W} : polynomials v x ≤ integers v x :=
  fun b hb => isIntegral_algebraMap (x := (⟨b, hb⟩ : polynomials v x))

def otherChart (x : Fin d → W) (X : W) : Fin (d + 1) → W := (· / X) ∘ Fin.cons 1 x

theorem eventually_homogenize {X s : W} (hX : X ∈ insert 1 (Set.range C.x))
    (hs : s ∈ integers v (otherChart C.x X)) :
    ∀ᶠ n in atTop, s * X ^ n ∈ integers v C.x ∧ s * X ^ n ∈ degreeLE C.x n := by
  have hr : Set.range (otherChart C.x X) = (· / X) '' insert 1 (Set.range C.x) := by
    rw [otherChart, Set.range_comp, Fin.range_cons]
  have hτ : ∀ y ∈ insert 1 (Set.range C.x), y ∈ polynomials v C.x := by
    rintro y (rfl | h)
    exacts [one_mem _, Subring.subset_closure (.inr h)]
  have hup {B : Subring W} (hB : X ∈ B) {c : W} (n : ℕ) (h : c * X ^ n ∈ B) : ∀ᶠ n in atTop, c * X ^ n ∈ B := by
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← pow_mul_pow_sub X hm, ← mul_assoc]
    exact mul_mem h (pow_mem hB _)
  refine .and ?_ (eventually_mul_pow_mem_sections (isLinearSystem_x C) hX
    (mem_chart.2 ⟨trivial, by rw [← hr]; exact mem_regular_of_mem_integers hs⟩))
  have h1 : ∀ c ∈ polynomials v (otherChart C.x X), ∀ᶠ n in atTop, c * X ^ n ∈ polynomials v C.x := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c h =>
      rw [hr] at h
      rcases h with h | ⟨y, hy, rfl⟩
      · exact hup (hτ X hX) 0 (by rw [pow_zero, mul_one]; exact Subring.subset_closure (.inl h))
      · exact hup (hτ X hX) 1 (by simpa [(isLinearSystem_x C).ne_zero hX] using hτ y hy)
    | zero => simp
    | one => exact hup (hτ X hX) 0 (by simp)
    | add _ _ _ _ h h' => filter_upwards [h, h'] with n h h'; rw [add_mul]; exact add_mem h h'
    | neg _ _ h => simpa using h
    | mul _ _ _ _ h h' =>
      obtain ⟨n, h, h'⟩ := (h.and h').exists
      exact hup (hτ X hX) (n + n) (by rw [pow_add, mul_mul_mul_comm]; exact mul_mem h h')
  obtain ⟨E, hE, hEs⟩ := hs
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((eventually_all_finset (Finset.range E.natDegree)).2 fun k _ => h1 _ (E.coeff k).2)
  obtain ⟨E', h2, h3, -⟩ := exists_scaled_equation (polynomials v C.x) (hE.map (algebraMap _ W)) (b := s)
    (c := X ^ n) (by rwa [Polynomial.eval_map]) fun k hk => by
      rw [hE.natDegree_map] at hk ⊢
      rw [Polynomial.coeff_map, ← pow_mul]
      exact hn _ (Nat.le_mul_of_pos_right _ (by omega)) k (Finset.mem_range.2 hk)
  exact hup (polynomials_le (hτ X hX)) n (by rw [mul_comm]; exact ⟨E', h2, h3⟩)

theorem exists_eq_of_blowup [IsAlgClosed W] (hv : IsAbove v ℓ) {n : ℕ} {y : Fin n → W} {t π : Qbar} (ht : t ≠ 0)
    (ht₁ : v t ≤ 1) (hπ : v π < 1) (f : Fin d → integers v y) (c T : integers v y)
    (hT : (T : W) = algebraMap Qbar W t) (hc : c ∈ Ideal.span (insert T (Set.range f)))
    (hf : ∀ i, (f i : W) = C.x i * c) {b : W} (hb : b ∈ integers v C.x) :
    ∃ (k : ℕ) (s₀ : integers v y) (s : Fin d → integers v y),
      algebraMap Qbar W π * ((c : W) ^ (k + d) * b) = s₀ * algebraMap Qbar W t ^ k + ∑ i, (s i : W) * f i := by
  let _ : Algebra hv.ring (integers v y) := (((algebraMap Qbar W).comp hv.ring.subtype).codRestrict _
    fun a => polynomials_le (Subring.subset_closure (.inl ⟨a, a.2, rfl⟩))).toAlgebra
  obtain ⟨k, hk⟩ := (mem_regular_iff C).1 (mem_regular_of_mem_integers hb)
  obtain ⟨E, hE, hEb, hdeg⟩ := exists_equation C hv (q := 1) hb (by rwa [pow_one])
  have hQ (Q : MvPolynomial (Fin d) hv.ring) (N : ℕ) (h : Q.totalDegree ≤ N) :
      ∃ q ∈ Ideal.span (insert T (Set.range f)) ^ N, (q : W) = MvPolynomial.aeval C.x Q * (c : W) ^ N := by
    refine ⟨∑ α ∈ Q.support, algebraMap hv.ring _ (Q.coeff α) * ((∏ i, f i ^ α i) * c ^ (N - ∑ i, α i)),
      sum_mem fun α hα => Ideal.mul_mem_left _ _ ?_, ?_⟩
    · rw [← pow_mul_pow_sub (Ideal.span _) ((sum_le_totalDegree hα).trans h), ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.mul_mem_mul (Ideal.prod_mem_prod fun i _ =>
        Ideal.pow_mem_pow (Ideal.subset_span (.inr ⟨i, rfl⟩)) _) (Ideal.pow_mem_pow hc _)
    · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun α hα => ?_
      simp only [hf, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc,
        pow_mul_pow_sub _ ((sum_le_totalDegree hα).trans h)]
      rfl
  choose q hq hq' using fun i => hQ (E.coeff i) ((k + d) * (E.natDegree - i))
    ((one_mul _).ge.trans ((hdeg i).trans (by gcongr; omega)))
  have hq'' (i) : (E.map (MvPolynomial.aeval C.x).toRingHom).coeff i *
      ((c : W) ^ (k + d)) ^ ((E.map (MvPolynomial.aeval C.x).toRingHom).natDegree - i) = q i := by
    rw [hq', hE.natDegree_map, Polynomial.coeff_map, pow_mul]; rfl
  obtain ⟨E', h1, h2, h3, h4⟩ := exists_scaled_equation (integers v y) (hE.map (MvPolynomial.aeval C.x).toRingHom)
    (b := b) (c := (c : W) ^ (k + d)) (by rwa [Polynomial.eval_map]) fun i _ => hq'' i ▸ (q i).2
  have hmem : (c : W) ^ (k + d) * b ∈ integers v y :=
    isIntegral_trans (R := polynomials v y) (A := integralClosure (polynomials v y) W) _ ⟨E', h1, h2⟩
  have hdvd (a : hv.ring) (ha : v a < 1) : ∃ k, (⟨t, ht₁⟩ : hv.ring) ∣ a ^ k := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (v.pos ht) ha
    refine ⟨k, ⟨(a : Qbar) ^ k / t, show v _ ≤ 1 from ?_⟩, Subtype.ext (mul_div_cancel₀ _ ht).symm⟩
    rw [map_div₀, map_pow, div_le_one (v.pos ht)]
    exact hk.le
  obtain rfl : algebraMap hv.ring (integers v y) ⟨t, ht₁⟩ = T := Subtype.ext hT.symm
  have h5 := briancon_skoda (N := k + d) hv.prime
    (hdvd ℓ (by push_cast; rw [hv.apply_eq]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hv.prime.one_lt)))
    (hdvd ⟨π, hπ.le⟩ hπ) f (b := ⟨_, hmem⟩) h1
    (Subtype.ext ((Polynomial.eval₂_hom (integers v y).subtype _).symm.trans h2)) fun i => by
      rw [show E'.coeff i = q i from Subtype.ext ((h4 i).trans (hq'' i)), h3, hE.natDegree_map]
      exact hq i
  rw [Fintype.card_fin, Nat.add_sub_cancel, Ideal.span_insert] at h5
  have h6 (I J : Ideal (integers v y)) : (I ⊔ J) ^ k ≤ I ^ k ⊔ J := fun a ha => by
    simpa only [Ideal.map_pow, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq,
      ← Ideal.mem_quotient_iff_mem_sup] using Ideal.mem_map_of_mem (Ideal.Quotient.mk J) ha
  replace h5 := h6 _ _ h5
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton_sup] at h5
  obtain ⟨s₀, _, hs, h7⟩ := h5
  obtain ⟨s, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs
  refine ⟨k, s₀, s, (congrArg Subtype.val h7.symm).trans ?_⟩
  push_cast
  rfl

theorem exists_eq_of_near [IsAlgClosed W] (hv : IsAbove v ℓ) {a : Fin d → Qbar} {t π a₀ : Qbar} {X b : W}
    (ht : t ≠ 0) (ht₁ : v t ≤ 1) (hπ : v π < 1) (hX : X = 1 ∧ a₀ = 1 ∨ ∃ i, X = C.x i ∧ a₀ = a i)
    (h₁ : 1 ≤ v a₀) (ha : ∀ i, v (a i) ≤ v a₀) (hb : b ∈ regular C.x)
    (h : ∀ z, Near v C.x a (v t) z → v (z b) ≤ 1) :
    ∃ (m n : ℕ) (s₀ : W) (s : Fin d → W), s₀ ∈ integers v C.x ∧ s₀ ∈ degreeLE C.x (n + m) ∧
      (∀ i, s i ∈ regular C.x) ∧ algebraMap Qbar W (π * (t / a₀ ^ 2) ^ d * a₀ ^ m) * X ^ n * b =
        s₀ + ∑ i, (C.x i - algebraMap Qbar W (a i)) * s i := by
  obtain ⟨C', hx, hreg, hdisc⟩ := exists_rescale C v a ht
  have hXτ : X ∈ insert 1 (Set.range C.x) := by rcases hX with ⟨rfl, -⟩ | ⟨i, rfl, -⟩ <;> simp
  have hX0 := (isLinearSystem_x C).ne_zero hXτ
  have h₀ : a₀ ≠ 0 := v.pos_iff.1 (one_pos.trans_le h₁)
  have h₀' : algebraMap Qbar W a₀ ≠ 0 := by simpa using h₀
  have ht' : algebraMap Qbar W t ≠ 0 := by simpa using ht
  let O (c : Qbar) (hc : v c ≤ v a₀) : integers v (otherChart C.x X) :=
    ⟨algebraMap Qbar W (c / a₀), polynomials_le (Subring.subset_closure
      (.inl ⟨_, (map_div₀ v _ _).trans_le (div_le_one_of_le₀ hc (v.nonneg _)), rfl⟩))⟩
  let Y (i : Fin (d + 1)) : integers v (otherChart C.x X) :=
    ⟨otherChart C.x X i, polynomials_le (Subring.subset_closure (.inr ⟨i, rfl⟩))⟩
  have hO (c hc) : (O c hc : W) = algebraMap Qbar W c / algebraMap Qbar W a₀ := map_div₀ _ _ _
  have hY0 : (Y 0 : W) = 1 / X := rfl
  have hY (i : Fin d) : (Y i.succ : W) = C.x i / X := rfl
  clear_value O Y
  have h1 : v 1 ≤ v a₀ := by rwa [map_one]
  obtain ⟨f, hf⟩ : ∃ f : Fin d → integers v (otherChart C.x X), ∀ i,
      (f i : W) = (C.x i - algebraMap Qbar W (a i)) / (X * algebraMap Qbar W a₀) :=
    ⟨fun i => O 1 h1 * Y i.succ - O _ (ha i) * Y 0, fun i => by
      push_cast; simp only [hO, hY, hY0, map_one]; field_simp⟩
  obtain ⟨k, s₀, s, hs⟩ := exists_eq_of_blowup C' hv (t := t / a₀ ^ 2) (div_ne_zero ht (pow_ne_zero _ h₀))
    (by rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (ht₁.trans (one_le_pow₀ h₁)) (by positivity)) hπ f
    (O t (ht₁.trans h₁) * Y 0) (O t (ht₁.trans h₁) * O 1 h1)
    (by rw [Subring.coe_mul, hO, hO, map_one, map_div₀, map_pow]; field_simp)
    (by
      rcases hX with ⟨hX, ha₀⟩ | ⟨i, hX, ha₀⟩
      · refine Ideal.subset_span (.inl (Subtype.ext ?_))
        simp only [Subring.coe_mul, hO, hY0]
        simp [hX, ha₀]
      · refine Ideal.mem_span_insert.2 ⟨1, -O t (ht₁.trans h₁) * f i,
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), Subtype.ext ?_⟩
        push_cast
        simp only [hO, hY0, hf, map_one, ← hX, ← ha₀]
        field_simp
        ring)
    (fun i => by rw [Subring.coe_mul, hO, hY0, hf, hx, Algebra.smul_def, map_inv₀]; field_simp)
    ((mem_integers_iff C' hv).2 ⟨hreg ▸ hb, (gaussLE_iff C' hv (hreg ▸ hb)).2 fun z hz => h z ((hdisc z).1 hz)⟩)
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((eventually_homogenize C hXτ s₀.2).and
    (eventually_all.2 fun i => eventually_homogenize C hXτ (s i).2))
  obtain ⟨h2, h3⟩ := (hn (n + 1 + (k + d)) (by omega)).1
  refine ⟨k + d, n + 1, _, fun i => algebraMap Qbar W ((t / a₀ ^ 2) ^ k * a₀)⁻¹ * (s i * X ^ (n + (k + d))),
    h2, h3, fun i => mul_mem (Subalgebra.algebraMap_mem _ _)
      (mem_regular_of_mem_integers ((hn _ (by omega)).2 i).1), ?_⟩
  have h4 := congrArg (· * (X ^ (n + 1 + (k + d)) / algebraMap Qbar W (t / a₀ ^ 2) ^ k)) hs
  simp only [Subring.coe_mul, hO, hY0, hf, add_mul, Finset.sum_mul, map_mul, map_div₀, map_pow, map_inv₀,
    div_pow, mul_pow, one_pow] at h4 ⊢
  refine Eq.trans ?_ (h4.trans (congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_))) <;> field_simp <;> ring

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.MeanValue
