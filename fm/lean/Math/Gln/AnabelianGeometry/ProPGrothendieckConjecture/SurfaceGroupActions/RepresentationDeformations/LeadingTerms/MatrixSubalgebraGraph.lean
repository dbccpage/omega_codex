import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Form

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix PowerSeries
section
variable {K n : Type} [NormedField K] [CompleteSpace K] [CharZero K] [Fintype n] [DecidableEq n]

def convergesAbsolutelyTo (t : K) (x : K⟦X⟧) (y : K) : Prop := (Summable fun j => ‖x.coeff j * t ^ j‖) ∧ HasSum (fun j => x.coeff j * t ^ j) y

omit [CompleteSpace K] [CharZero K] in
theorem convergesAbsolutelyTo_add {t : K} {x x' : K⟦X⟧} {y y' : K} (h : convergesAbsolutelyTo t x y) (h' : convergesAbsolutelyTo t x' y') : convergesAbsolutelyTo t (x + x') (y + y') := by
  refine ⟨(h.1.add h'.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_, ?_⟩
  · rw [map_add, add_mul]; exact norm_add_le _ _
  · simpa only [map_add, add_mul] using h.2.add h'.2

omit [CompleteSpace K] [CharZero K] in
theorem convergesAbsolutelyTo_C (t c : K) : convergesAbsolutelyTo t (C c) c := by
  have e : ∀ j ≠ 0, (C c : K⟦X⟧).coeff j * t ^ j = 0 := fun j h => by simp [coeff_C, h]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun j h => by rw [e j (by simpa using h), norm_zero], ?_⟩
  simpa using hasSum_single (f := fun j => (C c : K⟦X⟧).coeff j * t ^ j) 0 e

omit [CharZero K] in
theorem convergesAbsolutelyTo_mul {t : K} {x x' : K⟦X⟧} {y y' : K} (h : convergesAbsolutelyTo t x y) (h' : convergesAbsolutelyTo t x' y') : convergesAbsolutelyTo t (x * x') (y * y') := by
  have e : ∀ j, (x * x').coeff j * t ^ j = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j, (x.coeff q.1 * t ^ q.1) * (x'.coeff q.2 * t ^ q.2) := fun j => by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq]; ring
  have s := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  simp only [convergesAbsolutelyTo, e]
  refine ⟨s, ?_⟩
  rw [← h.2.tsum_eq, ← h'.2.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1]
  exact s.of_norm.hasSum

omit [CompleteSpace K] [CharZero K] in
theorem convergesAbsolutelyTo_sum {t : K} {ι : Type} (s : Finset ι) {x : ι → K⟦X⟧} {y : ι → K} (h : ∀ i, convergesAbsolutelyTo t (x i) (y i)) :
    convergesAbsolutelyTo t (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convergesAbsolutelyTo_C t 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact convergesAbsolutelyTo_add (h a) ih

def entrywiseScaledDerivative (L : K⟦X⟧) (Y : Matrix n n K⟦X⟧) : Matrix n n K⟦X⟧ := Y.map fun x => L * derivative (R := K) x

omit [CompleteSpace K] [CharZero K] [DecidableEq n] in
theorem entrywiseScaledDerivative_mul (L : K⟦X⟧) (Y Z : Matrix n n K⟦X⟧) : entrywiseScaledDerivative L (Y * Z) = entrywiseScaledDerivative L Y * Z + Y * entrywiseScaledDerivative L Z := by
  refine Matrix.ext fun i k => ?_
  simp only [entrywiseScaledDerivative, map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [CompleteSpace K] [CharZero K] [DecidableEq n] [Fintype n] in
theorem entrywiseScaledDerivative_add (L : K⟦X⟧) (Y Z : Matrix n n K⟦X⟧) : entrywiseScaledDerivative L (Y + Z) = entrywiseScaledDerivative L Y + entrywiseScaledDerivative L Z := by
  refine Matrix.ext fun i k => ?_
  simp only [entrywiseScaledDerivative, map_apply, Matrix.add_apply, map_add, mul_add]

omit [CompleteSpace K] [CharZero K] in
theorem entrywiseScaledDerivative_scalar (L x : K⟦X⟧) : entrywiseScaledDerivative L (scalar n x) = scalar n (L * derivative (R := K) x) := by
  refine Matrix.ext fun i k => ?_
  by_cases h : i = k <;> simp [entrywiseScaledDerivative, h]

def flatSectionValuePairs (L : K⟦X⟧) (B : Matrix n n K⟦X⟧) (t : K) : Subalgebra K (Matrix n n K × Matrix n n K) where
  carrier := {P | ∃ Y, entrywiseScaledDerivative L Y = B * Y - Y * B ∧ Y.map constantCoeff = P.1 ∧ ∀ i k, convergesAbsolutelyTo t (Y i k) (P.2 i k)}
  mul_mem' := by
    rintro P Q ⟨Y, a, b, c⟩ ⟨Z, a', b', c'⟩
    refine ⟨Y * Z, ?_, ?_, fun i k => ?_⟩
    · rw [entrywiseScaledDerivative_mul, a, a']; noncomm_ring
    · rw [Matrix.map_mul, b, b']; rfl
    · exact convergesAbsolutelyTo_sum _ fun j => convergesAbsolutelyTo_mul (c i j) (c' j k)
  add_mem' := by
    rintro P Q ⟨Y, a, b, c⟩ ⟨Z, a', b', c'⟩
    refine ⟨Y + Z, ?_, ?_, fun i k => convergesAbsolutelyTo_add (c i k) (c' i k)⟩
    · rw [entrywiseScaledDerivative_add, a, a']; noncomm_ring
    · rw [Matrix.map_add _ (map_add _), b, b']; rfl
  algebraMap_mem' c := by
    refine ⟨scalar n (C c), ?_, ?_, fun i k => ?_⟩
    · rw [entrywiseScaledDerivative_scalar, (scalar_commute _ (fun _ => Commute.all _ _) B).eq]; simp
    · refine Matrix.ext fun i k => ?_
      by_cases h : i = k <;> simp [algebraMap_matrix_apply, h]
    · by_cases h : i = k
      · simpa [algebraMap_matrix_apply, h] using convergesAbsolutelyTo_C t c
      · simpa [algebraMap_matrix_apply, h] using convergesAbsolutelyTo_C t 0

omit [CompleteSpace K] [CharZero K] in
theorem coeff_mul_of_lower_coeff_eq_zero₂ (u x : K⟦X⟧) (k : ℕ) (h : ∀ j < k, x.coeff j = 0) : (u * x).coeff k = constantCoeff u * x.coeff k := by
  rw [coeff_mul, Finset.sum_eq_single (0, k)]
  · simp
  · intro q hq ne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [h q.2, mul_zero]
    by_contra c
    exact ne (Prod.ext (by simp only; omega) (by simp only; omega))
  · simp

omit [CompleteSpace K] in
theorem eq_zero_of_scaledDerivative_eq_commutator {L : K⟦X⟧} {B Y : Matrix n n K⟦X⟧} (l0 : L.coeff 0 = 0) (l1 : L.coeff 1 = 1) (b : B.map constantCoeff = 1)
    (h : entrywiseScaledDerivative L Y = B * Y - Y * B) (h0 : Y.map constantCoeff = 0) : Y = 0 := by
  obtain ⟨U, rfl⟩ : X ∣ L := X_dvd_iff.mpr (by simpa using l0)
  have u : constantCoeff U = 1 := by simpa [coeff_succ_X_mul 0 U] using l1
  have e : ∀ (x : K⟦X⟧) j, (X * derivative (R := K) x).coeff j = x.coeff j * j := fun x j => by
    cases j with
    | zero => simp
    | succ j => rw [coeff_succ_X_mul, coeff_derivative]; simp
  have b' : ∀ i k, constantCoeff (B i k) = (1 : Matrix n n K) i k := fun i k => congrFun₂ b i k
  have : ∀ m i k, (Y i k).coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i k
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using congrFun₂ h0 i k
      have q := congrArg (coeff m) (congrFun₂ h i k)
      have r : ∀ u i k, (u * Y i k).coeff m = constantCoeff u * (Y i k).coeff m := fun u i k => coeff_mul_of_lower_coeff_eq_zero₂ u _ m fun j hj => ih j hj i k
      have r' : ∀ u i k, (Y i k * u).coeff m = constantCoeff u * (Y i k).coeff m := fun u i k => by rw [mul_comm, r]
      rw [entrywiseScaledDerivative, map_apply, mul_comm X U, mul_assoc, coeff_mul_of_lower_coeff_eq_zero₂ _ _ m fun j hj => by rw [e, ih j hj, zero_mul], u, e] at q
      simp only [Matrix.sub_apply, mul_apply, map_sub, map_sum, r, r', b', one_apply] at q
      simpa [hm.ne'] using q
  exact Matrix.ext fun i k => PowerSeries.ext fun m => by simpa using this m i k

theorem flatSectionValuePairs_eq_zero_of_fst {L : K⟦X⟧} {B : Matrix n n K⟦X⟧} {t : K} (l0 : L.coeff 0 = 0) (l1 : L.coeff 1 = 1) (b : B.map constantCoeff = 1)
    {P : Matrix n n K × Matrix n n K} (h : P ∈ flatSectionValuePairs L B t) (h0 : P.1 = 0) : P = 0 := by
  obtain ⟨Y, a, c, d⟩ := h
  obtain rfl := eq_zero_of_scaledDerivative_eq_commutator l0 l1 b a (c.trans h0)
  refine Prod.ext h0 (Matrix.ext fun i k => (d i k).2.unique ?_)
  simp

theorem exists_add_scalar_mem_flatSectionValuePairs [Nonempty n] {L s : K⟦X⟧} {B Y : Matrix n n K⟦X⟧} {t : K} {M : Matrix n n K} (h : entrywiseScaledDerivative L Y - (B * Y - Y * B) = scalar n s)
    (c : ∀ i k, convergesAbsolutelyTo t (Y i k) (M i k)) : ∃ a : K, (Y.map constantCoeff, M + scalar n a) ∈ flatSectionValuePairs L B t := by
  set N : K := -(Fintype.card n : K)⁻¹ with hN
  have ne : (Fintype.card n : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have q : L * derivative (R := K) Y.trace = C (Fintype.card n : K) * s := by
    have := congrArg trace h
    rw [trace_sub, trace_sub, trace_mul_comm B, sub_self, sub_zero] at this
    simpa [entrywiseScaledDerivative, trace, Finset.mul_sum] using this
  refine ⟨N * M.trace + -(N * constantCoeff Y.trace), Y + scalar n (C N * Y.trace + C (-(N * constantCoeff Y.trace))), ?_, ?_, fun i k => ?_⟩
  · have e : L * derivative (R := K) (C N * Y.trace + C (-(N * constantCoeff Y.trace))) = -s := by
      rw [map_add, derivative_C, add_zero, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, mul_left_comm, q, ← mul_assoc,
        ← map_mul, hN, neg_mul, inv_mul_cancel₀ ne]
      simp
    rw [entrywiseScaledDerivative_add, entrywiseScaledDerivative_scalar, e, mul_add, add_mul, (scalar_commute _ (fun _ => Commute.all _ _) B).eq, map_neg, ← h]
    abel
  · refine Matrix.ext fun i k => ?_
    by_cases h : i = k <;> simp [h]
  · refine convergesAbsolutelyTo_add (c i k) ?_
    by_cases h : i = k
    · subst h
      simp only [scalar_apply, diagonal_apply_eq]
      exact convergesAbsolutelyTo_add (convergesAbsolutelyTo_mul (convergesAbsolutelyTo_C t N) (convergesAbsolutelyTo_sum _ fun j => c j j)) (convergesAbsolutelyTo_C _ _)
    · simpa [h] using convergesAbsolutelyTo_C t 0
end

theorem exists_mem_subalgebra_snd_eq {K n : Type} [Field K] [Fintype n] [DecidableEq n] [Nonempty n] (G : Subalgebra K (Matrix n n K × Matrix n n K))
    (h : ∀ P ∈ G, P.1 = 0 → P = 0) (s : G.map (AlgHom.fst K _ _) = ⊤) (M : Matrix n n K) : ∃ P ∈ G, P.2 = M := by
  let f := (AlgHom.fst K (Matrix n n K) (Matrix n n K)).comp G.val
  have b : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun P e => Subtype.ext (h P.1 P.2 e), fun Y => ?_⟩
    obtain ⟨P, a, e⟩ : Y ∈ G.map (AlgHom.fst K _ _) := s ▸ Algebra.mem_top
    exact ⟨⟨P, a⟩, e⟩
  let Φ := ((AlgHom.snd K (Matrix n n K) (Matrix n n K)).comp G.val).comp (AlgEquiv.ofBijective f b).symm.toAlgHom
  obtain ⟨Y, e⟩ := (LinearMap.injective_iff_surjective (f := Φ.toLinearMap)).mp Φ.toRingHom.injective M
  exact ⟨_, ((AlgEquiv.ofBijective f b).symm Y).2, e⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
