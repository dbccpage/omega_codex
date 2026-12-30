import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.SingleCluster
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.NewtonIdempotentLifting

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

theorem commute_aeval_of_commute₃ {S U : B →L[K] B} (h : Commute S U) (p : K[X]) :
    Commute S (aeval U p) := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ (fun i _ => (h.pow_right i).smul_right _)

def isInBicommutant (U e0 S : B →L[K] B) : Prop :=
  Commute S U ∧ Commute S e0 ∧ ∀ S' : B →L[K] B, Commute S' U → Commute S' e0 → Commute S S'

section G

variable {U e0 : B →L[K] B}

theorem isInBicommutant_comm {S S' : B →L[K] B} (h : isInBicommutant U e0 S) (h' : isInBicommutant U e0 S') :
    Commute S S' := h.2.2 S' h'.1 h'.2.1

theorem isInBicommutant_U (hUe0 : Commute U e0) : isInBicommutant U e0 U :=
  ⟨Commute.refl U, hUe0, fun _ h _ => h.symm⟩

theorem isInBicommutant_e0 (hUe0 : Commute U e0) : isInBicommutant U e0 e0 :=
  ⟨hUe0.symm, Commute.refl e0, fun _ _ h => h.symm⟩

theorem isInBicommutant_alg (a : K) : isInBicommutant U e0 (algebraMap K (B →L[K] B) a) :=
  ⟨Algebra.commutes a U, Algebra.commutes a e0, fun S' _ _ => Algebra.commutes a S'⟩

theorem isInBicommutant_one : isInBicommutant U e0 (1 : B →L[K] B) :=
  ⟨Commute.one_left U, Commute.one_left e0, fun S' _ _ => Commute.one_left S'⟩

theorem isInBicommutant_mul {S S' : B →L[K] B} (h : isInBicommutant U e0 S) (h' : isInBicommutant U e0 S') :
    isInBicommutant U e0 (S * S') :=
  ⟨h.1.mul_left h'.1, h.2.1.mul_left h'.2.1,
    fun T h1 h2 => (h.2.2 T h1 h2).mul_left (h'.2.2 T h1 h2)⟩

theorem isInBicommutant_add {S S' : B →L[K] B} (h : isInBicommutant U e0 S) (h' : isInBicommutant U e0 S') :
    isInBicommutant U e0 (S + S') :=
  ⟨h.1.add_left h'.1, h.2.1.add_left h'.2.1,
    fun T h1 h2 => (h.2.2 T h1 h2).add_left (h'.2.2 T h1 h2)⟩

theorem isInBicommutant_sub {S S' : B →L[K] B} (h : isInBicommutant U e0 S) (h' : isInBicommutant U e0 S') :
    isInBicommutant U e0 (S - S') :=
  ⟨h.1.sub_left h'.1, h.2.1.sub_left h'.2.1,
    fun T h1 h2 => (h.2.2 T h1 h2).sub_left (h'.2.2 T h1 h2)⟩

theorem isInBicommutant_neg {S : B →L[K] B} (h : isInBicommutant U e0 S) : isInBicommutant U e0 (-S) :=
  ⟨h.1.neg_left, h.2.1.neg_left, fun T h1 h2 => (h.2.2 T h1 h2).neg_left⟩

theorem isInBicommutant_smul {S : B →L[K] B} (c : K) (h : isInBicommutant U e0 S) : isInBicommutant U e0 (c • S) :=
  ⟨h.1.smul_left c, h.2.1.smul_left c, fun T h1 h2 => (h.2.2 T h1 h2).smul_left c⟩

theorem isInBicommutant_pow {S : B →L[K] B} (h : isInBicommutant U e0 S) (n : ℕ) : isInBicommutant U e0 (S ^ n) :=
  ⟨h.1.pow_left n, h.2.1.pow_left n, fun T h1 h2 => (h.2.2 T h1 h2).pow_left n⟩

theorem isInBicommutant_aeval {S : B →L[K] B} (h : isInBicommutant U e0 S) (p : K[X]) :
    isInBicommutant U e0 (aeval S p) :=
  ⟨(commute_aeval_of_commute₃ h.1.symm p).symm, (commute_aeval_of_commute₃ h.2.1.symm p).symm,
    fun T h1 h2 => (commute_aeval_of_commute₃ (h.2.2 T h1 h2).symm p).symm⟩

theorem isInBicommutant_of {F E Y : B →L[K] B} (hF : isInBicommutant U e0 F)
    (hE : isInBicommutant U e0 E) (hY : ∀ S : B →L[K] B, Commute S F → Commute S E → Commute S Y) :
    isInBicommutant U e0 Y :=
  ⟨(hY U hF.1.symm hE.1.symm).symm, (hY e0 hF.2.1.symm hE.2.1.symm).symm,
    fun T h1 h2 => (hY T (hF.2.2 T h1 h2).symm (hE.2.2 T h1 h2).symm).symm⟩

end G

theorem isInBicommutant_sub' {U e0 : B →L[K] B} (hUe0 : Commute U e0) (a : K) :
    isInBicommutant U e0 (subScalarContinuousLinearMap U a) :=
  isInBicommutant_sub (isInBicommutant_U hUe0) (isInBicommutant_alg a)

theorem aeval_subScalar_comp_X_add_C (U : B →L[K] B) (a : K) (p : K[X]) :
    aeval (subScalarContinuousLinearMap U a) (p.comp (X + C a)) = aeval U p := by
  rw [aeval_comp, map_add, aeval_X, aeval_C, subScalarContinuousLinearMap, sub_add_cancel]

theorem mul_idem_pow {T e : B →L[K] B} (he : IsIdempotentElem e) (h : Commute T e)
    (n : ℕ) : (T * e) ^ (n + 1) = T ^ (n + 1) * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ T (n + 1)]
    simp only [mul_assoc]
    rw [← mul_assoc e T e, ← h.eq, mul_assoc, he.eq]

theorem hasPowerGrowthLe_pow {T : B →L[K] B} {s : ℝ} (h : hasPowerGrowthLe T s) (k : ℕ) :
    hasPowerGrowthLe (T ^ k) (s ^ k) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n => by rw [← pow_mul, ← pow_mul]; exact hC _⟩

theorem exists_norm_pow_mul_idempotent_le {T e0 : B →L[K] B} (he0 : IsIdempotentElem e0) (hT : Commute T e0) {μ : ℝ}
    (h : hasPowerGrowthLe (T * e0) μ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖T ^ n * e0‖ ≤ D * μ ^ n := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := hC 0
    rw [pow_zero, pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  refine ⟨C * ‖e0‖, mul_nonneg hC0 (norm_nonneg _), fun n => ?_⟩
  have hn : T ^ n * e0 = (T * e0) ^ n * e0 := by
    cases n with
    | zero => simp
    | succ n => rw [mul_idem_pow he0 hT, mul_assoc, he0.eq]
  rw [hn]
  calc ‖(T * e0) ^ n * e0‖ ≤ ‖(T * e0) ^ n‖ * ‖e0‖ := norm_mul_le _ _
    _ ≤ C * μ ^ n * ‖e0‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
    _ = C * ‖e0‖ * μ ^ n := by ring

def weightedCoeffBound {K : Type*} [NormedField K] (p : K[X]) (A μ : ℝ) : Prop :=
  ∀ i : ℕ, ‖p.coeff i‖ * μ ^ i ≤ A

section wb

variable {L : Type*} [NormedField L]

theorem weightedCoeffBound_nonneg {p : L[X]} {A μ : ℝ} (hμ : 0 ≤ μ) (h : weightedCoeffBound p A μ) : 0 ≤ A :=
  (mul_nonneg (norm_nonneg _) (pow_nonneg hμ 0)).trans (h 0)

theorem weightedCoeffBound_mono {p : L[X]} {A A' μ : ℝ} (h : weightedCoeffBound p A μ) (hA : A ≤ A') :
    weightedCoeffBound p A' μ := fun i => (h i).trans hA

theorem weightedCoeffBound_one {μ : ℝ} : weightedCoeffBound (1 : L[X]) 1 μ := by
  intro i
  rcases i with _ | i <;> simp [coeff_one]

theorem weightedCoeffBound_X {μ : ℝ} (hμ : 0 ≤ μ) : weightedCoeffBound (X : L[X]) μ μ := by
  intro i
  rcases i with _ | _ | i <;> simp [coeff_X, hμ]

theorem weightedCoeffBound_X_add_C {μ : ℝ} (hμ : 0 ≤ μ) {b : L} (hb : ‖b‖ ≤ μ) :
    weightedCoeffBound (X + C b) μ μ := by
  intro i
  rcases i with _ | _ | i
  · simpa using hb
  · simp
  · simp [coeff_X, hμ]

theorem weightedCoeffBound_C_mul {p : L[X]} {A μ : ℝ} (c : L) (h : weightedCoeffBound p A μ) :
    weightedCoeffBound (C c * p) (‖c‖ * A) μ := by
  intro i
  rw [coeff_C_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem weightedCoeffBound_neg {p : L[X]} {A μ : ℝ} (h : weightedCoeffBound p A μ) : weightedCoeffBound (-p) A μ := by
  intro i
  rw [coeff_neg, norm_neg]
  exact h i

variable [IsUltrametricDist L]

theorem weightedCoeffBound_mul {p q : L[X]} {A A' μ : ℝ} (hμ : 0 ≤ μ) (hp : weightedCoeffBound p A μ)
    (hq : weightedCoeffBound q A' μ) : weightedCoeffBound (p * q) (A * A') μ := by
  intro n
  rw [coeff_mul]
  have hA : 0 ≤ A := weightedCoeffBound_nonneg hμ hp
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, n), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal n).Nonempty) (fun x => p.coeff x.1 * q.coeff x.2)
  have hxn : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, p.coeff x.1 * q.coeff x.2‖ * μ ^ n
      ≤ ‖p.coeff x.1 * q.coeff x.2‖ * μ ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg hμ _)
    _ = (‖p.coeff x.1‖ * μ ^ x.1) * (‖q.coeff x.2‖ * μ ^ x.2) := by
        rw [norm_mul, ← hxn, pow_add]; ring
    _ ≤ A * A' := mul_le_mul (hp _) (hq _) (mul_nonneg (norm_nonneg _) (pow_nonneg hμ _)) hA

theorem weightedCoeffBound_pow {p : L[X]} {A μ : ℝ} (hμ : 0 ≤ μ) (hp : weightedCoeffBound p A μ) (n : ℕ) :
    weightedCoeffBound (p ^ n) (A ^ n) μ := by
  induction n with
  | zero => simpa using (weightedCoeffBound_one (L := L) (μ := μ))
  | succ n ih => rw [pow_succ, pow_succ]; exact weightedCoeffBound_mul hμ ih hp

theorem weightedCoeffBound_prod {A μ : ℝ} (hμ : 0 ≤ μ) (s : Multiset L[X])
    (h : ∀ p ∈ s, weightedCoeffBound p A μ) : weightedCoeffBound s.prod (A ^ Multiset.card s) μ := by
  induction s using Multiset.induction_on with
  | empty => simpa using (weightedCoeffBound_one (L := L) (μ := μ))
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact weightedCoeffBound_mul hμ (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

end wb

theorem gr_poly [IsUltrametricDist K] [IsUltrametricDist B] {T e0 : B →L[K] B}
    (he0 : IsIdempotentElem e0) (hT : Commute T e0) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (h : hasPowerGrowthLe (T * e0) μ) {p : K[X]} (hp : weightedCoeffBound p θ μ) : hasPowerGrowthLe (aeval T p * e0) θ := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_pow_mul_idempotent_le he0 hT h
  have hθ : 0 ≤ θ := weightedCoeffBound_nonneg hμ hp
  have key : ∀ (q : K[X]) (A : ℝ), 0 ≤ A → weightedCoeffBound q A μ → ‖aeval T q * e0‖ ≤ A * D := by
    intro q A hA hq
    rw [aeval_eq_sum_range, Finset.sum_mul]
    apply opNorm_sum_le_of_forall_le _ _ (mul_nonneg hA hD0)
    intro i _
    rw [smul_mul_assoc, norm_smul]
    calc ‖q.coeff i‖ * ‖T ^ i * e0‖ ≤ ‖q.coeff i‖ * (D * μ ^ i) :=
          mul_le_mul_of_nonneg_left (hD i) (norm_nonneg _)
      _ = (‖q.coeff i‖ * μ ^ i) * D := by ring
      _ ≤ A * D := mul_le_mul_of_nonneg_right (hq i) hD0
  have hc : Commute (aeval T p) e0 := (commute_aeval_of_commute₃ hT.symm p).symm
  refine ⟨max 1 D, fun n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := K) (E := B)).trans (le_max_left _ _)
  | succ n =>
    rw [mul_idem_pow he0 hc, ← map_pow]
    calc ‖aeval T (p ^ (n + 1)) * e0‖ ≤ θ ^ (n + 1) * D :=
          key _ _ (pow_nonneg hθ _) (weightedCoeffBound_pow hμ hp _)
      _ ≤ max 1 D * θ ^ (n + 1) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ _)

theorem hasPowerGrowthLe_mul_mul_idempotent [IsUltrametricDist B] {A Bo e : B →L[K] B} (he : IsIdempotentElem e) (hA : Commute A e)
    (hB : Commute Bo e) (hAB : Commute A Bo) {s t : ℝ} (h1 : hasPowerGrowthLe (A * e) s)
    (h2 : hasPowerGrowthLe (Bo * e) t) (hs : 0 ≤ s) (ht : 0 ≤ t) : hasPowerGrowthLe (A * Bo * e) (s * t) := by
  have h : A * Bo * e = (A * e) * (Bo * e) := by
    rw [mul_assoc A e, ← mul_assoc e Bo e, ← hB.eq, mul_assoc Bo e e, he.eq, ← mul_assoc]
  rw [h]
  exact hasPowerGrowthLe_mul ((hAB.mul_right hA).mul_left (hB.symm.mul_right (Commute.refl e))) h1 h2 hs ht

theorem gr_restrict {X e0 e : B →L[K] B} (he : IsIdempotentElem e)
    (he0 : IsIdempotentElem e0) (he0e : e0 * e = e) (hX : Commute X e0) (hXe : Commute X e)
    {s : ℝ} (hs : 0 ≤ s) (h : hasPowerGrowthLe (X * e0) s) : hasPowerGrowthLe (X * e) s := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max 1 (C * ‖e‖), fun n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := K) (E := B)).trans (le_max_left _ _)
  | succ n =>
    have hn : (X * e) ^ (n + 1) = (X * e0) ^ (n + 1) * e := by
      rw [mul_idem_pow he hXe, mul_idem_pow he0 hX, mul_assoc, he0e]
    rw [hn]
    calc ‖(X * e0) ^ (n + 1) * e‖ ≤ ‖(X * e0) ^ (n + 1)‖ * ‖e‖ := norm_mul_le _ _
      _ ≤ C * s ^ (n + 1) * ‖e‖ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
      _ = C * ‖e‖ * s ^ (n + 1) := by ring
      _ ≤ max 1 (C * ‖e‖) * s ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hs _)

end

end AbsoluteGrothendieck
