import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PolynomialLength

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S

structure isSizeFunction {S : Type} [CommRing S] (N : S → ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  add : ∀ x y, N (x + y) ≤ N x + N y
  mul : ∀ x y, N (x * y) ≤ N x * N y
  int : ∀ k : ℤ, N (k : S) ≤ |(k : ℝ)|

def sizeL1Norm {V S : Type} [CommRing S] (N : S → ℝ) (F : MvPolynomial V S) : ℝ :=
  ∑ α ∈ F.support, N (F.coeff α)

lemma sizeL1Norm_eq_sum_of_support_subset {V S : Type} [CommRing S] {N : S → ℝ} (h0 : N 0 = 0) (F : MvPolynomial V S)
    (T : Finset (V →₀ ℕ)) (hT : F.support ⊆ T) : sizeL1Norm N F = ∑ α ∈ T, N (F.coeff α) := by
  unfold sizeL1Norm
  refine Finset.sum_subset hT fun μ _ hμ => ?_
  rw [mem_support_iff, not_not] at hμ
  rw [hμ, h0]

lemma sizeL1Norm_monomial {V S : Type} [CommRing S] {N : S → ℝ} (h0 : N 0 = 0) (m : V →₀ ℕ) (c : S) :
    sizeL1Norm N (monomial m c) = N c := by
  classical
  rw [sizeL1Norm_eq_sum_of_support_subset h0 _ {m} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma sizeL1Norm_C {V S : Type} [CommRing S] {N : S → ℝ} (h0 : N 0 = 0) (c : S) :
    sizeL1Norm N (C c : MvPolynomial V S) = N c := by
  rw [C_apply, sizeL1Norm_monomial h0]

lemma sizeL1Norm_X {V S : Type} [CommRing S] {N : S → ℝ} (h0 : N 0 = 0) (u : V) :
    sizeL1Norm N (X u : MvPolynomial V S) = N 1 := by
  rw [X, sizeL1Norm_monomial h0]

lemma isSizeFunction_sum_le {ι S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (s : Finset ι) (f : ι → S) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
  Finset.le_sum_of_subadditive N h.zero.le h.add s f

lemma isSizeFunction_one_le {S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) : N 1 ≤ 1 := by
  simpa using h.int 1

lemma isSizeFunction_prod_le {ι S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (s : Finset ι) (f : ι → S) :
    N (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N (f i) := by
  classical
  refine Finset.induction_on s (by simpa using isSizeFunction_one_le h) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (h.mul _ _).trans (mul_le_mul_of_nonneg_left ih (h.nn _))

lemma isSizeFunction_pow_le {S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (x : S) (n : ℕ) :
    N (x ^ n) ≤ N x ^ n := by
  induction n with
  | zero => simpa using isSizeFunction_one_le h
  | succ n ih => rw [pow_succ, pow_succ]; exact (h.mul _ _).trans (mul_le_mul_of_nonneg_right ih (h.nn _))

lemma sizeL1Norm_add_le {V S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (F G : MvPolynomial V S) :
    sizeL1Norm N (F + G) ≤ sizeL1Norm N F + sizeL1Norm N G := by
  classical
  have hs : (F + G).support ⊆ F.support ∪ G.support := support_add
  rw [sizeL1Norm_eq_sum_of_support_subset h.zero _ _ hs, sizeL1Norm_eq_sum_of_support_subset h.zero F _ Finset.subset_union_left,
    sizeL1Norm_eq_sum_of_support_subset h.zero G _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [MvPolynomial.coeff_add]; exact h.add _ _

lemma sizeL1Norm_sum_le {V S ι : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (s : Finset ι)
    (f : ι → MvPolynomial V S) : sizeL1Norm N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sizeL1Norm N (f i) :=
  Finset.le_sum_of_subadditive (sizeL1Norm N) (by simp [sizeL1Norm]) (sizeL1Norm_add_le h) s f

lemma isSizeFunction_sizeL1Norm {V S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) :
    isSizeFunction (sizeL1Norm (V := V) N) where
  nn F := Finset.sum_nonneg fun _ _ => h.nn _
  zero := by simp [sizeL1Norm]
  add := sizeL1Norm_add_le h
  mul F G := by
    classical
    conv_lhs => rw [F.as_sum, G.as_sum, Finset.sum_mul_sum]
    refine (sizeL1Norm_sum_le h _ _).trans ?_
    unfold sizeL1Norm
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun a _ => (sizeL1Norm_sum_le h _ _).trans ?_
    refine Finset.sum_le_sum fun b _ => ?_
    rw [monomial_mul, sizeL1Norm_monomial h.zero]
    exact h.mul _ _
  int k := by
    rw [← map_intCast (C : S →+* MvPolynomial V S) k, sizeL1Norm_C h.zero]
    exact h.int k

lemma coeff_le_sizeL1Norm {V S : Type} [CommRing S] {N : S → ℝ} (h : isSizeFunction N) (F : MvPolynomial V S)
    (α : V →₀ ℕ) : N (F.coeff α) ≤ sizeL1Norm N F := by
  by_cases hα : α ∈ F.support
  · exact Finset.single_le_sum (f := fun α => N (F.coeff α)) (fun _ _ => h.nn _) hα
  · rw [mem_support_iff, not_not] at hα
    rw [hα, h.zero]
    exact (isSizeFunction_sizeL1Norm h).nn F

lemma aeval_int_eq_sum_support {S I : Type} [CommRing S] {_ : Algebra ℤ S} (x : I → S) (F : MvPolynomial I ℤ) :
    aeval x F = ∑ m ∈ F.support, ((F.coeff m : ℤ) : S) * ∏ i ∈ m.support, x i ^ m i := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, eq_intCast (algebraMap ℤ S)]
  rfl

lemma isSizeFunction_aeval_le_length_mul_pow {S I : Type} [CommRing S] {_ : Algebra ℤ S} {N : S → ℝ} (h : isSizeFunction N) (x : I → S)
    (F : MvPolynomial I ℤ) (B : ℝ) (T : ℕ) (hB : 1 ≤ B) (hx : ∀ i, N (x i) ≤ B)
    (hT : F.totalDegree ≤ T) : N (aeval x F) ≤ (mvPolynomialLength F : ℝ) * B ^ T := by
  rw [aeval_int_eq_sum_support]
  refine (isSizeFunction_sum_le h _ _).trans ?_
  unfold mvPolynomialLength
  simp only [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => (h.mul _ _).trans ?_
  refine mul_le_mul (h.int _) ?_ (h.nn _) (abs_nonneg _)
  refine (isSizeFunction_prod_le h _ _).trans ?_
  calc ∏ i ∈ m.support, N (x i ^ m i) ≤ ∏ i ∈ m.support, B ^ m i :=
        Finset.prod_le_prod₀ (fun _ _ => h.nn _) fun i _ =>
          (isSizeFunction_pow_le h _ _).trans (pow_le_pow_left₀ (h.nn _) (hx i) _)
    _ = B ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ T := pow_le_pow_right₀ hB ((le_totalDegree hm).trans hT)

structure isUltrametricSizeFamily {S : Type} [CommRing S] (P : ℝ → S → Prop) : Prop where
  zero : ∀ δ, 0 ≤ δ → P δ 0
  add : ∀ {δ x y}, P δ x → P δ y → P δ (x + y)
  neg : ∀ {δ x}, P δ x → P δ (-x)
  mul : ∀ {δ δ' x y}, 0 ≤ δ → 0 ≤ δ' → P δ x → P δ' y → P (δ * δ') (x * y)
  mono : ∀ {δ δ' x}, δ ≤ δ' → P δ x → P δ' x
  int : ∀ k : ℤ, P 1 (k : S)

lemma isUltrametricSizeFamily_sub {S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {δ : ℝ} {x y : S}
    (hx : P δ x) (hy : P δ y) : P δ (x - y) := by
  rw [sub_eq_add_neg]; exact h.add hx (h.neg hy)

lemma isUltrametricSizeFamily_sum {S ι : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset ι) (f : ι → S) (hf : ∀ i ∈ s, P δ (f i)) : P δ (∑ i ∈ s, f i) :=
  Finset.sum_induction f (P δ) (fun _ _ => h.add) (h.zero δ hδ) hf

lemma isUltrametricSizeFamily_one {S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) : P 1 1 := by
  simpa using h.int 1

def coefficientsSatisfySize {V S : Type} [CommRing S] (P : ℝ → S → Prop) (δ : ℝ) (F : MvPolynomial V S) : Prop :=
  ∀ α, P δ (F.coeff α)

lemma isUltrametricSizeFamily_coefficientsSatisfySize {V S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) :
    isUltrametricSizeFamily (coefficientsSatisfySize (V := V) P) where
  zero δ hδ α := by simpa using h.zero δ hδ
  add hx hy α := by rw [MvPolynomial.coeff_add]; exact h.add (hx α) (hy α)
  neg hx α := by rw [coeff_neg]; exact h.neg (hx α)
  mul hδ hδ' hx hy α := by
    classical
    rw [coeff_mul]
    exact isUltrametricSizeFamily_sum h (mul_nonneg hδ hδ') _ _ fun z _ => h.mul hδ hδ' (hx _) (hy _)
  mono hle hx α := h.mono hle (hx α)
  int k α := by
    classical
    rw [← map_intCast (C : S →+* MvPolynomial V S) k, coeff_C]
    split_ifs
    · exact h.int k
    · exact h.zero 1 zero_le_one

lemma coefficientsSatisfySize_C {V S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {δ : ℝ} (hδ : 0 ≤ δ)
    {x : S} (hx : P δ x) : coefficientsSatisfySize P δ (C x : MvPolynomial V S) := fun α => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact h.zero δ hδ

lemma coefficientsSatisfySize_X {V S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) (u : V) :
    coefficientsSatisfySize P 1 (X u : MvPolynomial V S) := fun α => by
  classical
  rw [coeff_X']
  split_ifs
  · exact isUltrametricSizeFamily_one h
  · exact h.zero 1 zero_le_one

lemma isUltrametricSizeFamily_pow_sub_pow {S : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) {y y' : S} (hy : P B y) (hy' : P B y') (hd : P δ (y - y')) (n : ℕ) :
    P (B ^ n) (y ^ n) ∧ P (B ^ n) (y' ^ n) ∧ P (δ * B ^ n) (y ^ n - y' ^ n) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction n with
  | zero => simpa using ⟨isUltrametricSizeFamily_one h, h.zero δ hδ⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp : 0 ≤ B ^ n := pow_nonneg hB0 n
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, pow_succ]; exact h.mul hp hB0 h1 hy
    · rw [pow_succ, pow_succ]; exact h.mul hp hB0 h2 hy'
    · have e : y ^ (n + 1) - y' ^ (n + 1) = (y ^ n - y' ^ n) * y + y' ^ n * (y - y') := by ring
      rw [e]
      refine h.add (h.mono (le_of_eq (by ring)) (h.mul (mul_nonneg hδ hp) hB0 h3 hy)) ?_
      refine h.mono ?_ (h.mul hp hδ h2 hd)
      rw [pow_succ]
      nlinarith [mul_nonneg hδ hp]

lemma isUltrametricSizeFamily_prod_sub_prod {S I : Type} [CommRing S] {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) {y y' : I → S} (hy : ∀ i, P B (y i)) (hy' : ∀ i, P B (y' i))
    (hd : ∀ i, P δ (y i - y' i)) (e : I → ℕ) (s : Finset I) :
    P (B ^ ∑ i ∈ s, e i) (∏ i ∈ s, y i ^ e i) ∧ P (B ^ ∑ i ∈ s, e i) (∏ i ∈ s, y' i ^ e i) ∧
      P (δ * B ^ ∑ i ∈ s, e i) (∏ i ∈ s, y i ^ e i - ∏ i ∈ s, y' i ^ e i) := by
  classical
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine Finset.induction_on s (by simpa using ⟨isUltrametricSizeFamily_one h, h.zero δ hδ⟩) ?_
  intro a s ha ih
  obtain ⟨h1, h2, h3⟩ := ih
  obtain ⟨g1, g2, g3⟩ := isUltrametricSizeFamily_pow_sub_pow h hB hδ (hy a) (hy' a) (hd a) (e a)
  rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
  have hp : 0 ≤ B ^ e a := pow_nonneg hB0 _
  have hq : 0 ≤ B ^ ∑ i ∈ s, e i := pow_nonneg hB0 _
  refine ⟨h.mul hp hq g1 h1, h.mul hp hq g2 h2, ?_⟩
  have ee : y a ^ e a * ∏ i ∈ s, y i ^ e i - y' a ^ e a * ∏ i ∈ s, y' i ^ e i =
      (y a ^ e a - y' a ^ e a) * ∏ i ∈ s, y i ^ e i + y' a ^ e a * (∏ i ∈ s, y i ^ e i - ∏ i ∈ s, y' i ^ e i) := by ring
  rw [ee]
  refine h.add (h.mono (le_of_eq (by ring)) (h.mul (mul_nonneg hδ hp) hq g3 h1)) ?_
  exact h.mono (le_of_eq (by ring)) (h.mul hp (mul_nonneg hδ hq) g2 h3)

lemma isUltrametricSizeFamily_aeval_sub_aeval {S I : Type} [CommRing S] {_ : Algebra ℤ S} {P : ℝ → S → Prop} (h : isUltrametricSizeFamily P) {B δ : ℝ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) {x x' : I → S} (hx : ∀ i, P B (x i)) (hx' : ∀ i, P B (x' i))
    (hd : ∀ i, P δ (x i - x' i)) (F : MvPolynomial I ℤ) (T : ℕ) (hT : F.totalDegree ≤ T) :
    P (δ * B ^ T) (aeval x F - aeval x' F) := by
  rw [aeval_int_eq_sum_support, aeval_int_eq_sum_support, ← Finset.sum_sub_distrib]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine isUltrametricSizeFamily_sum h (mul_nonneg hδ (pow_nonneg hB0 _)) _ _ fun m hm => ?_
  rw [← mul_sub]
  have := (isUltrametricSizeFamily_prod_sub_prod h hB hδ hx hx' hd m m.support).2.2
  refine h.mono ?_ (h.mul zero_le_one (mul_nonneg hδ (pow_nonneg hB0 _)) (h.int _) this)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB ((le_totalDegree hm).trans hT)) hδ

def seriesSmallBelow {P F : Type} [NormedField F] (o : P → ℕ) (δ : ℝ) (h : MvPowerSeries P F) : Prop :=
  ∀ β : P →₀ ℕ, (∀ i, β i < o i) → ‖MvPowerSeries.coeff β h‖ ≤ δ

lemma isUltrametricSizeFamily_seriesSmallBelow {P F : Type} [NormedField F] [IsUltrametricDist F] (o : P → ℕ) :
    isUltrametricSizeFamily (seriesSmallBelow (F := F) o) where
  zero δ hδ β _ := by simpa using hδ
  add hx hy β hβ := by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx β hβ) (hy β hβ))
  neg hx β hβ := by rw [map_neg, norm_neg]; exact hx β hβ
  mul hδ hδ' hx hy β hβ := by
    classical
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hδ hδ') fun z hz => ?_
    replace hz : z.1 + z.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    have h1 : ∀ i, z.1 i < o i := fun i => by
      have := congrArg (fun f => f i) hz
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      have := hβ i
      omega
    have h2 : ∀ i, z.2 i < o i := fun i => by
      have := congrArg (fun f => f i) hz
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      have := hβ i
      omega
    exact (norm_mul_le _ _).trans (mul_le_mul (hx _ h1) (hy _ h2) (norm_nonneg _) hδ)
  mono hle hx β hβ := (hx β hβ).trans hle
  int k β _ := by
    classical
    rw [← map_intCast (MvPowerSeries.C : F →+* MvPowerSeries P F) k, MvPowerSeries.coeff_C]
    split_ifs
    · exact IsUltrametricDist.norm_intCast_le_one F k
    · simp

end MumfordTateTateForms.LU.S
