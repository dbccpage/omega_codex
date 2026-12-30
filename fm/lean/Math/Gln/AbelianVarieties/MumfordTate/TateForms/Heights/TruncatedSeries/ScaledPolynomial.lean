import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.SizeFunction
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs

open MvPolynomial NumberField
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG

lemma ringHom_aeval_intAlgebra {V A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A} [Algebra ℤ B] (φ : A →+* B)
    (x : V → A) (g : MvPolynomial V ℤ) : φ (aeval x g) = aeval (fun u => φ (x u)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [eq_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]

lemma jet_eq_aeval_C_add_X {V S : Type} [CommRing S] [Algebra ℤ (MvPolynomial V S)] (w : V → S)
    (g : MvPolynomial V ℤ) : jt w g = aeval (fun u => C (w u) + X u) g := by
  unfold jt
  induction g using MvPolynomial.induction_on with
  | C a => simp [eq_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]

lemma map_jet_eq_jet_comp {V S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (w : V → S)
    (g : MvPolynomial V ℤ) : map φ (jt w g) = jt (fun u => φ (w u)) g := by
  unfold jt
  rw [ringHom_aeval_intAlgebra (map φ)]
  simp

lemma coeff_aeval_C_mul_X₃ {V R : Type} [CommRing R] (c : R) (F : MvPolynomial V R) (α : V →₀ ℕ) :
    (aeval (fun u => C c * X u) F).coeff α = c ^ α.degree * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F ?_ ?_
  · intro e r
    have h : aeval (fun u => C c * X u) (monomial e r) = monomial e (c ^ e.degree * r) := by
      rw [aeval_monomial, Finsupp.prod, monomial_eq, Finsupp.prod]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_eq, C_mul,
        map_pow, Finsupp.degree_apply]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with he
    · subst he; rfl
    · simp
  · intro p q hp hq
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]

lemma degree_le_totalDegree_of_mem_support {V R : Type} [CommSemiring R] {g : MvPolynomial V R} {e : V →₀ ℕ}
    (he : e ∈ g.support) : e.degree ≤ g.totalDegree := by
  rw [Finsupp.degree_apply]
  exact le_totalDegree he

def degreeScaledPolynomial {V : Type} (g : MvPolynomial V ℤ) (s : ℕ) (t : ℤ) : MvPolynomial V ℤ :=
  ∑ e ∈ g.support, monomial e (g.coeff e * t ^ (s - e.degree))

lemma pow_mul_aeval_eq_aeval_degreeScaledPolynomial {V R : Type} [CommRing R] [Algebra ℤ R] (g : MvPolynomial V ℤ) (s : ℕ) (hs : g.totalDegree ≤ s)
    (t : ℤ) (m : R) (hm : (t : R) * m = 1) (Y : V → R) :
    (t : R) ^ s * aeval (fun u => m * Y u) g = aeval Y (degreeScaledPolynomial g s t) := by
  rw [aeval_int_eq_sum_support, Finset.mul_sum, degreeScaledPolynomial, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [aeval_monomial, eq_intCast (algebraMap ℤ R), Finsupp.prod]
  have hd : e.degree ≤ s := (degree_le_totalDegree_of_mem_support he).trans hs
  have key : (t : R) ^ s * m ^ e.degree = (t : R) ^ (s - e.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add, mul_assoc, ← mul_pow, hm, one_pow, mul_one]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply]
  push_cast
  linear_combination ((g.coeff e : R) * ∏ i ∈ e.support, Y i ^ e i) * key

lemma totalDegree_degreeScaledPolynomial_le {V : Type} (g : MvPolynomial V ℤ) (s : ℕ) (t : ℤ) :
    (degreeScaledPolynomial g s t).totalDegree ≤ g.totalDegree :=
  totalDegree_finsetSum_le fun e he => (totalDegree_monomial_le _ _).trans (by
    have := degree_le_totalDegree_of_mem_support he
    rw [Finsupp.degree_apply] at this
    exact this)

lemma mvPolynomialLength_degreeScaledPolynomial_le {V : Type} (g : MvPolynomial V ℤ) (s : ℕ) (t : ℤ) (ht : 1 ≤ t.natAbs) :
    mvPolynomialLength (degreeScaledPolynomial g s t) ≤ mvPolynomialLength g * t.natAbs ^ s := by
  unfold degreeScaledPolynomial
  refine (mvPolynomialLength_sum_le _ _).trans ?_
  calc ∑ e ∈ g.support, mvPolynomialLength (monomial e (g.coeff e * t ^ (s - e.degree)))
      ≤ ∑ e ∈ g.support, (g.coeff e).natAbs * t.natAbs ^ s := Finset.sum_le_sum fun e _ => by
        rw [mvPolynomialLength_monomial, Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right ht (Nat.sub_le _ _))
    _ = mvPolynomialLength g * t.natAbs ^ s := by rw [mvPolynomialLength, Finset.sum_mul]

def weightedMonomialCount {P R : Type} [CommRing R] (Q : MvPolynomial P R) : ℝ := ∑ β ∈ Q.support, (2 : ℝ) ^ β.degree

lemma weightedMonomialCount_add_le {P R : Type} [CommRing R] (F G : MvPolynomial P R) :
    weightedMonomialCount (F + G) ≤ weightedMonomialCount F + weightedMonomialCount G := by
  classical
  unfold weightedMonomialCount
  calc ∑ β ∈ (F + G).support, (2 : ℝ) ^ β.degree ≤ ∑ β ∈ F.support ∪ G.support, (2 : ℝ) ^ β.degree :=
        Finset.sum_le_sum_of_subset_of_nonneg support_add fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ β ∈ F.support ∩ G.support, (2 : ℝ) ^ β.degree := Finset.sum_nonneg fun _ _ => by positivity
        linarith

lemma weightedMonomialCount_monomial_le {P R : Type} [CommRing R] (e : P →₀ ℕ) (c : R) :
    weightedMonomialCount (monomial e c) ≤ 2 ^ e.degree := by
  classical
  unfold weightedMonomialCount
  calc ∑ β ∈ (monomial e c).support, (2 : ℝ) ^ β.degree ≤ ∑ β ∈ {e}, (2 : ℝ) ^ β.degree :=
        Finset.sum_le_sum_of_subset_of_nonneg support_monomial_subset fun _ _ _ => by positivity
    _ = 2 ^ e.degree := Finset.sum_singleton _ _

lemma isSizeFunction_weightedMonomialCount {P R : Type} [CommRing R] : isSizeFunction (weightedMonomialCount (P := P) (R := R)) where
  nn F := Finset.sum_nonneg fun _ _ => by positivity
  zero := by simp [weightedMonomialCount]
  add := weightedMonomialCount_add_le
  mul F G := by
    classical
    have hs : ∀ (ι : Type) (s : Finset ι) (f : ι → MvPolynomial P R),
        weightedMonomialCount (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weightedMonomialCount (f i) := fun ι s f =>
      Finset.le_sum_of_subadditive _ (by simp [weightedMonomialCount]) weightedMonomialCount_add_le s f
    conv_lhs => rw [F.as_sum, G.as_sum, Finset.sum_mul_sum]
    refine (hs _ _ _).trans ?_
    unfold weightedMonomialCount
    rw [Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun a _ => (hs _ _ _).trans ?_
    refine Finset.sum_le_sum fun b _ => ?_
    rw [monomial_mul]
    refine (weightedMonomialCount_monomial_le _ _).trans (le_of_eq ?_)
    rw [map_add, pow_add]
  int k := by
    classical
    rw [← map_intCast (C : R →+* MvPolynomial P R) k, C_apply]
    by_cases hk : k = 0
    · subst hk; simp [weightedMonomialCount]
    · refine (weightedMonomialCount_monomial_le _ _).trans ?_
      have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      simpa using this

lemma card_support_le_weightedMonomialCount {P R : Type} [CommRing R] (Q : MvPolynomial P R) :
    (Q.support.card : ℝ) ≤ weightedMonomialCount Q := by
  unfold weightedMonomialCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact Finset.sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)

lemma two_pow_degree_le_weightedMonomialCount {P R : Type} [CommRing R] (Q : MvPolynomial P R) {β : P →₀ ℕ} (hβ : β ∈ Q.support) :
    (2 : ℝ) ^ β.degree ≤ weightedMonomialCount Q :=
  Finset.single_le_sum (f := fun β : P →₀ ℕ => (2 : ℝ) ^ β.degree) (fun _ _ => by positivity) hβ

lemma weightedMonomialCount_X_le {P R : Type} [CommRing R] (u : P) : weightedMonomialCount (X u : MvPolynomial P R) ≤ 2 := by
  rw [X]; refine (weightedMonomialCount_monomial_le _ _).trans ?_; simp

lemma weightedMonomialCount_C_le {P R : Type} [CommRing R] (c : R) : weightedMonomialCount (C c : MvPolynomial P R) ≤ 1 := by
  rw [C_apply]; refine (weightedMonomialCount_monomial_le _ _).trans ?_; simp

lemma isSizeFunction_complex_norm : isSizeFunction (fun x : ℂ => ‖x‖) where
  nn := norm_nonneg
  zero := norm_zero
  add := norm_add_le
  mul := norm_mul_le
  int k := (Complex.norm_intCast k).le

lemma coeff_coeToMvPowerSeries_comp_map {P K : Type} [Field K] {p : ℕ} [Fact p.Prime] (io : K →+* ℂ_[p])
    (Q : MvPolynomial P K) (β : P →₀ ℕ) :
    MvPowerSeries.coeff β ((coeToMvPowerSeries.ringHom.comp (map io)) Q) = io (Q.coeff β) := by
  simp [coeToMvPowerSeries.ringHom_apply, coeff_coe, coeff_map]

def exponentBox₂ {P : Type} [Fintype P] [DecidableEq P] (m : P → ℕ) : Finset (P →₀ ℕ) :=
  (Fintype.piFinset fun i => Finset.range (m i)).map Finsupp.equivFunOnFinite.symm.toEmbedding

lemma mem_exponentBox₂ {P : Type} [Fintype P] [DecidableEq P] (m : P → ℕ) (β : P →₀ ℕ) :
    β ∈ exponentBox₂ m ↔ ∀ i, β i < m i := by
  rw [exponentBox₂, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
  simp

lemma card_exponentBox_le₂ {P : Type} [Fintype P] [DecidableEq P] (m : P → ℕ) (k : ℕ) (hk : ∀ i, m i ≤ k) :
    (exponentBox₂ m).card ≤ k ^ Fintype.card P := by
  rw [exponentBox₂, Finset.card_map, Fintype.card_piFinset]
  simp only [Finset.card_range]
  calc ∏ i, m i ≤ ∏ _i : P, k := Finset.prod_le_prod fun i _ => hk i
    _ = k ^ Fintype.card P := by simp

lemma mvPolynomialLength_X {V : Type} (v : V) : mvPolynomialLength (X v : MvPolynomial V ℤ) = 1 := by
  rw [X, mvPolynomialLength_monomial]; rfl

lemma sized_sum_of_degree_le_of_card_mul_le {K P : Type} [Field K] [Fintype P] (θ : K) (S : Finset (P →₀ ℕ)) (k : ℤ)
    (F : (P →₀ ℕ) → Polynomial ℤ) (sh : (P →₀ ℕ) → (P →₀ ℕ)) (h Cd D t : ℕ)
    (hF : ∀ β ∈ S, (F β).natDegree ≤ Cd ∧ ∀ i, |(F β).coeff i| ≤ 2 ^ h)
    (hD : ∀ β ∈ S, (sh β).degree ≤ D) (ht : Cd + D ≤ t)
    (ht2 : S.card * (k.natAbs * ((Cd + 1) * 2 ^ h)) ≤ 2 ^ t) :
    Szd (P := P) θ t (∑ β ∈ S, C ((k : K) * Polynomial.aeval θ (F β)) * monomial (sh β) 1) := by
  classical
  have hFt : ∀ f : Polynomial ℤ, f.natDegree ≤ Cd → (∀ i, |f.coeff i| ≤ 2 ^ h) →
      mvPolynomialLength (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) f) ≤ (Cd + 1) * 2 ^ h ∧
        (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) f).totalDegree ≤ Cd := by
    intro f hd hc
    have e : Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) f =
        ∑ i ∈ Finset.range (f.natDegree + 1), monomial (Finsupp.single none i) (f.coeff i) := by
      simp only [Polynomial.aeval_eq_sum_range, X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one]
    rw [e]
    constructor
    · refine (mvPolynomialLength_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range (f.natDegree + 1), mvPolynomialLength (monomial (Finsupp.single none i) (f.coeff i))
          ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), 2 ^ h := Finset.sum_le_sum fun i _ => by
            rw [mvPolynomialLength_monomial]
            have := hc i
            rw [← Int.natCast_natAbs] at this
            exact_mod_cast this
        _ = (f.natDegree + 1) * 2 ^ h := by simp
        _ ≤ (Cd + 1) * 2 ^ h := Nat.mul_le_mul (by omega) le_rfl
    · refine totalDegree_finsetSum_le fun i hi => (totalDegree_monomial_le _ _).trans ?_
      simp only [Finset.mem_range] at hi
      simp only [Finsupp.sum_single_index, id]
      omega
  refine ⟨∑ β ∈ S, C k * Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β) *
    ∏ i, X (some i) ^ (sh β i), low_of_totalDegree_le_of_length_le t _ ?_ ?_, ?_⟩
  · refine totalDegree_finsetSum_le fun β hβ => ?_
    have h1 := totalDegree_mul (C k * Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β))
      (∏ i, X (some i) ^ (sh β i))
    have h2 := totalDegree_mul (C k) (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β))
    have h3 := totalDegree_finsetProd (Finset.univ : Finset P) fun i => (X (some i) ^ (sh β i) : MvPolynomial (Option P) ℤ)
    have h4 : ∑ i, (X (some i) ^ (sh β i) : MvPolynomial (Option P) ℤ).totalDegree = (sh β).degree := by
      simp [totalDegree_X_pow, Finsupp.degree_eq_sum]
    have h5 := (hFt (F β) (hF β hβ).1 (hF β hβ).2).2
    have h6 := hD β hβ
    rw [totalDegree_C] at h2
    omega
  · refine (mvPolynomialLength_sum_le _ _).trans ?_
    calc ∑ β ∈ S, mvPolynomialLength (C k * Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β) *
          ∏ i, X (some i) ^ (sh β i)) ≤ ∑ _β ∈ S, k.natAbs * ((Cd + 1) * 2 ^ h) :=
          Finset.sum_le_sum fun β hβ => by
            refine (mvPolynomialLength_mul_le _ _).trans ?_
            have hp : mvPolynomialLength (∏ i, (X (some i) ^ (sh β i) : MvPolynomial (Option P) ℤ)) ≤ 1 := by
              refine (Finset.le_prod_of_submultiplicative mvPolynomialLength mvPolynomialLength_one.le mvPolynomialLength_mul_le _ _).trans ?_
              refine (Finset.prod_le_prod fun i _ => (mvPolynomialLength_pow_le _ _).trans (le_of_eq (by rw [mvPolynomialLength_X, one_pow]))).trans ?_
              simp
            calc mvPolynomialLength (C k * Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β)) *
                  mvPolynomialLength (∏ i, (X (some i) ^ (sh β i) : MvPolynomial (Option P) ℤ))
                ≤ (k.natAbs * ((Cd + 1) * 2 ^ h)) * 1 := by
                  refine Nat.mul_le_mul ((mvPolynomialLength_mul_le _ _).trans ?_) hp
                  rw [C_apply, mvPolynomialLength_monomial]
                  exact Nat.mul_le_mul le_rfl (hFt (F β) (hF β hβ).1 (hF β hβ).2).1
              _ = _ := mul_one _
      _ = S.card * (k.natAbs * ((Cd + 1) * 2 ^ h)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ t := ht2
  · rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hA : aeval (fun o : Option P => o.elim (C θ) X) (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) (F β)) =
        C (Polynomial.aeval θ (F β)) := by
      rw [← Polynomial.aeval_algHom_apply, aeval_X]
      show Polynomial.aeval (C θ) (F β) = _
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
    have hP : aeval (fun o : Option P => o.elim (C θ) X) (∏ i, (X (some i) ^ (sh β i) : MvPolynomial (Option P) ℤ)) =
        monomial (sh β) 1 := by
      rw [map_prod, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
    simp only [map_mul, hA, hP, aeval_C, eq_intCast, map_intCast]

end MumfordTateTateForms.LU.S
