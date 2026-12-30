import Mathlib

open MvPolynomial

namespace GeneralLinearForms.Link.W.Res
variable {ι σ R A B B' : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing B'] [Algebra R A] [Algebra R B] [Algebra R B'] (e : ι ⊕ ι ≃ σ)

structure Gen (θ : A) (N : R) (f : Polynomial R) : Prop where
  monic : f.Monic
  ker (q) : Polynomial.aeval θ q = 0 ↔ f ∣ q
  span (a) : ∃ q : Polynomial R, q.natDegree ≤ f.natDegree ∧ Polynomial.aeval θ q = algebraMap R A N * a

theorem Gen.root {θ : A} {N : R} {f : Polynomial R} (G : Gen θ N f) (u : IsUnit (algebraMap R B N)) {t : B} (h : Polynomial.aeval t f = 0) :
    ∃ φ : A →ₐ[R] B, φ θ = t := by
  obtain ⟨w, hw⟩ := u.exists_left_inv
  choose q _ hq using G.span
  have k (r : Polynomial R) (a) (n : ℕ) (hr : Polynomial.aeval θ r = algebraMap R A N ^ n * a) : w * Polynomial.aeval t (q a) = w ^ n * Polynomial.aeval t r := by
    obtain ⟨s, hs⟩ := (G.ker (.C N ^ n * q a - .C N * r)).1 (by simp [hq, hr]; ring)
    have := congrArg (Polynomial.aeval t) hs
    simp [h] at this
    have h' : (w * algebraMap R B N) ^ n = 1 := by simp [hw]
    linear_combination w ^ (n + 1) * this - w * Polynomial.aeval t (q a) * h' + w ^ n * Polynomial.aeval t r * hw
  refine ⟨⟨⟨⟨⟨fun a => w * Polynomial.aeval t (q a), by simpa using k 1 1 0 (by simp)⟩, fun a b => ?_⟩, by simpa using k 0 0 0 (by simp), fun a b => ?_⟩,
    fun r => by simpa using k (.C r) _ 0 (by simp)⟩, by simpa using k .X θ 0 (by simp)⟩
  · simp only [k (q a * q b) (a * b) 2 (by simp [hq]; ring), map_mul]; ring
  · simp only [k (q a + q b) (a + b) 1 (by simp [hq]; ring), map_add]; ring

theorem Gen.ext {θ : A} {N : R} {f} (G : Gen θ N f) (u : IsUnit (algebraMap R B N)) {φ χ : A →ₐ[R] B} (h : φ θ = χ θ) : φ = χ := by
  ext a
  obtain ⟨q, -, hq⟩ := G.span a
  refine u.mul_left_cancel ?_
  conv_lhs => rw [← φ.commutes, ← map_mul, ← hq, ← Polynomial.aeval_algHom_apply, h, Polynomial.aeval_algHom_apply, hq, map_mul, χ.commutes]

def pt (x : ι → B) (t : B) (s : σ) : B := Sum.elim x (fun i => t * x i) (e.symm s)

@[simp] theorem pt_l (x : ι → B) (t i) : pt e x t (e (.inl i)) = x i := by simp [pt]
@[simp] theorem pt_r (x : ι → B) (t i) : pt e x t (e (.inr i)) = t * x i := by simp [pt]

theorem all {P : σ → Prop} (l : ∀ i, P (e (.inl i))) (r : ∀ i, P (e (.inr i))) (s) : P s := by
  obtain ⟨s | s, rfl⟩ := e.surjective s
  exacts [l s, r s]

theorem map_pt (φ : B →ₐ[R] B') (x : ι → B) (t) (g : MvPolynomial σ R) : φ (aeval (pt e x t) g) = aeval (pt e (fun i => φ (x i)) (φ t)) g := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  exact all e (P := fun s => φ (pt e x t s) = pt e (fun i => φ (x i)) (φ t) s) (by simp) (by simp) s

noncomputable abbrev sub (R : Type) [CommRing R] [Algebra R A] (θ : A) : MvPolynomial σ R →ₐ[R] MvPolynomial ι A := aeval (pt e X (C θ))

theorem eval_sub (φ : A →ₐ[R] B) (θ : A) (x : ι → B) (g) : eval₂ φ x (sub e R θ g) = aeval (pt e x (φ θ)) g := by
  refine (map_pt e (aevalTower φ x) X (C θ) g).trans (by simp)

noncomputable def hom (i : ι) (n : ℕ) (q : Polynomial R) : MvPolynomial σ R :=
  ∑ j ∈ Finset.range (n + 1), C (q.coeff j) * X (e (.inr i)) ^ j * X (e (.inl i)) ^ (n - j)

theorem hom_homogeneous (i n) (q : Polynomial R) : (hom e i n q).IsHomogeneous n :=
  .sum _ _ _ fun j h => by
    simpa [Nat.add_sub_of_le (Finset.mem_range_succ_iff.1 h)] using (isHomogeneous_C_mul_X_pow (q.coeff j) (e (.inr i)) j).mul (isHomogeneous_X_pow (e (.inl i)) (n - j))

theorem eval_hom {i n} {q : Polynomial R} (h : q.natDegree ≤ n) {z : σ → B} {t} (hz : z (e (.inr i)) = t * z (e (.inl i))) :
    aeval z (hom e i n q) = z (e (.inl i)) ^ n * Polynomial.aeval t q := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le h), hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j h => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 h)
  simp [hz, Algebra.smul_def]; ring

theorem eval_hom_zero {i} {q : Polynomial R} (h : q.Monic) {z : σ → B} (hz : z (e (.inl i)) = 0) :
    aeval z (hom e i q.natDegree q) = z (e (.inr i)) ^ q.natDegree := by
  rw [hom, Finset.sum_range_succ, map_add, map_sum, Finset.sum_eq_zero]
  · simp [h]
  · intro j h
    simp [hz, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 h)]

theorem Gen.lift {θ : A} {N : R} {f} (G : Gen θ N f) (i) (a : MvPolynomial ι A) : ∃ g, sub e R θ g = C (algebraMap R A N) * X i ^ f.natDegree * a ∧
    ∀ k, a.IsHomogeneous k → g.IsHomogeneous (f.natDegree + k) := by
  choose q d hq using G.span
  refine ⟨∑ s ∈ a.support, hom e i f.natDegree (q (a.coeff s)) * rename (fun j => e (.inl j)) (monomial s 1), ?_, fun k h => .sum _ _ _ fun s hs =>
    (hom_homogeneous ..).mul (isHomogeneous_monomial _ (by by_contra c; exact mem_support_iff.1 hs (h.coeff_eq_zero c))).rename_isHomogeneous⟩
  conv_rhs => rw [a.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : Polynomial.aeval (C θ : MvPolynomial ι A) (q (a.coeff s)) = C (algebraMap R A N * a.coeff s) := by
    rw [← hq]; exact Polynomial.aeval_algebraMap_apply _ θ _
  rw [map_mul, eval_hom e (d _) (t := C θ) (by simp), this, aeval_rename, aeval_monomial, monomial_eq]
  simp [mul_assoc, mul_left_comm]

theorem eval_smul {a : MvPolynomial ι A} {k} (h : a.IsHomogeneous k) (φ : A →+* B) (c : B) (x : ι → B) : eval₂ φ (c • x) a = c ^ k * eval₂ φ x a := by
  simp only [eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hs, mul_left_comm]

theorem chain [Fintype σ] (D : Derivation R B B) (v : σ → B) (g : MvPolynomial σ R) : D (aeval v g) = ∑ s, aeval v (pderiv s g) * D (v s) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp => simp [hp, add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, apply_ite, mul_assoc]

noncomputable def plane [DecidableEq ι] (f : Polynomial R) (i j : ι) : MvPolynomial σ R :=
  if j = i then hom e i f.natDegree f else X (e (.inl i)) * X (e (.inr j)) - X (e (.inl j)) * X (e (.inr i))

theorem eval_plane [DecidableEq ι] (f : Polynomial R) (i j : ι) (x : ι → B) (t) :
    aeval (pt e x t) (plane e f i j) = if j = i then x i ^ f.natDegree * Polynomial.aeval t f else 0 := by
  unfold plane
  split_ifs
  · rw [eval_hom e le_rfl (t := t) (by simp), pt_l]
  · simp; ring

theorem of_plane [DecidableEq ι] {f : Polynomial R} {i} {z : σ → B} (u : IsUnit (z (e (.inl i)))) (h : ∀ j, aeval z (plane e f i j) = 0) :
    ∃ t, z = pt e (fun j => z (e (.inl j))) t ∧ Polynomial.aeval t f = 0 := by
  obtain ⟨w, hw⟩ := u.exists_left_inv
  have k : z = pt e (fun j => z (e (.inl j))) (w * z (e (.inr i))) := funext <| all e (by simp) fun j => by
    have := h j
    rw [pt_r]
    by_cases c : j = i
    · subst c; linear_combination -z (e (.inr j)) * hw
    · simp [plane, c] at this
      linear_combination w * this - z (e (.inr j)) * hw
  have := h i
  rw [k, eval_plane, ite_eq_left rfl] at this
  exact ⟨_, k, (u.pow _).mul_right_eq_zero.1 this⟩

structure Cut [DecidableEq ι] (θ : A) (N : R) (f : Polynomial R) (S : Set (MvPolynomial ι A)) (S' : Set (MvPolynomial σ R)) : Prop where
  homogeneous : ∀ g ∈ S', ∃ n, g.IsHomogeneous n
  mem : ∀ g ∈ S', sub e R θ g ∈ Ideal.span S
  plane (i j) : plane e f i j ∈ S'
  lift (i) : ∀ a ∈ S, ∃ g ∈ S', sub e R θ g = C (algebraMap R A N) * X i ^ f.natDegree * a

variable [DecidableEq ι] {θ : A} {N : R} {f : Polynomial R} {S : Set (MvPolynomial ι A)} {S' : Set (MvPolynomial σ R)}

theorem sub_plane (h : Polynomial.aeval θ f = 0) (i j) : sub e R θ (plane e f i j) = 0 := by
  have : Polynomial.aeval (C θ : MvPolynomial ι A) f = C (Polynomial.aeval θ f) := Polynomial.aeval_algebraMap_apply _ θ _
  simp [eval_plane, this, h]

theorem Gen.cut (G : Gen θ N f) (h : ∀ a ∈ S, ∃ n, a.IsHomogeneous n) : ∃ S', Cut e θ N f S S' := by
  refine ⟨{g | (∃ n, g.IsHomogeneous n) ∧ sub e R θ g ∈ Ideal.span S}, fun _ => And.left, fun _ => And.right, fun i j => ⟨?_, ?_⟩, fun i a ha => ?_⟩
  · unfold plane
    split_ifs
    exacts [⟨_, hom_homogeneous ..⟩, ⟨_, ((isHomogeneous_X ..).mul (isHomogeneous_X ..)).sub ((isHomogeneous_X ..).mul (isHomogeneous_X ..))⟩]
  · simp [sub_plane e ((G.ker f).2 dvd_rfl)]
  · obtain ⟨g, l, r⟩ := G.lift e i a
    exact ⟨g, ⟨(h a ha).elim fun k hk => ⟨_, r k hk⟩, l ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ha)⟩, l⟩

variable {e} {E : Type} [Field E] [Algebra R E]

theorem Cut.point {M : R} (c : Cut e θ N f S S') (G : Gen θ M f) (u : algebraMap R E M ≠ 0) {z : σ → E} (z0 : z ≠ 0) (h : ∀ g ∈ S', aeval z g = 0) :
    ∃ (φ : A →ₐ[R] E) (x : ι → E), x ≠ 0 ∧ z = pt e x (φ θ) := by
  obtain ⟨i, hi⟩ : ∃ i, z (e (.inl i)) ≠ 0 := by
    by_contra! k
    refine z0 (funext <| all e k fun i => ?_)
    have := h _ (c.plane i i)
    rw [Res.plane, ite_eq_left rfl, eval_hom_zero e G.monic (k i)] at this
    exact pow_eq_zero_iff'.1 this |>.1
  obtain ⟨t, k, ht⟩ := of_plane e hi.isUnit fun j => h _ (c.plane i j)
  obtain ⟨φ, rfl⟩ := G.root u.isUnit ht
  exact ⟨φ, _, fun c => hi (congrFun c i), k⟩

theorem Cut.iff (c : Cut e θ N f S S') (u : algebraMap R E N ≠ 0) (φ : A →ₐ[R] E) {x : ι → E} (x0 : x ≠ 0) :
    (∀ g ∈ S', aeval (pt e x (φ θ)) g = 0) ↔ ∀ a ∈ S, eval₂ φ x a = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  refine ⟨fun h a ha => ?_, fun h g hg => ?_⟩
  · obtain ⟨g, hg, k⟩ := c.lift i a ha
    have := h g hg
    rw [← eval_sub, k] at this
    simpa [u, show x i ≠ 0 from hi] using this
  · rw [← eval_sub]
    exact (Ideal.span_le (I := RingHom.ker (eval₂Hom (φ : A →+* E) x))).2 h (c.mem g hg)

end GeneralLinearForms.Link.W.Res
