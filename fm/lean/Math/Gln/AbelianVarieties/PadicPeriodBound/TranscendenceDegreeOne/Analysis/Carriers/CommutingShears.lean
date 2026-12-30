import Mathlib

open Matrix Fintype MvPolynomial
open scoped Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open Classical
section
variable {K R V ι κ ν : Type} [Field K] [CommRing R] [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]
theorem dens (θ : Matrix κ ι (MvPolynomial V K)) (S : Set (V → K)) (h : ∀ u : κ × ι → K, (∀ a ∈ S, eval a (∑ y, u y • θ y.1 y.2) = 0) → ∑ y, u y • θ y.1 y.2 = 0)
    (f : K →+* R) (x : V → R) : θ.map (eval₂Hom f x) ∈ Submodule.span R {t | ∃ a ∈ S, t = (θ.map (eval a)).map f} := by
  have a : ∀ μ, θ.map (·.coeff μ) ∈ Submodule.span K {t | ∃ a ∈ S, t = θ.map (eval a)} := fun μ => by
    by_contra n
    obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
    have e : ∀ L : MvPolynomial V K →ₗ[K] K, L (∑ y : κ × ι, φ (single y.1 y.2 1) • θ y.1 y.2) = φ (θ.map L) := fun L => by
      rw [matrix_eq_sum_single (θ.map L), ← sum_prod_type', map_sum, map_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]; rfl
    refine p ((e (lcoeff K μ)).symm.trans ?_)
    rw [h _ fun a m => (e (aeval a).toLinearMap).trans ((Submodule.eq_bot_iff _).1 q _ ⟨_, Submodule.subset_span ⟨a, m, rfl⟩, rfl⟩), map_zero]
  have e : θ.map (eval₂Hom f x) = ∑ μ ∈ Finset.univ.biUnion fun y : κ × ι => (θ y.1 y.2).support, eval₂ f x (monomial μ 1) • (θ.map (·.coeff μ)).map f := by
    ext y z
    rw [map_apply, Matrix.sum_apply, (θ y z).as_sum, map_sum]
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun y : κ × ι => (θ y.1 y.2).support) (Finset.mem_univ (y, z))) fun μ _ m => ?_).trans
      (Finset.sum_congr rfl fun μ _ => ?_)
    · simp [notMem_support_iff.1 m]
    · simp [eval₂_monomial, mul_comm]
  refine e ▸ Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
  refine Submodule.span_induction (p := fun t _ => t.map f ∈ Submodule.span R {t | ∃ a ∈ S, t = (θ.map (eval a)).map f}) ?_ ?_ (fun s t _ _ p q => ?_) (fun r t _ p => ?_) (a μ)
  · rintro _ ⟨a, m, rfl⟩; exact Submodule.subset_span ⟨a, m, rfl⟩
  · simp
  · rw [Matrix.map_add _ f.map_add]; exact add_mem p q
  · rw [show (r • t).map f = f r • t.map f by ext; simp]; exact Submodule.smul_mem _ _ p
theorem map_shift {f : K →+* R} (r : K) (m : Matrix ν ν K) : m.map f = f r • (1 : Matrix ν ν K).map f - (algebraMap K (Matrix ν ν K) r - m).map f := by
  rw [Algebra.algebraMap_eq_smul_one]; ext y z; simp only [Matrix.sub_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sub, map_mul, sub_sub_cancel]
theorem comm_span [Infinite K] {L : Type} [Field L] [Algebra K L] (S : Set (Matrix ν ν K)) {t : Matrix ν ν L} (h : ∀ s ∈ S, Commute t (s.map (algebraMap K L))) :
    t ∈ Submodule.span L {t | ∃ u : Matrix ν ν K, IsUnit u ∧ (∀ s ∈ S, Commute u s) ∧ t = u.map (algebraMap K L)} := by
  let b := Module.Basis.ofVectorSpace K L
  have e : t = ∑ i ∈ Finset.univ.biUnion fun y : ν × ν => (b.repr (t y.1 y.2)).support, b i • (t.map (b.coord i)).map (algebraMap K L) := by
    ext y z
    rw [Matrix.sum_apply, ← b.linearCombination_repr (t y z), Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun y : ν × ν => (b.repr (t y.1 y.2)).support) (Finset.mem_univ (y, z))) fun μ _ m => ?_).trans
      (Finset.sum_congr rfl fun μ _ => ?_)
    · simp [Finsupp.notMem_support_iff.1 m]
    · simp [Algebra.smul_def, mul_comm]
  refine e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have a : ∀ s ∈ S, Commute (t.map (b.coord i)) s := fun s m => by
    ext y z
    have := congrArg (b.coord i) (congrFun₂ (h s m).eq y z)
    simp only [Matrix.mul_apply, map_apply, map_sum, mul_comm _ (algebraMap K L _), ← Algebra.smul_def, map_smul, smul_eq_mul] at this ⊢
    simpa only [mul_comm] using this
  obtain ⟨r, n⟩ := (t.map (b.coord i)).finite_spectrum.infinite_compl.nonempty
  rw [map_shift r]
  exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, isUnit_one, fun _ _ => .one_left _, rfl⟩))
    (Submodule.subset_span ⟨_, spectrum.notMem_iff.1 n, fun s m => .sub_left (Algebra.commutes r s) (a s m), rfl⟩)
def CoefficientDegreeBound (a : ℕ) (p : MvPolynomial ι (MvPolynomial V R)) : Prop := ∀ d, (p.coeff d).totalDegree ≤ a
theorem CoefficientDegreeBound.mul {a b} {p q : MvPolynomial ι (MvPolynomial V R)} (h : CoefficientDegreeBound a p) (k : CoefficientDegreeBound b q) : CoefficientDegreeBound (a + b) (p * q) := fun d => by
  rw [coeff_mul]; exact totalDegree_finsetSum_le fun x _ => (totalDegree_mul _ _).trans (add_le_add (h _) (k _))
theorem CoefficientDegreeBound.mon {a} (s) {r : MvPolynomial V R} (h : r.totalDegree ≤ a) : CoefficientDegreeBound a (monomial s r : MvPolynomial ι _) := fun d => by
  rw [coeff_monomial]; split_ifs; exacts [h, by simp]
theorem coeffDegree_aeval_monomial {f : κ → MvPolynomial ι (MvPolynomial V R)} (h : ∀ x, CoefficientDegreeBound 1 (f x)) (e : κ →₀ ℕ) : CoefficientDegreeBound e.degree (aeval f (monomial e (1 : MvPolynomial V R))) := by
  induction e using Finsupp.induction_linear with
  | zero => exact (by simpa using CoefficientDegreeBound.mon (ι := ι) 0 (r := (1 : MvPolynomial V R)) (a := 0) (by simp))
  | add s t p q => rw [map_add, ← one_mul (1 : MvPolynomial V R), ← monomial_mul, map_mul]; exact p.mul q
  | single x m =>
    rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single]
    induction m with
    | zero => exact (by simpa using CoefficientDegreeBound.mon (ι := ι) 0 (r := (1 : MvPolynomial V R)) (a := 0) (by simp))
    | succ m p => exact pow_succ (f x) m ▸ p.mul (h x)
def Pat (X Y : Set ν) (h : Matrix ν ν R) : Prop := IsUnit h ∧ ∀ r r', (h - 1) r r' ≠ 0 → r ∈ X ∧ r' ∈ Y
variable {X Y : Set ν} {h h' : Matrix ν ν R}
theorem ne_mul {r r'} (n : (h * h') r r' ≠ 0) : ∃ s, h r s ≠ 0 ∧ h' s r' ≠ 0 :=
  let ⟨s, _, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero n; ⟨s, left_ne_zero_of_mul a, right_ne_zero_of_mul a⟩
theorem Pat.one : Pat X Y (1 : Matrix ν ν R) := ⟨isUnit_one, by simp⟩
theorem Pat.mul (p : Pat X Y h) (q : Pat X Y h') : Pat X Y (h * h') := ⟨p.1.mul q.1, fun r r' n => by
  rw [show h * h' - 1 = (h - 1) * (h' - 1) + ((h - 1) + (h' - 1)) by noncomm_ring] at n
  by_contra z
  refine n ?_
  rw [Matrix.add_apply, Matrix.add_apply, by_contra fun a => z (p.2 r r' a), by_contra fun a => z (q.2 r r' a), add_zero, add_zero]
  by_contra m
  obtain ⟨s, a, b⟩ := ne_mul m; exact z ⟨(p.2 _ _ a).1, (q.2 _ _ b).2⟩⟩
theorem Pat.inv (p : Pat X Y h) (e : h * h' = 1) : Pat X Y h' := ⟨.of_mul_eq_one h (mul_eq_one_comm.1 e), fun r r' n => by
  have a : h' - 1 = (h - 1) * -h' := by rw [mul_neg, sub_mul, e, one_mul, neg_sub]
  have b : h' - 1 = -h' * (h - 1) := by rw [neg_mul, mul_sub, mul_eq_one_comm.1 e, mul_one, neg_sub]
  exact ⟨let ⟨_, u, _⟩ := ne_mul (a ▸ n); (p.2 _ _ u).1, let ⟨_, _, u⟩ := ne_mul (b ▸ n); (p.2 _ _ u).2⟩⟩
def OffDiagonalBlock₃ (X Y : Set ν) (a : Matrix ν ν R) : Matrix ν ν R := fun r r' => if r ∈ X ∧ r' ∈ Y then a r r' else 0
theorem Pat.eq (p : Pat X Y h) (e : ∀ r ∈ X, ∀ r' ∈ Y, h' r r' = (h - 1) r r') : 1 + OffDiagonalBlock₃ X Y h' = h := by
  rw [← eq_sub_iff_add_eq']; ext r r'; unfold OffDiagonalBlock₃; split_ifs with a
  exacts [e _ a.1 _ a.2, by_contra fun n => a (p.2 _ _ (Ne.symm n))]
theorem pattern_one_add_blockPart (u : IsUnit (1 + OffDiagonalBlock₃ X Y h)) : Pat X Y (1 + OffDiagonalBlock₃ X Y h) := ⟨u, fun r r' n => by_contra fun a => n (by rw [add_sub_cancel_left]; exact if_neg a)⟩
theorem map_one_add_blockPart {R' : Type} [CommRing R'] (f : R →+* R') : (1 + OffDiagonalBlock₃ X Y h).map f = 1 + OffDiagonalBlock₃ X Y (h.map f) := by
  ext r r'; simp [OffDiagonalBlock₃, one_apply, apply_ite f]
theorem one_add_block_mul_one_add_block (d : Disjoint X Y) : (1 + OffDiagonalBlock₃ X Y h) * (1 + OffDiagonalBlock₃ X Y h') = 1 + OffDiagonalBlock₃ X Y (h + h') := by
  have a : OffDiagonalBlock₃ X Y h * OffDiagonalBlock₃ X Y h' = 0 := by
    ext r r'; by_contra n
    obtain ⟨s, a, b⟩ := ne_mul n
    exact Set.disjoint_left.1 d (by_contra fun z => b (if_neg fun w => z w.1)) (by_contra fun z => a (if_neg fun w => z w.2))
  rw [add_mul, one_mul, mul_add, a, mul_one, add_zero, add_assoc, add_comm (OffDiagonalBlock₃ X Y h')]
  congr 1; ext r r'; simp only [OffDiagonalBlock₃, Matrix.add_apply]; split_ifs <;> simp
theorem one_add_block_zero : 1 + OffDiagonalBlock₃ X Y (0 : Matrix ν ν R) = 1 := by ext; simp [OffDiagonalBlock₃]
theorem isUnit_one_add_blockPart_of_disjoint (d : Disjoint X Y) : IsUnit (1 + OffDiagonalBlock₃ X Y h) := .of_mul_eq_one _ (by rw [one_add_block_mul_one_add_block (h' := -h) d, add_neg_cancel, one_add_block_zero])
theorem pattern_one_add_mul_of_commute (d : Disjoint X Y) {a e : Matrix ν ν R} (c : Commute a e) (s : ∀ r r', e r r' ≠ 0 → r ∈ X ∧ r' ∈ Y) : Pat X Y (1 + a * e) := by
  have : OffDiagonalBlock₃ X Y (a * e) = a * e := by
    ext r r'; unfold OffDiagonalBlock₃; split_ifs with n
    exacts [rfl, by_contra fun z => n ⟨let ⟨_, u, _⟩ := ne_mul (c.eq ▸ Ne.symm z); (s _ _ u).1, let ⟨_, _, u⟩ := ne_mul (Ne.symm z); (s _ _ u).2⟩]
  exact this ▸ pattern_one_add_blockPart (isUnit_one_add_blockPart_of_disjoint d)
theorem four {S : Type} [Ring S] {a a' e e' : S} (u : a * a' = 1) (c : Commute a e) (c' : Commute a e') (z : e * e = 0) (z' : e' * e' = 0) (p : e * e' * e = e) (k : Commute a' e) (k' : Commute a' e') :
    e * e' * ((1 + a * e) * (1 + -a' * e') * (1 + 1 * e') * (1 + -1 * e) * a' - 1) = 0 := by
  have q : e * e' * e' = 0 := by rw [mul_assoc, z', mul_zero]
  have c₂ := c.mul_right c'
  have s₁ : e * e' * (1 + a * e) = e * e' + a * e := by rw [mul_add, mul_one, ← mul_assoc, ← c₂.eq, mul_assoc a, p]
  have s₂ : (e * e' + a * e) * (1 + -a' * e') = a * e := by
    rw [mul_add, mul_one, neg_mul, mul_neg, add_mul, k'.eq, ← mul_assoc, q, zero_mul, zero_add, ← k'.eq, mul_assoc a, ← mul_assoc e, ← k.eq, ← mul_assoc, ← mul_assoc, u, one_mul]; abel
  have s₃ : e * (1 + 1 * e') * (1 + -1 * e) = e * e' := by rw [one_mul, neg_one_mul, mul_add e, mul_one, mul_add, mul_one, mul_neg, add_mul, z, p]; abel
  rw [mul_sub, mul_one, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, s₁, s₂, mul_assoc a, mul_assoc a, s₃, c₂.eq, mul_assoc, u, mul_one, sub_self]
end
end TranscendenceDegreeOne.E.Ca
