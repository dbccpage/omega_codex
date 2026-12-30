import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.VirtualRepresentationBasic
open ProductFormulaTraceTheory ProductFormulaTraceTheory.InductionInGroup
variable {G G' R : Type} [Group G] [Group G'] [CommRing R] {H N : Subgroup G} {Y Z : G → R[X] → Prop}
def IsVirtualRepTrivialOn (H N : Subgroup G) (Y : G → R[X] → Prop) : Prop := ∃ (d d' : ℕ) (f : MatrixValuedFunction G R d) (f' : MatrixValuedFunction G R d'), IsMultiplicativeOn₄ H f ∧ IsMultiplicativeOn₄ H f' ∧ (∀ g ∈ N, f g = 1 ∧ f' g = 1) ∧
  ∀ g ∈ H, ∀ P, Y g P → (f g).charpolyRev = P * (f' g).charpolyRev
theorem IsVirtualRepTrivialOn.mono (h : IsVirtualRepTrivialOn H N Y) {N' : Subgroup G} (hN : N' ≤ N) (hZ : ∀ g ∈ H, ∀ P, Z g P → Y g P) : IsVirtualRepTrivialOn H N' Z := by
  obtain ⟨d, d', f, f', a, b, c, e⟩ := h
  exact ⟨d, d', f, f', a, b, fun g hg => c g (hN hg), fun g hg P hP => e g hg P (hZ g hg P hP)⟩
theorem IsVirtualRepTrivialOn.of {d : ℕ} {f : MatrixValuedFunction G R d} (h : IsMultiplicativeOn₄ H f) (hN : ∀ g ∈ N, f g = 1) : IsVirtualRepTrivialOn H N fun g P => P = (f g).charpolyRev :=
  ⟨d, 0, f, 1, h, ⟨rfl, by simp⟩, fun g hg => ⟨hN g hg, rfl⟩, by simp [charpolyRev]⟩
theorem ds {d d' : ℕ} {f : MatrixValuedFunction G R d} {f' : MatrixValuedFunction G R d'} (h : IsMultiplicativeOn₄ H f) (h' : IsMultiplicativeOn₄ H f') : ∃ F : MatrixValuedFunction G R (d + d'), IsMultiplicativeOn₄ H F ∧ ∀ g, (f g = 1 → f' g = 1 → F g = 1) ∧
    (F g).charpolyRev = (f g).charpolyRev * (f' g).charpolyRev := by
  refine ⟨fun g => reindexAlgEquiv R R finSumFinEquiv (fromBlocks (f g) 0 0 (f' g)), ⟨by simp [h.1, h'.1], fun a ha b hb => ?_⟩, fun g => ⟨fun a b => by simp [a, b], ?_⟩⟩
  · simp only [← map_mul, fromBlocks_multiply, h.2 a ha b hb, h'.2 a ha b hb]; simp
  · change (reindex _ _ _).charpolyRev = _
    rw [← reverse_charpoly, charpoly_reindex, reverse_charpoly, charpolyRev, charpolyRev, charpolyRev, ← det_fromBlocks_zero₂₁ _ 0]
    congr 1
    ext (a | a) (b | b) : 1 <;> simp [one_apply]
theorem IsVirtualRepTrivialOn.mul (h : IsVirtualRepTrivialOn H N Y) (h' : IsVirtualRepTrivialOn H N Z) : IsVirtualRepTrivialOn H N fun g P => ∃ a b, Y g a ∧ Z g b ∧ P = a * b := by
  obtain ⟨_, _, f, f', a, b, c, e⟩ := h
  obtain ⟨_, _, k, k', a', b', c', e'⟩ := h'
  obtain ⟨F, u, v⟩ := ds a a'
  obtain ⟨F', u', v'⟩ := ds b b'
  refine ⟨_, _, F, F', u, u', fun g hg => ⟨(v g).1 (c g hg).1 (c' g hg).1, (v' g).1 (c g hg).2 (c' g hg).2⟩, ?_⟩
  rintro g hg _ ⟨x, y, hx, hy, rfl⟩
  rw [(v g).2, (v' g).2, e g hg x hx, e' g hg y hy]; ring
theorem IsVirtualRepTrivialOn.div (h : IsVirtualRepTrivialOn H N Y) (h' : IsVirtualRepTrivialOn H N Z) : IsVirtualRepTrivialOn H N fun g P => ∃ b, Y g (P * b) ∧ Z g b := by
  obtain ⟨_, _, f, f', a, b, c, e⟩ := h
  obtain ⟨_, _, k, k', a', b', c', e'⟩ := h'
  obtain ⟨F, u, v⟩ := ds a b'
  obtain ⟨F', u', v'⟩ := ds b a'
  refine ⟨_, _, F, F', u, u', fun g hg => ⟨(v g).1 (c g hg).1 (c' g hg).2, (v' g).1 (c g hg).2 (c' g hg).1⟩, ?_⟩
  rintro g hg x ⟨y, hx, hy⟩
  rw [(v g).2, (v' g).2, e g hg _ hx, e' g hg y hy]; ring
theorem IsVirtualRepTrivialOn.prod {ι : Type} (s : Finset ι) {Y : ι → G → R[X] → Prop} (h : ∀ i ∈ s, IsVirtualRepTrivialOn H N (Y i)) :
    IsVirtualRepTrivialOn H N fun g P => ∃ a : ι → R[X], (∀ i ∈ s, Y i g (a i)) ∧ P = ∏ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty => exact (IsVirtualRepTrivialOn.of (d := 0) (f := 1) ⟨rfl, by simp⟩ fun _ _ => rfl).mono le_rfl (by simp [charpolyRev])
  | insert i s hi ih =>
    refine ((h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))).mono le_rfl ?_
    rintro g - _ ⟨a, ha, rfl⟩
    exact ⟨_, _, ha i (by simp), ⟨a, fun j hj => ha j (by simp [hj]), rfl⟩, Finset.prod_insert hi⟩
theorem IsVirtualRepTrivialOn.ind [H.FiniteIndex] [N.Normal] (h : IsVirtualRepTrivialOn H N Y) (hN : N ≤ H) : IsVirtualRepTrivialOn ⊤ N fun g P => ∃ (ι : Type) (_ : Fintype ι) (y : ι → G) (m : ι → ℕ) (a : ι → R[X]),
    IsCosetOrbitRepresentatives H g y m ∧ (∀ i, m i ≠ 0) ∧ (∀ i, Y ((y i)⁻¹ * g ^ m i * y i) (a i)) ∧ P = ∏ i, expand R (m i) (a i) := by
  obtain ⟨_, _, f, f', a, b, c, e⟩ := h
  obtain ⟨U, u, v, -⟩ := InducedMatrices.ind a
  obtain ⟨U', u', v', -⟩ := InducedMatrices.ind b
  refine ⟨_, _, fun g => (U g).val, fun g => (U' g).val, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun g hg => ?_, ?_⟩
  · have := fun x => Subgroup.Normal.conj_mem' ‹_› g hg x
    simp [u g fun x => ⟨hN (this x), (c _ (this x)).1⟩, u' g fun x => ⟨hN (this x), (c _ (this x)).2⟩]
  · rintro g - _ ⟨ι, _, y, m, p, h1, h2, h3, rfl⟩
    rw [v g ι y m h1 h2, v' g ι y m h1 h2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [e _ ((h1.2.2 i _).1 dvd_rfl) _ (h3 i), map_mul]
theorem rev_smul {d : ℕ} (c : R) (M : Matrix (Fin d) (Fin d) R) : (c • M).charpolyRev = aeval (C c * X) M.charpolyRev := by
  rw [charpolyRev, charpolyRev, AlgHom.map_det]
  congr 1
  ext a b : 1
  by_cases e : a = b <;> simp [e] <;> ring
theorem IsVirtualRepTrivialOn.tw (h : IsVirtualRepTrivialOn H N Y) (χ : G → R) (h1 : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) (h2 : ∀ g ∈ N, χ g = 1) :
    IsVirtualRepTrivialOn H N fun g P => ∃ a, Y g a ∧ P = aeval (C (χ g) * X) a := by
  obtain ⟨_, _, f, f', a, b, c, e⟩ := h
  have : ∀ d (f : MatrixValuedFunction G R d), IsMultiplicativeOn₄ H f → IsMultiplicativeOn₄ H (sc χ f) := fun d f a =>
    ⟨by simp [sc, a.1, h2], fun x hx y hy => by simp [sc, a.2 x hx y hy, h1 x hx y hy, smul_smul, mul_comm]⟩
  refine ⟨_, _, _, _, this _ f a, this _ f' b, fun g hg => by simp [sc, c g hg, h2 g hg], ?_⟩
  rintro g hg _ ⟨x, hx, rfl⟩
  rw [sc, sc, rev_smul, rev_smul, e g hg x hx, map_mul]
theorem IsVirtualRepTrivialOn.pull (h : IsVirtualRepTrivialOn H N Y) (hN : N ≤ H) {H' N' : Subgroup G'} (π : G' → G) (h1 : ∀ a ∈ H', π a ∈ H) (h2 : ∀ a ∈ N', π a ∈ N)
    (h3 : ∀ a ∈ H', ∀ b ∈ H', (π a * π b)⁻¹ * π (a * b) ∈ N) : IsVirtualRepTrivialOn H' N' fun g => Y (π g) := by
  obtain ⟨_, _, f, f', a, b, c, e⟩ := h
  have : ∀ d (f : MatrixValuedFunction G R d), IsMultiplicativeOn₄ H f → (∀ g ∈ N, f g = 1) → IsMultiplicativeOn₄ H' (f ∘ π) := fun d f a c => ⟨c _ (h2 1 N'.one_mem), fun x hx y hy => by
    have := a.2 _ (H.mul_mem (h1 x hx) (h1 y hy)) _ (hN (h3 x hx y hy))
    rwa [mul_inv_cancel_left, c _ (h3 x hx y hy), mul_one, a.2 _ (h1 x hx) _ (h1 y hy)] at this⟩
  exact ⟨_, _, _, _, this _ f a fun g hg => (c g hg).1, this _ f' b fun g hg => (c g hg).2, fun g hg => c _ (h2 g hg), fun g hg => e _ (h1 g hg)⟩
def pp (A : Multiset R) : R[X] := (A.map fun a => 1 - C a * X).prod
theorem multisetPolynomial_add₂ (A B : Multiset R) : pp (A + B) = pp A * pp B := by simp [pp]
theorem multisetPolynomial_sum {ι : Type} (s : Finset ι) (A : ι → Multiset R) : pp (∑ i ∈ s, A i) = ∏ i ∈ s, pp (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [pp]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, multisetPolynomial_add₂, ih]
theorem aeval_C_mul_X_pp (A : Multiset R) (c : R) : aeval (C c * X) (pp A) = pp (A.map (c * ·)) := by
  simp [pp, map_multiset_prod, mul_assoc, mul_left_comm]
theorem multisetPolynomial_map {R' : Type} [CommRing R'] (f : R →+* R') (A : Multiset R) : (pp A).map f = pp (A.map f) := by
  simp [pp, Polynomial.map_multiset_prod]
theorem rev_mul {p q : R[X]} (hp : p.Monic) (hq : q.Monic) : (p * q).reverse = p.reverse * q.reverse := by
  nontriviality R
  exact reverse_mul (by simp [hp.leadingCoeff, hq.leadingCoeff])
theorem reverse_prod_X_sub_C_eq_pp (A : Multiset R) : (A.map fun a => X - C a).prod.reverse = pp A := by
  induction A using Multiset.induction_on with
  | empty => simpa [pp] using reverse_C (1 : R)
  | cons a s ih =>
    nontriviality R
    rw [Multiset.map_cons, Multiset.prod_cons, rev_mul (monic_X_sub_C a) (monic_multisetProd_X_sub_C s), ih, pp, pp, Multiset.map_cons, Multiset.prod_cons,
      sub_eq_add_neg, ← C_neg, reverse_add_C, ← one_mul X, reverse_mul_X, ← C_1, reverse_C]
    simp [sub_eq_add_neg]
theorem rev_inj {p q : R[X]} (hp : p.coeff 0 ≠ 0) (hq : q.coeff 0 ≠ 0) (h : p.reverse = q.reverse) : p = q := by
  have e : p.natDegree = q.natDegree := by
    rw [natDegree_eq_reverse_natDegree_add_natTrailingDegree, natDegree_eq_reverse_natDegree_add_natTrailingDegree q, h,
      natTrailingDegree_eq_zero.2 (.inr hp), natTrailingDegree_eq_zero.2 (.inr hq)]
  rw [reverse, reverse, e] at h
  simpa using congrArg (reflect q.natDegree) h
theorem IsVirtualRepTrivialOn.out [Nontrivial R] {Y : G → Multiset R → Prop} (h : IsVirtualRepTrivialOn ⊤ N fun g P => ∃ A, Y g A ∧ P = pp A) (hu : ∀ g A, Y g A → ∀ a ∈ A, IsUnit a)
    {g₀ : G} {A₀ : Multiset R} (h0 : Y g₀ A₀) {m : ℕ} (hm : A₀.card = m) : ∃ (m' : ℕ) (U : G →* GL (Fin (m + m')) R) (U' : G →* GL (Fin m') R), N ≤ U.ker ∧ N ≤ U'.ker ∧
      ∀ g A, Y g A → (U g).val.charpoly = (A.map fun a => X - C a).prod * (U' g).val.charpoly := by
  obtain ⟨d, d', f, f', a, b, c, e⟩ := h
  let U := (⟨⟨f, a.1⟩, fun x y => a.2 x trivial y trivial⟩ : G →* _).toHomUnits
  let U' := (⟨⟨f', b.1⟩, fun x y => b.2 x trivial y trivial⟩ : G →* _).toHomUnits
  have c0 : ∀ d (M : GL (Fin d) R), IsUnit (M.val.charpoly.coeff 0) := fun d M =>
    isUnit_of_mul_isUnit_right (det_eq_sign_charpoly_coeff M.val ▸ isUnits_det_units M)
  have h1 : ∀ g A, Y g A → (U g).val.charpoly = (A.map fun a => X - C a).prod * (U' g).val.charpoly := fun g A hA => by
    refine rev_inj (c0 _ _).ne_zero (IsUnit.ne_zero ?_) ?_
    · rw [mul_coeff_zero, coeff_zero_multiset_prod]
      refine (Multiset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one ?_).mul (c0 _ _)
      simpa using hu g A hA
    · rw [rev_mul (monic_multisetProd_X_sub_C _) (charpoly_monic _), reverse_prod_X_sub_C_eq_pp, reverse_charpoly, reverse_charpoly]
      exact e g trivial _ ⟨A, hA, rfl⟩
  obtain rfl : d = m + d' := by
    have := congrArg natDegree (h1 _ _ h0)
    rw [(monic_multisetProd_X_sub_C _).natDegree_mul (charpoly_monic _), natDegree_multiset_prod_X_sub_C_eq_card] at this
    simpa [hm] using this
  exact ⟨d', U, U', fun g hg => Units.ext (c g hg).1, fun g hg => Units.ext (c g hg).2, h1⟩
end PadicSections.G.FunctionFieldLanglands.VirtualRepresentationBasic
