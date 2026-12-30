import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Kronecker.PositivePoint
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.G
open Finset Polynomial ChamberAlternants BasedRingRigidity.K
variable {n : ℕ}
def Top (f : WeightLaurentPolynomials n) (a : WeightLattice n) : Prop := f.coeff a = 1 ∧ ∀ ν, f.coeff ν ≠ 0 → toLex ν ≤ toLex a
theorem co_mul (f g : WeightLaurentPolynomials n) (ν) : (f * g).coeff ν = ∑ b ∈ g.coeff.support, g.coeff b * f.coeff (ν - b) := by
  conv_lhs => rw [eq_sum_coeff_smul_monomial₂ g, mul_sum, co_sum]
  exact sum_congr rfl fun b _ => by rw [mul_smul_comm, coeff_zsmul_laurent, coeff_mul_monomial_weight]
theorem Top.mul {f g : WeightLaurentPolynomials n} {a c} (p : Top f a) (q : Top g c) : Top (f * g) (a + c) := by
  constructor
  · rw [co_mul, sum_eq_single_of_mem c (Finsupp.mem_support_iff.2 (q.1.trans_ne one_ne_zero)) fun b hb d => ?_, add_sub_cancel_right, p.1, q.1, mul_one]
    by_contra z
    have u : toLex a + toLex c - toLex b ≤ toLex a := p.2 _ (right_ne_zero_of_mul z)
    rw [add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos] at u
    exact d (toLex.injective (le_antisymm (q.2 b (Finsupp.mem_support_iff.1 hb)) u))
  · intro ν h
    rw [co_mul] at h
    obtain ⟨b, -, z⟩ := exists_ne_zero_of_sum_ne_zero h
    have := add_le_add (p.2 _ (right_ne_zero_of_mul z)) (q.2 b (left_ne_zero_of_mul z))
    rwa [← toLex_add, sub_add_cancel] at this
theorem Top.one : Top (1 : WeightLaurentPolynomials n) 0 := ⟨coeff_monomial_weight 0 0 |>.trans (if_pos rfl), fun ν h => by
  rw [← monomial_zero_weight, coeff_monomial_weight] at h; rw [← (ite_ne_right_iff.1 h).1]⟩
theorem Top.pow {f : WeightLaurentPolynomials n} {a} (p : Top f a) (k : ℕ) : Top (f ^ k) (k • a) :=
  k.rec (by simpa using Top.one) fun k q => by rw [pow_succ, succ_nsmul]; exact q.mul p
theorem Top.prod {ι : Type} (s : Finset ι) {f : ι → WeightLaurentPolynomials n} {a : ι → WeightLattice n} (p : ∀ i, Top (f i) (a i)) : Top (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Top.one
  | insert i s hi h => rw [prod_insert hi, sum_insert hi]; exact (p i).mul h
theorem ind {f : Fin n → WeightLaurentPolynomials n} {a : WeightLattice n} (p : ∀ i, Top (f i) (a + Pi.single i 1)) (ha : ∑ i, a i + 1 ≠ 0) : AlgebraicIndependent ℤ f := by
  let T : (Fin n →₀ ℕ) → WeightLattice n := fun k => ∑ i, k i • (a + Pi.single i 1)
  have tj : ∀ k j, T k j = (∑ i, (k i : ℤ)) * a j + k j := fun k j => by
    simp [T, mul_add, sum_add_distrib, sum_mul, Pi.single_apply]
  have inj : Function.Injective T := fun k l h => by
    have s : (∑ i, (k i : ℤ)) = ∑ i, (l i : ℤ) := mul_right_cancel₀ ha (by
      simpa only [tj, sum_add_distrib, ← mul_sum, mul_add, mul_one] using congrArg (fun x => ∑ j, x j) h)
    ext j; have := congrFun h j; rw [tj, tj, s] at this; exact_mod_cast add_left_cancel this
  have top : ∀ k : Fin n →₀ ℕ, Top (∏ i, f i ^ k i) (T k) := fun k => .prod _ fun i => (p i).pow _
  refine algebraicIndependent_iff.2 fun Q h => ?_
  by_contra Q0
  obtain ⟨k, hk, mx⟩ := exists_max_image Q.support (fun k => toLex (T k)) (MvPolynomial.support_nonempty.2 Q0)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h
  have := congrArg (fun g : WeightLaurentPolynomials n => g.coeff (T k)) h
  simp only [co_sum, ← Algebra.smul_def, coeff_zsmul_laurent] at this
  rw [sum_eq_single_of_mem k hk fun l hl d => ?_, (top k).1, mul_one] at this
  · exact MvPolynomial.mem_support_iff.1 hk this
  · by_contra z
    exact d (inj (toLex.injective (le_antisymm (mx l hl) ((top l).2 _ (right_ne_zero_of_mul z)))))
theorem alg {f : Fin n → WeightLaurentPolynomials n} (h : AlgebraicIndependent ℤ f) : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range f)) (WeightLaurentPolynomials n) := by
  let t : Fin n → WeightLaurentPolynomials n := fun i => po n (.X i)
  have m : ∀ y ∈ (po n).range, IsAlgebraic (Algebra.adjoin ℤ (Set.range t)) y := by
    rintro _ ⟨g, rfl⟩
    refine isAlgebraic_algebraMap (⟨po n g, ?_⟩ : Algebra.adjoin ℤ (Set.range t))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, (DFunLike.congr_fun (MvPolynomial.aeval_unique (po n).toIntAlgHom) g).symm⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range t)) (WeightLaurentPolynomials n) := ⟨fun y => by
    obtain ⟨k, hk⟩ := clr y
    exact .of_mul ((isUnit_monomial 1).pow k).mem_nonZeroDivisors (m _ (pow_mem (monomial_mem_range_polynomialToLaurent 1 zero_le_one) k)) (m _ (mul_comm y _ ▸ hk))⟩
  exact (h.isTranscendenceBasis_of_trdeg_le_of_finite ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℤ (Set.range t)).trans Cardinal.mk_range_le)).isAlgebraic
variable {A : Type} [CommRing A] {Φ Ψ : A →+* WeightLaurentPolynomials n}
theorem sec (k : ∀ a, Ψ a = 0 → Φ a = 0) {v : Fin n → A} (h : AlgebraicIndependent ℤ fun i => Φ (v i)) :
    ∃ (S : Subalgebra ℤ (WeightLaurentPolynomials n)) (j : S →+* A), Algebra.IsAlgebraic S (WeightLaurentPolynomials n) ∧ Ψ.comp j = algebraMap S _ ∧ Function.Injective (Φ.comp j) := by
  have e : ∀ (Θ : A →+* WeightLaurentPolynomials n) Q, Θ (MvPolynomial.aeval v Q) = MvPolynomial.aeval (R := ℤ) (fun i => Θ (v i)) Q := fun Θ Q =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval v Θ.toIntAlgHom) Q
  have g : AlgebraicIndependent ℤ fun i => Ψ (v i) := algebraicIndependent_iff.2 fun Q z => h.eq_zero_of_aeval_eq_zero Q (by rw [← e, k _ (by rw [e, z])])
  refine ⟨_, (MvPolynomial.aeval v).toRingHom.comp g.aevalEquiv.symm.toRingEquiv.toRingHom, alg g, RingHom.ext fun s => ?_, fun s t z => g.aevalEquiv.symm.injective (h ?_)⟩
  · obtain ⟨Q, rfl⟩ := g.aevalEquiv.surjective s
    rw [g.algebraMap_aevalEquiv, ← e]; simp
  · rw [← e, ← e]; exact z
theorem ker (k : ∀ a, Ψ a = 0 → Φ a = 0) {v : Fin n → A} (h : AlgebraicIndependent ℤ fun i => Φ (v i)) (a : A) (z : Φ a = 0) : Ψ a = 0 := by
  obtain ⟨S, j, al, e, inj⟩ := sec k h
  by_contra c
  obtain ⟨q, q0, hq⟩ := (al.1 (Ψ a)).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero c)
  have := k (q.eval₂ j a) (by rw [hom_eval₂, e]; exact hq)
  rw [hom_eval₂, z, eval₂_at_zero] at this
  exact q0 (inj (this.trans (map_zero _).symm))
theorem rel (k : ∀ a, Ψ a = 0 → Φ a = 0) {v : Fin n → A} (h : AlgebraicIndependent ℤ fun i => Φ (v i)) (y : WeightLaurentPolynomials n) :
    ∃ F : A[X], F.map Φ ≠ 0 ∧ F.eval₂ Ψ y = 0 := by
  obtain ⟨S, j, al, e, inj⟩ := sec k h
  obtain ⟨q, q0, hq⟩ := al.1 y
  exact ⟨q.map j, by rw [Polynomial.map_map]; exact (Polynomial.map_ne_zero_iff inj).2 q0, by rw [eval₂_map, e]; exact hq⟩
end UnramifiedPlaces.BasedRingRigidity.G
