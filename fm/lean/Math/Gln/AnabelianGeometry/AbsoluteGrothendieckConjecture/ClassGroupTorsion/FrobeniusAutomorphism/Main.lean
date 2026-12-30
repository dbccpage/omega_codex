import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
noncomputable section

theorem fr_pow {E : Type} [Field E] (T : E ≃+* E) (n : ℕ) : ⇑(T ^ n) = T^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => funext y; rw [pow_succ, RingAut.mul_apply, ih]; rfl

def frPer {E : Type} [Field E] (T : E ≃+* E) : Subfield E where
  carrier := {y | y ∈ Function.periodicPts T}
  zero_mem' := Function.mk_mem_periodicPts one_pos (map_zero T)
  one_mem' := Function.mk_mem_periodicPts one_pos (map_one T)
  add_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨n, hn, hb⟩ => ⟨m * n, Nat.mul_pos hm hn, by
    have h1 : (T ^ (m * n)) a = a := by rw [fr_pow]; exact (ha.mul_const n).eq
    have h2 : (T ^ (m * n)) b = b := by rw [fr_pow]; exact (hb.const_mul m).eq
    show T^[m * n] (a + b) = a + b
    rw [← fr_pow, map_add, h1, h2]⟩
  mul_mem' := fun {a b} ⟨m, hm, ha⟩ ⟨n, hn, hb⟩ => ⟨m * n, Nat.mul_pos hm hn, by
    have h1 : (T ^ (m * n)) a = a := by rw [fr_pow]; exact (ha.mul_const n).eq
    have h2 : (T ^ (m * n)) b = b := by rw [fr_pow]; exact (hb.const_mul m).eq
    show T^[m * n] (a * b) = a * b
    rw [← fr_pow, map_mul, h1, h2]⟩
  neg_mem' := fun {a} ⟨m, hm, ha⟩ => ⟨m, hm, by
    have h1 : (T ^ m) a = a := by rw [fr_pow]; exact ha.eq
    show T^[m] (-a) = -a
    rw [← fr_pow, map_neg, h1]⟩
  inv_mem' := fun a ⟨m, hm, ha⟩ => ⟨m, hm, by
    have h1 : (T ^ m) a = a := by rw [fr_pow]; exact ha.eq
    show T^[m] a⁻¹ = a⁻¹
    rw [← fr_pow, map_inv₀, h1]⟩

theorem fr_common {E : Type} [Field E] (T : E ≃+* E) (S : Finset E) (h : ∀ y ∈ S, y ∈ frPer T) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ y ∈ S, (T ^ n) y = y := by
  choose! m hm hm2 using h
  exact ⟨∏ y ∈ S, m y, Finset.prod_pos hm, fun y hy => by
    rw [fr_pow]; exact ((hm2 y hy).trans_dvd (Finset.dvd_prod_of_mem m hy)).eq⟩

theorem fr_root {E : Type} [Field E] (T : E ≃+* E) {P : E[X]} (h0 : P ≠ 0) (hc : ∀ i : ℕ, P.coeff i ∈ frPer T)
    {y : E} (hy : P.IsRoot y) : y ∈ frPer T := by
  classical
  obtain ⟨n, hn, hP⟩ := fr_common T P.coeffs fun c hc' => by
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hc'
    exact hc i
  have hmap : P.map (T ^ n).toRingHom = P := by
    ext i
    rw [coeff_map]
    by_cases h : P.coeff i = 0
    · rw [h, map_zero]
    · exact hP _ (coeff_mem_coeffs h)
  have hm : Set.MapsTo (T ^ n) {z | P.IsRoot z} {z | P.IsRoot z} := fun z hz => by
    have h := IsRoot.map (f := (T ^ n).toRingHom) hz
    rwa [hmap] at h
  have := (finite_setOfPred_isRoot h0).to_subtype
  obtain ⟨m, hm0, h⟩ := (hm.restrict_inj.2 (T ^ n).injective.injOn).mem_periodicPts ⟨y, hy⟩
  refine ⟨n * m, Nat.mul_pos hn hm0, ?_⟩
  have h2 := congrArg Subtype.val h.eq
  rw [Set.MapsTo.iterate_restrict, Set.MapsTo.val_restrict_apply] at h2
  show T^[n * m] y = y
  rw [Function.iterate_mul, ← fr_pow]
  exact h2

theorem fr_alg {A E : Type} [Field A] [Field E] [Algebra A E] (T : E ≃+* E)
    (h : ∀ a : A, algebraMap A E a ∈ frPer T) {y : E} (hy : IsIntegral A y) : y ∈ frPer T :=
  fr_root T (P := (minpoly A y).map (algebraMap A E)) (Polynomial.map_ne_zero (minpoly.ne_zero hy))
    (fun i => by rw [coeff_map]; exact h _) (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])

theorem fr : FrobeniusStatement := by
  intro l _ F _ _ _ _ _ S
  classical
  let τ : RatFunc (Fb l) ≃+* RatFunc (Fb l) :=
    IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (frobeniusEquiv (Fb l) l))
  have : IsAlgClosure (RatFunc (Fb l)) (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans _ F _⟩
  let T : AlgebraicClosure F ≃+* AlgebraicClosure F := IsAlgClosure.equivOfEquiv _ _ τ
  let i := algebraMap (RatFunc (Fb l)) (AlgebraicClosure F)
  let j := algebraMap F (AlgebraicClosure F)
  have hij : ∀ c, j (algebraMap (RatFunc (Fb l)) F c) = i c := fun c => (IsScalarTower.algebraMap_apply _ _ _ c).symm
  have hT : ∀ c, T (i c) = i (τ c) := fun c => IsAlgClosure.equivOfEquiv_algebraMap _ _ τ c
  have hτ : ∀ q : (Fb l)[X], τ (algebraMap _ _ q) = algebraMap _ _ (q.map (frobeniusEquiv (Fb l) l).toRingHom) :=
    fun q => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ q
  have hX : T (i RatFunc.X) = i RatFunc.X := by
    rw [hT, ← RatFunc.algebraMap_X, hτ, Polynomial.map_X]
  have hC : ∀ c : Fb l, T (i (RatFunc.C c)) = i (RatFunc.C (c ^ l)) := fun c => by
    rw [hT, ← RatFunc.algebraMap_C, hτ, Polynomial.map_C, RatFunc.algebraMap_C]; rfl
  have hCn : ∀ (n : ℕ) (c : Fb l), (T ^ n) (i (RatFunc.C c)) = i (RatFunc.C (c ^ l ^ n)) := by
    intro n
    induction n with
    | zero => intro c; simp
    | succ n ih => intro c; rw [pow_succ, RingAut.mul_apply, hC, ih, ← pow_mul, ← pow_succ']
  have hper0 : ∀ c : Fb l, c ∈ frPer (frobeniusEquiv (Fb l) l) := fun c =>
    fr_alg (A := ZMod l) _ (fun a => by
      obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [map_natCast]; exact natCast_mem _ n) (Algebra.IsIntegral.isIntegral c)
  have hper1 : ∀ c : Fb l, i (RatFunc.C c) ∈ frPer T := fun c => by
    obtain ⟨m, hm, h⟩ := hper0 c
    refine ⟨m, hm, ((congrFun (fr_pow T m) _).symm.trans (hCn m c)).trans ?_⟩
    have h2 : (frobenius (Fb l) l)^[m] c = c := h.eq
    rw [iterate_frobenius] at h2
    rw [h2]
  have hper2 : ∀ q : (Fb l)[X], i (algebraMap _ _ q) ∈ frPer T := fun q => by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact mul_mem (hper1 c) (pow_mem (Function.mk_mem_periodicPts one_pos hX) n)
  have hper3 : ∀ c, i c ∈ frPer T := fun c => by
    rw [← RatFunc.num_div_denom c, map_div₀]
    exact div_mem (hper2 _) (hper2 _)
  have hper : ∀ y, y ∈ frPer T := fun y => fr_alg (A := RatFunc (Fb l)) T hper3 (Algebra.IsIntegral.isIntegral y)
  let b := Module.finBasis (RatFunc (Fb l)) F
  obtain ⟨n, hn, hfix⟩ := fr_common T ((S ∪ Finset.univ.image b).image j) fun y _ => hper y
  have hTi : ∀ (m : ℕ) c, (T ^ m) (i c) = i ((τ ^ m) c) := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih => intro c; rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, hT, ih]
  have hin : ∀ y : F, ∃ z : F, j z = (T ^ n) (j y) := fun y => by
    refine ⟨∑ a, (τ ^ n) (b.repr y a) • b a, ?_⟩
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, Algebra.smul_def, map_mul, hij, hTi]
    exact Finset.sum_congr rfl fun a _ => by rw [hfix (j (b a)) (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (by simp)))]
  choose s hs using hin
  have hj : Function.Injective j := j.injective
  let s0 : F →+* F :=
    { toFun := s
      map_one' := hj (by rw [hs, map_one, map_one])
      map_mul' := fun a c => hj (by rw [hs, map_mul, map_mul, map_mul, hs, hs])
      map_zero' := hj (by rw [hs, map_zero, map_zero])
      map_add' := fun a c => hj (by rw [hs, map_add, map_add, map_add, hs, hs]) }
  have hit : ∀ (m : ℕ) (y : F), j (s^[m] y) = (T ^ n)^[m] (j y) := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hs, ih]
  have hp : ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ s^[m] y = y := fun y => by
    obtain ⟨m, hm, h⟩ := hper (j y)
    refine ⟨m, hm, hj ((hit m y).trans ?_)⟩
    have h2 : T^[n * m] (j y) = j y := (h.const_mul n).eq
    rw [Function.iterate_mul, ← fr_pow] at h2
    exact h2
  have hsurj : Function.Surjective s0 := fun y => by
    obtain ⟨m, hm, h⟩ := hp y
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨s^[m] y, by rw [Function.iterate_succ_apply'] at h; exact h⟩
  refine ⟨n, RingEquiv.ofBijective s0 ⟨s0.injective, hsurj⟩, hn, fun c => hj ?_, hj ?_, fun t ht => hj ?_, fun y => ?_⟩
  · refine (hs _).trans ?_
    rw [IsScalarTower.algebraMap_apply (Fb l) (RatFunc (Fb l)) F, IsScalarTower.algebraMap_apply (Fb l) (RatFunc (Fb l)) F,
      hij, hij]
    exact hCn n c
  · refine (hs _).trans ?_
    rw [hij, fr_pow]
    exact (Function.IsFixedPt.iterate hX n).eq
  · exact (hs _).trans (hfix _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ ht)))
  · simp only [fr_pow]
    exact hp y

end
end AbsoluteGrothendieck.ClassGroupPTorsion
