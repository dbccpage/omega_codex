import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.RationalPolynomials
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.PadicIntegers
set_option autoImplicit false
noncomputable section
open Matrix NumberField
namespace ArtinAllFieldsLemmas.RationalPolynomialFunctions

theorem exists_int_poly {σ : Type} (P : MvPolynomial σ ℚ) : ∃ (M : ℕ) (Q : MvPolynomial σ ℤ), M ≠ 0 ∧
    ∀ a : σ → ℂ, MvPolynomial.aeval a Q = (M : ℂ) * MvPolynomial.aeval a P := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, MvPolynomial.C q.num, q.den_nz, fun a => ?_⟩
    simp only [MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    rw [← Rat.cast_natCast q.den, ← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num, Rat.cast_intCast, ← eq_intCast (MvPolynomial.C (σ := σ)) q.num, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  | add p q hp hq =>
    obtain ⟨M, Q, hM, h⟩ := hp
    obtain ⟨M', Q', hM', h'⟩ := hq
    refine ⟨M * M', MvPolynomial.C (M' : ℤ) * Q + MvPolynomial.C (M : ℤ) * Q', mul_ne_zero hM hM', fun a => ?_⟩
    simp [h, h']; ring
  | mul_X p i hp =>
    obtain ⟨M, Q, hM, h⟩ := hp
    exact ⟨M, Q * MvPolynomial.X i, hM, fun a => by simp [h]; ring⟩

section
variable {O : Type} [CommRing O] (ι : O →+* ℂ) (p : ℕ)

def IsCongruentToIdentity {κ : Type} [DecidableEq κ] (b : ℕ) (x : Matrix κ κ ℂ) : Prop :=
  ∀ i j, ∃ o : O, x i j = (if i = j then 1 else 0) + (p : ℂ) ^ b * ι o

theorem IsCongruentToIdentity.quot {κ : Type} [DecidableEq κ] {b : ℕ} {x : Matrix κ κ ℂ} (h : IsCongruentToIdentity ι p b x) :
    ∃ X : Matrix κ κ O, X.map ι = x ∧ X.map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ b})) = 1 := by
  choose o ho using h
  refine ⟨Matrix.of fun i j => (if i = j then 1 else 0) + (p : O) ^ b * o i j, ?_, ?_⟩
  · ext i j; simp [ho i j, apply_ite ι]
  · ext i j
    have : Ideal.Quotient.mk (Ideal.span {(p : O) ^ b}) ((p : O) ^ b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    simp only [Matrix.map_apply, Matrix.of_apply, map_add, map_mul, this, zero_mul, add_zero, Matrix.one_apply,
      apply_ite (Ideal.Quotient.mk (Ideal.span {(p : O) ^ b})), map_one, map_zero]

theorem sub_mem_span {q a c : O}
    (h : Ideal.Quotient.mk (Ideal.span {q}) a = Ideal.Quotient.mk (Ideal.span {q}) c) : ∃ o, a = c + q * o := by
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  exact ⟨o, by rw [← ho]; ring⟩

theorem RatPol.cong {N : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] O] {f : GL (Fin N) ℂ → ℂ} (hf : RatPol f) :
    ∃ m : ℕ, ∀ b, m ≤ b → ∀ x : GL (Fin N) ℂ, IsCongruentToIdentity ι p b x.val → IsCongruentToIdentity ι p b (x⁻¹).val →
      ∃ o : O, f x = f 1 + (p : ℂ) ^ (b - m) * ι o := by
  obtain ⟨D, P, hP⟩ := hf
  obtain ⟨M, Q, hM, hQ⟩ := exists_int_poly P
  obtain ⟨m, M', hM', hMM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM p hp.out.ne_one
  refine ⟨m, fun b hb x hx hx' => ?_⟩
  obtain ⟨X, hX, hXq⟩ := hx.quot ι p
  obtain ⟨Y, hY, hYq⟩ := hx'.quot ι p
  let u : O := MvPolynomial.aeval (fun z => X z.1 z.2) Q * Y.det ^ D
  let u₁ : O := MvPolynomial.aeval (fun z => (1 : Matrix (Fin N) (Fin N) O) z.1 z.2) Q
  let π := Ideal.Quotient.mk (Ideal.span {(p : O) ^ b})
  obtain ⟨o, ho⟩ : ∃ o, u = u₁ + (p : O) ^ b * o := by
    refine sub_mem_span ?_
    have hev : ∀ Z : Matrix (Fin N) (Fin N) O, Z.map π = 1 →
        π (MvPolynomial.aeval (fun z => Z z.1 z.2) Q) = MvPolynomial.aeval (fun z : Fin N × Fin N =>
          (1 : Matrix (Fin N) (Fin N) (O ⧸ Ideal.span {(p : O) ^ b})) z.1 z.2) Q := fun Z hZ => by
      show π.toIntAlgHom (MvPolynomial.aeval _ Q) = _
      rw [MvPolynomial.comp_aeval_apply, ← hZ]
      rfl
    rw [map_mul, hev X hXq, hev 1 (Matrix.map_one _ (map_zero _) (map_one _)), map_pow, RingHom.map_det,
      RingHom.mapMatrix_apply, hYq, Matrix.det_one, one_pow, mul_one]
  have hι : ∀ Z : Matrix (Fin N) (Fin N) O, ι (MvPolynomial.aeval (fun z => Z z.1 z.2) Q) =
      (M : ℂ) * MvPolynomial.aeval (fun z : Fin N × Fin N => Z.map ι z.1 z.2) P := fun Z => by
    rw [← hQ]
    show ι.toIntAlgHom (MvPolynomial.aeval _ Q) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have h1 : ι u₁ = (M : ℂ) * f 1 := by
    rw [hι, Matrix.map_one _ (map_zero _) (map_one _)]
    have := hP 1
    simp only [Units.val_one, Matrix.det_one, one_pow, mul_one] at this
    rw [this]
  have h2 : ι u = (M : ℂ) * f x := by
    rw [map_mul, hι, hX, map_pow, RingHom.map_det, RingHom.mapMatrix_apply, hY, ← hP, mul_assoc, mul_assoc, ← mul_pow,
      ← Matrix.det_mul, x.mul_inv, Matrix.det_one, one_pow, mul_one]
  obtain ⟨w, hw⟩ : IsUnit ((M' : ℕ) : O) := by
    have : IsUnit ((M' : ℕ) : ℤ_[p]) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((hp.out.coprime_iff_not_dvd).2 hM'))
    simpa using this.map (algebraMap ℤ_[p] O)
  refine ⟨(w⁻¹ : Oˣ) * o, ?_⟩
  have hp0 : (p : ℂ) ^ m * ι (w : O) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (w.isUnit.map ι).ne_zero
  refine mul_left_cancel₀ hp0 ?_
  have e := congrArg ι ho
  rw [map_add, h1, h2, map_mul, map_pow, map_natCast, hMM, Nat.cast_mul, Nat.cast_pow, ← map_natCast ι M', ← hw] at e
  rw [e, mul_add, map_mul]
  have h3 : ι (w : O) * ι ((w⁻¹ : Oˣ) : O) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  conv_lhs => rw [← Nat.add_sub_of_le hb, pow_add]
  linear_combination ((-(p : ℂ) ^ m * (p : ℂ) ^ (b - m) * ι o)) * h3

theorem IsCongruentToIdentity.mono {κ : Type} [DecidableEq κ] {b b' : ℕ} (h : b' ≤ b) {x : Matrix κ κ ℂ} (hx : IsCongruentToIdentity ι p b x) :
    IsCongruentToIdentity ι p b' x := fun i j => by
  obtain ⟨o, ho⟩ := hx i j
  exact ⟨(p : O) ^ (b - b') * o, by rw [ho, map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩

end

section
variable {C : Type} [Fintype C] [DecidableEq C] (d d' : C → ℕ)

abbrev Idx : Type := ∀ i, Fin (d i) × Fin (d' i)

def kr : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ × Matrix (Fin (d' i)) (Fin (d' i)) ℂ) →*
    Matrix (Idx d d') (Idx d d') ℂ where
  toFun A := Matrix.of fun p q => ∏ i, (A i).1 (p i).1 (q i).1 * (A i).2 (p i).2 (q i).2
  map_one' := by
    ext p q
    simp only [Matrix.of_apply, Pi.one_apply, Prod.fst_one, Prod.snd_one, Matrix.one_apply]
    by_cases h : p = q
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (p i).1 = (q i).1
      · rw [if_neg fun h2 => hi (Prod.ext h1 h2), mul_zero]
      · rw [if_neg h1, zero_mul]
  map_mul' A B := by
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_apply, Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun i (s : Fin (d i) × Fin (d' i)) =>
      (A i).1 (p i).1 s.1 * (A i).2 (p i).2 s.2 * ((B i).1 s.1 (q i).1 * (B i).2 s.2 (q i).2)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem kroneckerFamily_apply (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ × Matrix (Fin (d' i)) (Fin (d' i)) ℂ) (p q : Idx d d') :
    kr d d' A p q = ∏ i, (A i).1 (p i).1 (q i).1 * (A i).2 (p i).2 (q i).2 := rfl

theorem IsCongruentToIdentity.kr {O : Type} [CommRing O] (ι : O →+* ℂ) (p : ℕ) (b : ℕ)
    {A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ × Matrix (Fin (d' i)) (Fin (d' i)) ℂ}
    (h : ∀ i, IsCongruentToIdentity ι p b (A i).1 ∧ IsCongruentToIdentity ι p b (A i).2) : IsCongruentToIdentity ι p b (kr d d' A) := by
  choose X hX hXq using fun i => (h i).1.quot ι p
  choose Y hY hYq using fun i => (h i).2.quot ι p
  intro s t
  let π := Ideal.Quotient.mk (Ideal.span {(p : O) ^ b})
  let c : O := ∏ i, X i (s i).1 (t i).1 * Y i (s i).2 (t i).2
  obtain ⟨o, ho⟩ : ∃ o, c = (if s = t then 1 else 0) + (p : O) ^ b * o := by
    refine sub_mem_span ?_
    have hx : ∀ i a a', π (X i a a') = if a = a' then 1 else 0 := fun i a a' => by
      have := congrFun₂ (hXq i) a a'; simpa [Matrix.one_apply] using this
    have hy : ∀ i a a', π (Y i a a') = if a = a' then 1 else 0 := fun i a a' => by
      have := congrFun₂ (hYq i) a a'; simpa [Matrix.one_apply] using this
    show π c = π _
    rw [apply_ite π, map_one, map_zero, map_prod]
    simp only [map_mul, hx, hy]
    split_ifs with hst
    · simp [hst]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases h1 : (s i).1 = (t i).1
      · rw [if_neg fun h2 => hi (Prod.ext h1 h2), mul_zero]
      · rw [if_neg h1, zero_mul]
  refine ⟨o, ?_⟩
  have e := congrArg ι ho
  rw [map_add, apply_ite ι, map_one, map_zero, map_mul, map_pow, map_natCast, map_prod] at e
  rw [← e, kroneckerFamily_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [map_mul, ← hX i, ← hY i]; rfl

end

theorem prod_embeddings_eq_prod_places {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {α : Type} [CommMonoid α]
    (f : (E →+* ℂ) → α) : ∏ τ, f τ = ∏ i : AutomorphicRepresentationsGL.CP E, f (AutomorphicRepresentationsGL.coE i) * f (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) := by
  classical
  let g : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → (E →+* ℂ) := Sum.elim AutomorphicRepresentationsGL.coE fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)
  have hne : ∀ i j : AutomorphicRepresentationsGL.CP E, AutomorphicRepresentationsGL.coE i ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE j) := fun i j h => by
    have h' : i.1 = j.1 := InfinitePlace.eq_of_embedding_eq_conjugate E h
    refine InfinitePlace.isComplex_iff.1 j.2 ?_
    rw [ComplexEmbedding.isReal_iff]
    have : AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE j := by rw [Subtype.ext h']
    exact (this ▸ h).symm
  have hb : Function.Bijective g := by
    constructor
    · rintro (i | i) (j | j) h
      · exact congrArg _ (Subtype.ext (InfinitePlace.embedding_injective E h))
      · exact absurd h (hne i j)
      · exact absurd h.symm (hne j i)
      · exact congrArg _ (Subtype.ext (InfinitePlace.conjugate_embedding_injective E h))
    · intro τ
      let i : AutomorphicRepresentationsGL.CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
      rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding i.1) with h | h
      · exact ⟨Sum.inl i, h⟩
      · exact ⟨Sum.inr i, h⟩
  rw [← hb.prod_comp f, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rfl

end ArtinAllFieldsLemmas.RationalPolynomialFunctions
