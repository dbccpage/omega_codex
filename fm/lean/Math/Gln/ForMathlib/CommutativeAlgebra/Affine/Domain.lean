import Gln.ForMathlib.Field.Point.Specialization
import Gln.ForMathlib.Polynomial.Divisibility.Relations

open MvPolynomial Set

universe u v

variable {k : Type u} {ι : Type v} {L : Type*} [Field k] [Field L] [Algebra k L]

theorem Size.ker_aeval_residueField (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    RingHom.ker (aeval (R := k) fun i ↦ algebraMap
      (MvPolynomial ι k) q.ResidueField (X i)) = q := by
  have eval_eq := aeval_unique (IsScalarTower.toAlgHom k (MvPolynomial ι k) q.ResidueField)
  exact (congrArg RingHom.ker eval_eq.symm).trans q.ker_algebraMap_residueField

open IntermediateField in
theorem Ideal.exists_ker_aeval_eq (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    ∃ (K : Type (max u v)) (_ : Field K)
    (_ : Algebra k K) (w : ι → K), adjoin k (range w) = ⊤ ∧ RingHom.ker (aeval w) = q := by
  let ξ (i) := algebraMap (MvPolynomial ι k) q.ResidueField (X i)
  refine ⟨adjoin k (range ξ), _, _, _, adjoin_range_coord_eq_top k ξ, Ideal.ext fun P ↦ ?_⟩
  rw [RingHom.mem_ker, ← map_eq_zero (adjoin k (range ξ)).val, comp_aeval_apply]
  exact Ideal.ext_iff.1 (Size.ker_aeval_residueField q) P

theorem MvPolynomial.exists_ker_mem_minimalPrimes {I : Ideal (MvPolynomial ι k)} {y : ι → L}
    (zero : I ≤ RingHom.ker (aeval y)) :
      ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K) (w : ι → K),
      IntermediateField.adjoin k (range w) = ⊤ ∧ RingHom.ker (aeval w) ∈ I.minimalPrimes ∧
        SpecializesOver k w y := by
  have := RingHom.ker_isPrime (aeval (R := k) y)
  obtain ⟨q, minimal, le : q ≤ RingHom.ker (aeval y)⟩ := Ideal.exists_minimalPrimes_le zero
  have := minimal.isPrime
  obtain ⟨K, _, _, w, top, rfl⟩ := q.exists_ker_aeval_eq
  exact ⟨K, _, _, w, top, minimal, le⟩

theorem AlgebraicIndependent.exists_ker_aeval_eq [IsAlgClosed L] {t : ι → L}
    (ht : AlgebraicIndependent k t)
    (J : Ideal (MvPolynomial ι k)) [J.IsPrime] : ∃ z : ι → L, RingHom.ker (aeval z) = J ∧
      ∃ T : Set ι, EqOn z t T ∧ ∀ i, IsAlgebraic
        (Algebra.adjoin k (range fun j : T ↦ t j)) (z i) := by
  obtain ⟨K, _, _, w, top, rfl⟩ := J.exists_ker_aeval_eq
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k w
  obtain ⟨φ, hφ⟩ := basis.exists_algHom_comp_eq (ht.comp ((↑) : T → ι) Subtype.val_injective)
  have values (j : T) : φ (w j) = t j := congrFun hφ j
  exact ⟨φ ∘ w, le_antisymm (SpecializesOver.of_injective w φ φ.injective)
    (SpecializesOver.algHom_comp w φ), T,
    Subtype.forall.1 values, fun i ↦ basis.isAlgebraic_apply φ _
      (by simp [values, Algebra.mem_adjoin_of_mem]) _⟩

variable {A : Type*} [CommRing A]

inductive Ideal.IsIteratedSection : List A → Ideal A → Prop
  | nil (q) : IsIteratedSection [] q
  | cons {l p q f} (cut : IsIteratedSection l p) (prime : p.IsPrime) (le : p ≤ q) (notMem : f ∉ p)
    (mem : f ∈ q) : IsIteratedSection (f :: l) q

theorem Ideal.IsIteratedSection.length_le_height {l : List A} {q : Ideal A}
    (cut : q.IsIteratedSection l) (hq : q.IsPrime) : l.length ≤ q.height := by
  induction cut with
  | nil q => simp
  | @cons l p q f _ prime le notMem mem ih =>
    have lt : p < q := lt_of_le_not_ge le fun ge ↦ notMem (ge mem)
    grw [List.length_cons, Nat.cast_succ, ih prime, Ideal.height_add_one_le_of_lt_of_isPrime lt]

theorem LTSeries.exists_isIteratedSection [IsNoetherianRing A] {f : ι → A}
    (p : LTSeries (PrimeSpectrum A))
    (minimal : p.last.asIdeal ∈ (Ideal.span (.range f)).minimalPrimes) {l : List ι}
    (cut : p.head.asIdeal.IsIteratedSection (l.map f)) : ∃ l' : List ι,
      l'.length = l.length + p.length ∧ p.last.asIdeal.IsIteratedSection (l'.map f) := by
  induction length : p.length generalizing p l with
  | zero => exact ⟨l, rfl, by rwa [show p.last = p.head from congrArg p (Fin.ext length)]⟩
  | succ n ih =>
  have lt : p.head < p.last := p.strictMono (Fin.pos_iff_ne_zero.2 (by simp [length]))
  obtain ⟨_, ⟨i, rfl⟩, notMem⟩ :=
    not_subset.1 fun solves ↦ lt.not_ge (minimal.2 ⟨p.head.isPrime, Ideal.span_le.2 solves⟩ lt.le)
  obtain ⟨p', mem : f i ∈ (p' 1).asIdeal, _, head : p.head = p'.head, last : p.last = p'.last⟩ :=
    PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last p (minimal.le (Ideal.subset_span ⟨i, rfl⟩))
  let rest := p'.tail (by omega)
  have second : rest.head.asIdeal.IsIteratedSection ((i :: l).map f) := by
    rw [head] at cut notMem
    simpa [rest] using cut.cons p'.head.isPrime (p'.head_le 1) notMem mem
  have longer := ih rest (by simpa [rest, ← last]) second (by grind [RelSeries.tail_length])
  simpa [rest, last, add_assoc, add_comm 1] using longer
