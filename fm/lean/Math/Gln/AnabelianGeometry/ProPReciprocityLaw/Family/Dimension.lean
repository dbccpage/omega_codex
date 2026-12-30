import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Nulls

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open MvPolynomial

variable {σ k : Type} [Field k] {S T : Set (σ → k)} {r : ℕ}

theorem hasDimLE_empty : HasDimLE (∅ : Set (σ → k)) r := fun _ => ⟨1, one_ne_zero, by simp⟩

theorem HasDimLE.mono (h : HasDimLE T r) (hST : S ⊆ T) : HasDimLE S r := fun I =>
  (h I).imp fun _ hf => ⟨hf.1, fun x hx => hf.2 x (hST hx)⟩

theorem HasDimLE.of_le {r' : ℕ} (h : HasDimLE S r) (hr : r ≤ r') : HasDimLE S r' := by
  intro I
  have hr' := Nat.succ_le_succ hr
  obtain ⟨f, hf, hS⟩ := h (I ∘ Fin.castLE hr')
  refine ⟨rename (Fin.castLE hr') f, ?_, fun x hx => ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective _ (Fin.castLE_injective hr'))).2 hf
  · rw [eval_rename]
    exact hS x hx

theorem HasDimLE.union (hS : HasDimLE S r) (hT : HasDimLE T r) : HasDimLE (S ∪ T) r := by
  intro I
  obtain ⟨f, hf, hS⟩ := hS I
  obtain ⟨f', hf', hT⟩ := hT I
  exact ⟨f * f', mul_ne_zero hf hf', fun x hx => by simpa using hx.imp (hS x) (hT x)⟩

theorem hasDimLE_iUnion {ι : Type} [Finite ι] {S : ι → Set (σ → k)} (h : ∀ i, HasDimLE (S i) r) :
    HasDimLE (⋃ i, S i) r := by
  intro I
  have := Fintype.ofFinite ι
  choose f hf hS using fun i => h i I
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => hf i, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hS i x hi)

theorem HasDimLE.not_algebraicIndependent (h : HasDimLE S r) {A : Type} [CommRing A] [Algebra k A]
    {x : σ → A} (hx : ∀ f ∈ vanishingIdeal k S, aeval x f = 0) (I : Fin (r + 1) → σ) :
    ¬AlgebraicIndependent k (x ∘ I) := by
  intro hI
  obtain ⟨f, hf, hS⟩ := h I
  refine hf (hI.eq_zero_of_aeval_eq_zero f ?_)
  rw [← aeval_rename]
  exact hx _ fun y hy => by rw [aeval_rename]; exact hS y hy

def Dimension.genericPoint (P : Ideal (MvPolynomial σ k)) (i : σ) : MvPolynomial σ k ⧸ P :=
  Ideal.Quotient.mk P (X i)

open Dimension

@[simp]
theorem Dimension.aeval_genericPoint (P : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k) :
    aeval (Dimension.genericPoint P) f = Ideal.Quotient.mk P f :=
  DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k P)).symm f

theorem Dimension.algebraicIndependent_genericPoint_iff {ι : Type} (P : Ideal (MvPolynomial σ k))
    (I : ι → σ) :
    AlgebraicIndependent k (Dimension.genericPoint P ∘ I) ↔ ∀ f, rename I f ∈ P → f = 0 := by
  simp only [algebraicIndependent_iff, ← aeval_rename, aeval_genericPoint,
    Ideal.Quotient.eq_zero_iff_mem]

theorem hasDimLE_of_primes (h : ∀ P : Ideal (MvPolynomial σ k), P.IsPrime → vanishingIdeal k S ≤ P →
    ∀ I : Fin (r + 1) → σ, ¬AlgebraicIndependent k (Dimension.genericPoint P ∘ I)) :
    HasDimLE S r := by
  intro I
  by_contra hI
  obtain ⟨P, hP, hle, hdisj⟩ := (vanishingIdeal k S).exists_le_prime_disjoint
    ((nonZeroDivisors (MvPolynomial (Fin (r + 1)) k)).map (rename (R := k) I)) (by
      rw [Set.disjoint_right]
      rintro _ ⟨f, hf, rfl⟩ hS
      exact hI ⟨f, nonZeroDivisors.ne_zero hf, fun x hx => by rw [← eval_rename]; exact hS x hx⟩)
  refine h P hP hle I ((algebraicIndependent_genericPoint_iff P I).2 fun f hf => ?_)
  by_contra hf0
  exact Set.disjoint_left.1 hdisj hf ⟨f, mem_nonZeroDivisors_of_ne_zero hf0, rfl⟩

theorem hasDimLE_of_fields (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (x : σ → K),
    (∀ f ∈ vanishingIdeal k S, aeval x f = 0) →
      ∀ I : Fin (r + 1) → σ, ¬AlgebraicIndependent k (x ∘ I)) : HasDimLE S r := by
  have embed (A : Type) [CommRing A] [IsDomain A] [Algebra k A] :
      ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K) (φ : A →ₐ[k] K),
        Function.Injective φ :=
    ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, inferInstance,
      (IsScalarTower.toAlgHom k (FractionRing A) _).comp (IsScalarTower.toAlgHom k A _),
      (algebraMap (FractionRing A) (AlgebraicClosure (FractionRing A))).injective.comp
        (IsFractionRing.injective A (FractionRing A))⟩
  refine hasDimLE_of_primes fun P hP hle I hI => ?_
  obtain ⟨K, _, _, _, φ, hφ⟩ := embed (MvPolynomial σ k ⧸ P)
  refine h K (fun i => φ (Dimension.genericPoint P i)) (fun f hf => ?_) I (hI.map' hφ)
  rw [← comp_aeval_apply, aeval_genericPoint, Ideal.Quotient.eq_zero_iff_mem.2 (hle hf), map_zero]

theorem HasDimLE.trdeg_le (h : HasDimLE S r) {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
    {x : σ → A} (hx : ∀ f ∈ vanishingIdeal k S, aeval x f = 0)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A] : Algebra.trdeg k A ≤ r := by
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  rw [← ht.cardinalMk_eq_trdeg]
  by_contra! hlt
  obtain ⟨j⟩ : Nonempty (Fin (r + 1) ↪ t) := by
    rw [← Cardinal.le_def, Cardinal.mk_fin]
    exact_mod_cast Cardinal.add_one_le_of_lt hlt
  choose I hI using fun i => hsub (j i).2
  refine h.not_algebraicIndependent hx I ?_
  rw [show x ∘ I = Subtype.val ∘ j from _root_.funext hI]
  exact ht.1.comp j j.injective

theorem hasDimLE_iff_trdeg_le : HasDimLE S r ↔ ∀ P : Ideal (MvPolynomial σ k), P.IsPrime →
    vanishingIdeal k S ≤ P → Algebra.trdeg k (MvPolynomial σ k ⧸ P) ≤ r := by
  refine ⟨fun h P hP hle => ?_, fun h => hasDimLE_of_primes fun P hP hle I hI => ?_⟩
  · have algebraic (A : Type) [CommRing A] [IsDomain A] [Algebra k A] (x : σ → A)
        (hx : Function.Surjective (aeval (R := k) x)) :
        Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A :=
      ⟨fun a => isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range x))
        ⟨a, by rw [Algebra.adjoin_range_eq_range_aeval]; exact hx a⟩⟩
    have := algebraic _ (Dimension.genericPoint P) fun a => by
      simpa using Ideal.Quotient.mk_surjective a
    exact h.trdeg_le (x := Dimension.genericPoint P) fun f hf => by
      simpa using Ideal.Quotient.eq_zero_iff_mem.2 (hle hf)
  · have := hI.cardinalMk_le_trdeg.trans (h P hP hle)
    rw [Cardinal.mk_fin, Nat.cast_le] at this
    omega

theorem Dimension.add_one_le_trdeg {ι A B : Type} [CommRing A] [IsDomain A] [Algebra k A]
    [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) {x : ι → A} (hx : AlgebraicIndependent k (φ ∘ x))
    {a : A} (ha : a ≠ 0) (hφ : φ a = 0) : Cardinal.mk ι + 1 ≤ Algebra.trdeg k A := by
  rw [← Cardinal.mk_option]
  refine (((hx.of_comp φ).option_iff_transcendental a).2 fun halg => ?_).cardinalMk_le_trdeg
  obtain ⟨⟨b, hb⟩, hb0, c, hc⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  obtain ⟨f, rfl⟩ : ∃ f : MvPolynomial ι k, aeval x f = b :=
    (Algebra.adjoin_range_eq_range_aeval k x).le hb
  obtain rfl : f = 0 := hx.eq_zero_of_aeval_eq_zero f <| by
    rw [Function.comp_def, ← comp_aeval_apply, show aeval x f = a * c from hc, map_mul, hφ, zero_mul]
  exact hb0 (Subtype.ext (map_zero (aeval x)))

theorem HasDimLE.cut (h : HasDimLE S (r + 1)) {f : MvPolynomial σ k}
    (hf : ∀ P ∈ (vanishingIdeal k S).minimalPrimes, f ∉ P) :
    HasDimLE {x ∈ S | eval x f = 0} r := by
  refine hasDimLE_of_primes fun Q hQ hle I hI => ?_
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal k S) (J := Q)
    fun f' hf' => hle fun x hx => hf' x hx.1
  have hprime : P.IsPrime := hP.1.1
  have := (add_one_le_trdeg (Ideal.Quotient.factorₐ k hPQ) (x := Dimension.genericPoint P ∘ I) hI
    (a := Ideal.Quotient.mk P f) (mt Ideal.Quotient.eq_zero_iff_mem.1 (hf P hP))
    (Ideal.Quotient.eq_zero_iff_mem.2 (hle fun x hx => hx.2))).trans
    (hasDimLE_iff_trdeg_le.1 h P hprime hP.1.2)
  rw [Cardinal.mk_fin] at this
  norm_cast at this
  omega

theorem Dimension.exists_mem_of_mem_minimalPrimes [Finite σ] {P : Ideal (MvPolynomial σ k)}
    (hP : P ∈ (vanishingIdeal k S).minimalPrimes) : ∃ x ∈ S, ∀ f ∈ P, eval x f = 0 := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k S)
  have hprime : P.IsPrime := hP.1.1
  obtain ⟨y, hy, hyP⟩ : ∃ y ∈ (hfin.toFinset.erase P).inf id, y ∉ P := by
    rw [← SetLike.not_le_iff_exists, hprime.inf_le']
    rintro ⟨Q, hQ, hQP⟩
    rw [Finset.mem_erase, hfin.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (hP.2 hQ.2.1 hQP))
  obtain ⟨x, hx, hyx⟩ : ∃ x ∈ S, eval x y ≠ 0 := by
    by_contra! h
    exact hyP (hP.1.2 h)
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal k S)
    (J := RingHom.ker (eval x)) fun f hf => hf x hx
  obtain rfl : Q = P := by
    by_contra hne
    exact hyx (hQx (Submodule.mem_finsetInf.1 hy Q (by simpa [hne] using hQ)))
  exact ⟨x, hx, fun f hf => hQx hf⟩

theorem HasDimLE.exists_finite_cut [Finite σ] (h : HasDimLE S (r + 1)) :
    ∃ T ⊆ S, T.Finite ∧ ∀ f : MvPolynomial σ k, (∀ x ∈ T, eval x f ≠ 0) →
      HasDimLE {x ∈ S | eval x f = 0} r := by
  choose! x hxS hx using fun P => exists_mem_of_mem_minimalPrimes (S := S) (P := P)
  exact ⟨x '' (vanishingIdeal k S).minimalPrimes, Set.image_subset_iff.2 hxS,
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _).image _,
    fun f hf => h.cut fun P hP hfP => hf _ ⟨P, hP, rfl⟩ (hx P hP f hfP)⟩

theorem HasDimLE.finite [Finite σ] (h : HasDimLE S 0) : S.Finite := by
  refine Set.forall_finite_image_eval_iff.1 fun i => ?_
  by_contra hinf
  obtain ⟨f, hf, hS⟩ := h fun _ => i
  refine hf (funext_set (fun _ => (fun x : σ → k => x i) '' S) (fun _ => hinf) fun y hy => ?_)
  obtain ⟨x, hx, hxy⟩ := hy 0 trivial
  rw [map_zero, ← hS x hx]
  congr 2
  ext j
  rw [show j = 0 from Fin.fin_one_eq_zero j]
  exact hxy.symm

end MainClauses.AnabelianReciprocity.ProP.Family
