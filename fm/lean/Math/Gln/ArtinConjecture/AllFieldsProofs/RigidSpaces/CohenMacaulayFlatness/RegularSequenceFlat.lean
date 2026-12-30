import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatRegularElements
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RCm3
open IsLocalRing RingTheory.Sequence

section ring
variable {R S : Type} [CommRing R] [CommRing S]

theorem weakly_quot_iff (I : Ideal R) (l : List R) :
    IsWeaklyRegular (R ⧸ I) l ↔ ∀ (i : ℕ) (h : i < l.length), ∀ y, l[i] * y ∈ I ⊔ Ideal.ofList (l.take i) →
      y ∈ I ⊔ Ideal.ofList (l.take i) := by
  have key : ∀ (J : Ideal R) (y : R), Submodule.Quotient.mk (p := I) y ∈ (J • ⊤ : Submodule R (R ⧸ I)) ↔ y ∈ I ⊔ J :=
    fun J y => by
      rw [← Submodule.range_mkQ I, LinearMap.range_eq_map, ← Submodule.map_smul'', smul_eq_mul, Ideal.mul_top,
        ← Submodule.mkQ_apply, ← Submodule.mem_comap, Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]
  rw [isWeaklyRegular_iff]
  refine forall₂_congr fun i h => ?_
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, (Submodule.mkQ_surjective I).forall]
  refine forall_congr' fun y => ?_
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, key, key, smul_eq_mul]

theorem weakly_iff (l : List R) :
    IsWeaklyRegular R l ↔ ∀ (i : ℕ) (h : i < l.length), ∀ y, l[i] * y ∈ Ideal.ofList (l.take i) →
      y ∈ Ideal.ofList (l.take i) := by
  rw [isWeaklyRegular_iff]
  refine forall₂_congr fun i h => ?_
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  simp only [smul_eq_mul, Ideal.mul_top]

theorem weakly_append {l t : List R} (hl : IsWeaklyRegular R l) (ht : IsWeaklyRegular (R ⧸ Ideal.ofList l) t) :
    IsWeaklyRegular R (l ++ t) := by
  rw [weakly_iff] at hl ⊢
  rw [weakly_quot_iff] at ht
  intro i h y hy
  by_cases hi : i < l.length
  · rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at hy
    rw [List.take_append_of_le_length hi.le]
    exact hl i hi y hy
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    have hj : j < t.length := by simpa using h
    simp only [List.getElem_append_right (Nat.le_add_right _ j), Nat.add_sub_cancel_left, List.take_length_add_append,
      Ideal.ofList_append] at hy ⊢
    exact ht j hj y hy

theorem weakly_ker_iff (π : R →+* S) (hπ : Function.Surjective π) (l : List R) :
    IsWeaklyRegular (R ⧸ RingHom.ker π) l ↔ IsWeaklyRegular S (l.map π) := by
  have key : ∀ (t : List R) (y : R), y ∈ RingHom.ker π ⊔ Ideal.ofList t ↔ π y ∈ Ideal.ofList (t.map π) := fun t y => by
    rw [← Ideal.map_ofList, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' π hπ, sup_comm]
  rw [weakly_quot_iff, weakly_iff]
  simp only [hπ.forall, List.length_map, List.getElem_map, key, List.map_take, map_mul]

theorem weakly_of_map {I : Ideal R} (π : R →+* S) (hπ : Function.Surjective π) (hI : I = RingHom.ker π) {l : List R}
    (h : IsWeaklyRegular S (l.map π)) : IsWeaklyRegular (R ⧸ I) l := by
  subst hI; exact (weakly_ker_iff π hπ l).2 h

theorem span_range_get (l : List R) : Ideal.span (Set.range l.get) = Ideal.ofList l := by
  rw [Set.range_list_get]

theorem ofList_le {l : List R} {J : Ideal R} (h : ∀ a ∈ l, a ∈ J) : Ideal.ofList l ≤ J := Ideal.span_le.2 h

variable [IsLocalRing R]

theorem isRegular_of_mem {l : List R} (h : IsWeaklyRegular R l) (m : ∀ a ∈ l, a ∈ maximalIdeal R) : IsRegular R l :=
  ⟨h, by
    rw [smul_eq_mul, Ideal.mul_top]
    exact fun e => (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (e.trans_le (ofList_le m)))⟩

variable [IsNoetherianRing R]

theorem dim_le_length {l : List R} (m : ∀ a ∈ l, a ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ (Ideal.ofList l).radical) : ringKrullDim R ≤ l.length := by
  simpa using ArtinSoluble.CA.dim_le_card (y := l.get) (fun i => m _ (List.getElem_mem _)) (by rwa [span_range_get])

theorem dim_quot_le_length {I : Ideal R} {l : List R} (m : ∀ a ∈ l, a ∈ maximalIdeal R)
    (h : maximalIdeal R ≤ (I ⊔ Ideal.ofList l).radical) : ringKrullDim (R ⧸ I) ≤ l.length := by
  simpa using ArtinSoluble.CA.dim_quot_le_card (y := l.get) (fun i => m _ (List.getElem_mem _)) (by rwa [span_range_get])

theorem exists_maximal (I : Ideal R) (hI : I ≤ maximalIdeal R) :
    ∃ l : List R, (∀ a ∈ l, a ∈ maximalIdeal R) ∧ IsWeaklyRegular (R ⧸ I) l ∧
      ∃ u ∉ I ⊔ Ideal.ofList l, ∀ r ∈ maximalIdeal R, r * u ∈ I ⊔ Ideal.ofList l := by
  suffices ∀ (J : Ideal R) (l : List R), J = I ⊔ Ideal.ofList l → (∀ a ∈ l, a ∈ maximalIdeal R) →
      IsWeaklyRegular (R ⧸ I) l →
    ∃ l : List R, (∀ a ∈ l, a ∈ maximalIdeal R) ∧ IsWeaklyRegular (R ⧸ I) l ∧
      ∃ u ∉ I ⊔ Ideal.ofList l, ∀ r ∈ maximalIdeal R, r * u ∈ I ⊔ Ideal.ofList l from
    this I [] (by simp) (by simp) ((weakly_quot_iff I []).2 (by simp))
  intro J
  induction J using IsNoetherian.induction with | hgt J ih
  intro l hJ hm hl
  have hJm : J ≤ maximalIdeal R := hJ ▸ sup_le hI (ofList_le hm)
  by_cases h : ∀ a ∈ maximalIdeal R, ¬ IsSMulRegular (R ⧸ J) a
  · have hsub : (maximalIdeal R : Set R) ⊆ ⋃ P ∈ associatedPrimes R (R ⧸ J), (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact fun a ha => h a ha
    obtain ⟨P, hP, hmP⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R (R ⧸ J)) (f := id) ⊥ ⊥
      (fun P hP _ _ => IsAssociatedPrime.isPrime hP)).1 hsub
    obtain ⟨hpr, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap P _).1 hP
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (f (Ideal.Quotient.mk P 1))
    refine ⟨l, hm, hl, u, fun hu' => hpr.ne_top ((Ideal.eq_top_iff_one P).2 (Ideal.Quotient.eq_zero_iff_mem.1
      (hf (by rw [← hu, map_zero, Ideal.Quotient.eq_zero_iff_mem, hJ]; exact hu')))), fun r hr => ?_⟩
    rw [← hJ, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hu]
    show r • f (Ideal.Quotient.mk P 1) = 0
    rw [← map_smul, show r • Ideal.Quotient.mk P 1 = Ideal.Quotient.mk P (r * 1) from rfl,
      mul_one, Ideal.Quotient.eq_zero_iff_mem.2 (show r ∈ P from hmP hr), map_zero]
  · push Not at h
    obtain ⟨a, ha, hreg⟩ := h
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hreg
    have hne : a ∉ J := fun h => (maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).2 (hJm (hreg 1 (by simpa using h))))
    refine ih (I ⊔ Ideal.ofList (l ++ [a])) ?_ (l ++ [a]) rfl (by simpa [or_imp, forall_and] using ⟨hm, ha⟩) ?_
    · rw [Ideal.ofList_append, ← sup_assoc, ← hJ, Ideal.ofList_singleton]
      exact left_lt_sup.2 (by simpa [Ideal.span_singleton_le_iff_mem] using hne)
    · rw [weakly_quot_iff] at hl ⊢
      intro i hi y hy
      by_cases h' : i < l.length
      · rw [List.getElem_append_left h', List.take_append_of_le_length h'.le] at hy
        rw [List.take_append_of_le_length h'.le]
        exact hl i h' y hy
      · obtain rfl : i = l.length := by
          simp at hi; omega
        simp only [List.getElem_concat_length, List.take_left', ← hJ] at hy ⊢
        exact hreg y hy

end ring

section flat
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem mem_colon {K : Ideal B} [Module.Flat A (B ⧸ K)] {I J : Ideal A} {a : A} (h : ∀ r, a * r ∈ J ↔ r ∈ I) {b : B}
    (hb : algebraMap A B a * b ∈ J.map (algebraMap A B) ⊔ K) : b ∈ I.map (algebraMap A B) ⊔ K := by
  have e : ∀ (I : Ideal A) (b : B),
      b ∈ I.map (algebraMap A B) ⊔ K ↔ Ideal.Quotient.mk K b ∈ I.map (algebraMap A (B ⧸ K)) := fun I b => by
    rw [show algebraMap A (B ⧸ K) = (Ideal.Quotient.mk K).comp (algebraMap A B) from rfl, ← Ideal.map_map,
      Ideal.mem_quotient_iff_mem_sup]
  exact (e I b).2 (ArtinSoluble.FlatRegular.mem_map_of_mul_mem h (map_mul (Ideal.Quotient.mk K) _ b ▸ (e J _).1 hb))

theorem weakly_map {K : Ideal B} [Module.Flat A (B ⧸ K)] {l : List A} (hl : IsWeaklyRegular A l) :
    IsWeaklyRegular (B ⧸ K) (l.map (algebraMap A B)) := by
  rw [weakly_iff] at hl
  rw [weakly_quot_iff]
  intro i hi y hy
  rw [← List.map_take, ← Ideal.map_ofList, sup_comm, List.getElem_map] at hy
  rw [← List.map_take, ← Ideal.map_ofList, sup_comm]
  exact mem_colon (fun r => ⟨hl i (by simpa using hi) r, fun h => Ideal.mul_mem_left _ _ h⟩) hy

variable [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing B]

theorem step (hB : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥) {I : Ideal B} [Module.Flat A (B ⧸ I)] {x : B}
    (hx : ∀ y, x * y ∈ (maximalIdeal A).map (algebraMap A B) ⊔ I → y ∈ (maximalIdeal A).map (algebraMap A B) ⊔ I) :
    (∀ y, x * y ∈ I → y ∈ I) ∧ Module.Flat A (B ⧸ Ideal.span {x} ⊔ I) := by
  have e : algebraMap A (B ⧸ I) = (Ideal.Quotient.mk I).comp (algebraMap A B) := rfl
  have hB' : (maximalIdeal A).map (algebraMap A (B ⧸ I)) ≤ Ideal.jacobson ⊥ := by
    rw [e, ← Ideal.map_map]
    refine ((Ideal.map_mono hB).trans ?_)
    refine Ideal.map_le_iff_le_comap.2 ?_
    rw [Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective]
    exact Ideal.jacobson_mono bot_le
  have hx' : ∀ y, Ideal.Quotient.mk I x * y ∈ (maximalIdeal A).map (algebraMap A (B ⧸ I)) →
      y ∈ (maximalIdeal A).map (algebraMap A (B ⧸ I)) := by
    rw [e, ← Ideal.map_map]
    exact Ideal.Quotient.mk_surjective.forall.2 fun y hy => by
      rw [← map_mul, Ideal.mem_quotient_iff_mem_sup] at hy
      exact Ideal.mem_quotient_iff_mem_sup.2 (hx y hy)
  have reg := fun (J : Ideal A) (y : B ⧸ I) => ArtinSoluble.FlatRegular.of_le_jacobson hx' hB' (J := J) (y := y)
  refine ⟨fun y hy => ?_, .of_forall_isTrivialRelation fun {n f z} h => ?_⟩
  · have := reg ⊥ (Ideal.Quotient.mk I y) (by simpa [← map_mul, Ideal.Quotient.eq_zero_iff_mem] using hy)
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  let π : (B ⧸ I) →ₐ[A] B ⧸ Ideal.span {x} ⊔ I := Ideal.Quotient.factorₐ A le_sup_right
  have hπ : Function.Surjective π := Ideal.Quotient.factor_surjective le_sup_right
  obtain ⟨z, rfl⟩ := hπ.comp_left z
  have h0 : π (∑ i, f i • z i) = 0 := by simpa [map_sum, map_smul] using h
  obtain ⟨c, hc⟩ : ∃ c, Ideal.Quotient.mk I x * c = ∑ i, f i • z i := by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (∑ i, f i • z i)
    rw [← hb] at h0 ⊢
    obtain ⟨c, i, hi, rfl⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    exact ⟨Ideal.Quotient.mk I c, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi, add_zero, map_mul, mul_comm]⟩
  have hcJ : c ∈ (Ideal.span (Set.range f)).map (algebraMap A (B ⧸ I)) := reg _ _ (by
    rw [hc]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)))
  rw [Ideal.map_span, ← Set.range_comp] at hcJ
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hcJ
  have h1 : ∑ i, f i • (z i - Ideal.Quotient.mk I x * w i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← hc, ← hw, Finset.mul_sum]
    refine sub_eq_zero.2 (Finset.sum_congr rfl fun i _ => ?_)
    simp [Algebra.smul_def]; ring
  obtain ⟨κ, a, y, h2, h3⟩ := Module.Flat.iff_forall_isTrivialRelation.1 ‹Module.Flat A (B ⧸ I)› h1
  refine ⟨κ, a, fun j => π (y j), fun i => ?_, h3⟩
  have := congrArg π (h2 i)
  have hx0 : π (Ideal.Quotient.mk I x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x))
  simpa [map_sum, map_smul, hx0] using this

variable [Module.Flat A B]

theorem seq_flat (hB : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥) {l : List B}
    (h : IsWeaklyRegular (B ⧸ (maximalIdeal A).map (algebraMap A B)) l) :
    IsWeaklyRegular B l ∧ Module.Flat A (B ⧸ Ideal.ofList l) := by
  rw [weakly_quot_iff] at h
  have key : ∀ i ≤ l.length, Module.Flat A (B ⧸ Ideal.ofList (l.take i)) := fun i => by
    induction i with
    | zero =>
      intro _
      exact Module.Flat.of_linearEquiv (((Ideal.quotientEquivAlgOfEq A (show Ideal.ofList (l.take 0) = ⊥ by simp)).trans
        (AlgEquiv.quotientBot A B)).toLinearEquiv)
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have e : Ideal.ofList (l.take (i + 1)) = Ideal.span {l[i]} ⊔ Ideal.ofList (l.take i) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, Ideal.ofList_append,
          Ideal.ofList_singleton, sup_comm]
      have := (step hB (I := Ideal.ofList (l.take i)) (h i (by omega))).2
      exact Module.Flat.of_linearEquiv (Ideal.quotientEquivAlgOfEq A e).toLinearEquiv
  refine ⟨(weakly_iff l).2 fun i hi => ?_, (List.take_length (l := l)) ▸ key l.length le_rfl⟩
  have := key i hi.le
  exact (step hB (h i hi)).1

theorem eq_zero_of_colon (hB : (maximalIdeal A).map (algebraMap A B) ≤ Ideal.jacobson ⊥) {b : B}
    (h : ∀ z, (∀ s, s * b = 0 → s * z ∈ (maximalIdeal A).map (algebraMap A B)) →
      z ∈ (maximalIdeal A).map (algebraMap A B)) : b = 0 := by
  have key : ∀ (J : Ideal A) (k : ℕ), maximalIdeal A ^ k ≤ J → b ∈ J.map (algebraMap A B) := by
    intro J
    induction J using IsNoetherian.induction with | hgt J ih
    intro k hk
    by_cases top : J = ⊤
    · simp [top, Ideal.map_top]
    obtain ⟨a, ha, hm⟩ : ∃ a ∉ J, ∀ r ∈ maximalIdeal A, a * r ∈ J := by
      clear ih
      induction k with
      | zero => exact (top (by simpa using hk)).elim
      | succ k ihk =>
        by_cases h' : maximalIdeal A ^ k ≤ J
        · exact ihk h'
        obtain ⟨a, ha, h'⟩ := SetLike.not_le_iff_exists.1 h'
        exact ⟨a, h', fun r hr => hk (pow_succ (maximalIdeal A) k ▸ Ideal.mul_mem_mul ha hr)⟩
    have := ih (Ideal.span {a} ⊔ J) (right_lt_sup.2 (by rwa [Ideal.span_singleton_le_iff_mem])) k (hk.trans le_sup_right)
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton_sup] at this
    obtain ⟨z, j, hj, rfl⟩ := this
    have hz := h z fun s hs => ArtinSoluble.FlatRegular.mem_map_of_mul_mem (I := maximalIdeal A) (J := J) (a := a)
      (fun r => ⟨fun h u => ha ((Ideal.mul_unit_mem_iff_mem J u).1 h), hm r⟩)
      (by rw [show algebraMap A B a * (s * z) = -(s * j) by linear_combination hs]
          exact neg_mem (Ideal.mul_mem_left _ s hj))
    refine add_mem (Ideal.map_mono (Ideal.span_singleton_mul_le_iff.2 hm) ?_) hj
    rw [Ideal.map_mul]
    exact Ideal.mul_mem_mul_rev (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self a)) hz
  refine (Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := B) _ hB).le ((Submodule.mem_iInf _).2 fun k => ?_)
  rw [smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
  exact key _ k le_rfl

end flat
end ArtinAllFieldsProofs.RCm3
