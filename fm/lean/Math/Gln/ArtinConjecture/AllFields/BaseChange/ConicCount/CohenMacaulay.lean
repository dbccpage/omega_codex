import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Defs
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
namespace ArtinAllFields.BaseChange₃.Near
open IsLocalRing RingTheory.Sequence

variable {R : Type} [CommRing R] {𝔓 : Ideal R}

theorem isCohenMacaulay_of_isRegularRing (R : Type) [CommRing R] [IsRegularRing R] : IsCM R := IsCM.of_maximal fun _ _ => RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _

def HasExpectedHeight (𝔓 : Ideal R) (l : List R) : Prop := ∀ Q ≤ 𝔓, Q.IsPrime → (∀ a ∈ l, a ∈ Q) → l.length ≤ Q.height

theorem HasExpectedHeight.exists_cons [IsNoetherianRing R] {l : List R} (h : HasExpectedHeight 𝔓 l) {J : Ideal R}
    (hJ : ∀ Q ≤ 𝔓, Q.IsPrime → (∀ a ∈ l, a ∈ Q) → Q.height = l.length → ¬ J ≤ Q) : ∃ s ∈ J, HasExpectedHeight 𝔓 (s :: l) := by
  classical
  have fin : {Q ∈ (Ideal.ofList l).minimalPrimes | Q ≤ 𝔓}.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R _).subset fun _ h => h.1
  obtain ⟨s, hs, hn⟩ := Set.not_subset.1 <|
    (Ideal.subset_union_prime_finite fin (f := id) ⊥ ⊥ (fun Q hQ _ _ => hQ.1.1.1) (I := J)).not.2 (by
      rintro ⟨Q, hQ, le⟩
      have hl : ∀ a ∈ l, a ∈ Q := fun a ha => hQ.1.1.2 (Ideal.subset_span ha)
      refine hJ Q hQ.2 hQ.1.1.1 hl (le_antisymm ?_ (h Q hQ.2 hQ.1.1.1 hl)) le
      exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := l.toFinset) (by simpa using hQ.1)).trans
        (Nat.cast_le.2 l.toFinset_card_le))
  refine ⟨s, hs, fun Q le _ hl => ?_⟩
  rw [List.forall_mem_cons] at hl
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (show Ideal.ofList l ≤ Q from Ideal.span_le.2 hl.2)
  have := hP.1.1
  refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime (hPQ.lt_of_ne ?_))
  · rw [List.length_cons, Nat.cast_succ]
    exact add_le_add (h P (hPQ.trans le) this fun a ha => hP.1.2 (Ideal.subset_span ha)) le_rfl
  · rintro rfl
    exact hn (Set.mem_biUnion (x := P) ⟨hP, le⟩ hl.1)

variable [𝔓.IsPrime]

theorem memAt_iff {I : Ideal R} {x : R} :
    MemAt 𝔓 I x ↔ algebraMap R (Localization.AtPrime 𝔓) x ∈ I.map (algebraMap R _) :=
  (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔓.primeCompl _ I x).symm

theorem memAt_of_regular [IsNoetherianRing R] {l : List R} {s x : R}
    (h : (∀ a ∈ s :: l, a ∈ 𝔓) →
      IsWeaklyRegular (Localization.AtPrime 𝔓) ((s :: l).map (algebraMap R (Localization.AtPrime 𝔓))))
    (hx : s * x ∈ Ideal.ofList l) : MemAt 𝔓 (Ideal.ofList l) x := by
  by_contra hn
  have m : ∀ a ∈ s :: l, a ∈ 𝔓 := List.forall_mem_cons.2 ⟨by_contra fun h => hn ⟨s, h, hx⟩,
    fun a ha => by_contra fun h => hn ⟨a, h, Ideal.mul_mem_right _ _ (Ideal.subset_span ha)⟩⟩
  have := IsLocalRing.isWeaklyRegular_of_perm_of_subset_maximalIdeal (h m) ((List.perm_append_singleton s l).symm.map _)
    (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔓 a).2 (m a ha))
  rw [List.map_append, isWeaklyRegular_append_iff, List.map_singleton, isWeaklyRegular_singleton_iff,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at this
  simp only [smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList] at this
  exact hn (memAt_iff.2 (this.2 _ (by rw [← map_mul]; exact Ideal.mem_map_of_mem _ hx)))

variable [IsNoetherianRing R] [IsCM R]

theorem le_height (l : List R) (hl : ∀ a ∈ l, a ∈ 𝔓) {Q : Ideal R} [hQ : Q.IsPrime] (le : Q ≤ 𝔓) (n : ℕ)
    (h : ∀ Q' ≤ 𝔓, Q'.IsPrime → Q ≤ Q' → (∀ a ∈ l, a ∈ Q') → (n + l.length : ℕ) ≤ Q'.height) : n ≤ Q.height := by
  induction l generalizing Q n with
  | nil => exact h Q le hQ le_rfl (by simp)
  | cons a l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨P, hP, le'⟩ := Ideal.exists_minimalPrimes_le (sup_le le ((Ideal.span_singleton_le_iff_mem _).2 hl.1))
    have := hP.1.1
    have hQP : Q ≤ P := le_sup_left.trans hP.1.2
    have k := ih hl.2 le' (n + 1) fun Q' h1 h2 h3 h4 => by
      rw [add_right_comm]
      exact h Q' h1 h2 (hQP.trans h3)
        (List.forall_mem_cons.2 ⟨h3 (hP.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))), h4⟩)
    rw [← IsCM.height_add_height hQP, Nat.cast_succ] at k
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 (k.trans (add_le_add le_rfl (Ideal.map_height_le_one_of_mem_minimalPrimes hP)))

theorem HasExpectedHeight.tail {s : R} {l : List R} (h : HasExpectedHeight 𝔓 (s :: l)) (hs : s ∈ 𝔓) : HasExpectedHeight 𝔓 l := fun _ le _ hl =>
  le_height [s] (by simpa) le _ fun Q' h1 h2 h3 h4 =>
    h Q' h1 h2 (List.forall_mem_cons.2 ⟨by simpa using h4, fun a ha => h3 (hl a ha)⟩)

theorem HasExpectedHeight.regular {l : List R} (h : HasExpectedHeight 𝔓 l) (m : ∀ a ∈ l, a ∈ 𝔓) :
    IsWeaklyRegular (Localization.AtPrime 𝔓) (l.map (algebraMap R (Localization.AtPrime 𝔓))) := by
  refine (IsCM.isRegular (List.forall_mem_map.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔓 a).2 (m a ha)) ?_).1
  rw [Ideal.height_eq_inf_minimalPrimes, List.length_map]
  refine le_iInf₂ fun Q hQ => ?_
  have := hQ.1.1
  rw [← IsLocalization.height_under 𝔓.primeCompl]
  exact h _ (fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔓 a).1 (le_maximalIdeal this.ne_top ha)) inferInstance
    fun a ha => hQ.1.2 (Ideal.subset_span (List.mem_map_of_mem ha))

theorem HasExpectedHeight.cancel {s : R} {l : List R} (h : HasExpectedHeight 𝔓 (s :: l)) (x : R) (hx : s * x ∈ Ideal.ofList l) : MemAt 𝔓 (Ideal.ofList l) x :=
  memAt_of_regular h.regular hx

theorem HasExpectedHeight.memAt {ϖ x : R} {l : List R} (h : HasExpectedHeight 𝔓 (ϖ :: l)) (hϖ : ϖ ∈ 𝔓)
    (hx : ∀ Q ≤ 𝔓, Q.IsPrime → (∀ a ∈ ϖ :: l, a ∈ Q) → Q.height = (ϖ :: l).length → MemAt Q (Ideal.ofList l) x) :
    MemAt 𝔓 (Ideal.ofList l) x := by
  obtain ⟨s, hs, k⟩ := h.exists_cons (J := Submodule.comap (LinearMap.mulRight R x) (Ideal.ofList l)) fun Q a b c d le => by
    obtain ⟨s, hs, k⟩ := hx Q a b c d
    exact hs (le k)
  exact (HasExpectedHeight.tail (l := s :: l) (fun Q a b c => k Q a b fun y hy => c y ((List.Perm.swap _ _ _).subset hy)) hϖ).cancel x hs

theorem HasExpectedHeight.memAt_flat {A S : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing S] [IsNoetherianRing S] [Algebra A S]
    [Module.Flat A S] {π : S →+* R} (hπ : Function.Surjective π) (hk : RingHom.ker π = (maximalIdeal A).map (algebraMap A S))
    {x : S} {l : List S} (h : HasExpectedHeight 𝔓 (l.map π))
    (hx : ∀ Q ≤ 𝔓, Q.IsPrime → (∀ a ∈ l, π a ∈ Q) → Q.height = l.length → MemAt (Q.comap π) (Ideal.ofList l) x) :
    MemAt (𝔓.comap π) (Ideal.ofList l) x := by
  obtain ⟨s, hs, k⟩ := h.exists_cons (J := Ideal.map π (Submodule.comap (LinearMap.mulRight S x) (Ideal.ofList l)))
    fun Q a b c d le => by
      obtain ⟨s, hs, k⟩ := hx Q a b (List.forall_mem_map.1 c) (by simpa using d)
      exact hs (le (Ideal.mem_map_of_mem π k))
  obtain ⟨s, hs', rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hs
  refine memAt_of_regular (s := s) (fun m => ?_) hs'
  have reg := HasExpectedHeight.regular (l := (s :: l).map π) k (List.forall_mem_map.2 m)
  let B := Localization.AtPrime (𝔓.comap π)
  let φ : B →+* Localization.AtPrime 𝔓 := Localization.localRingHom _ 𝔓 π rfl
  have hφ : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective π hπ 𝔓
  have ker : RingHom.ker φ = (maximalIdeal A).map (algebraMap A B) := by
    rw [IsScalarTower.algebraMap_eq A S B, ← Ideal.map_map, ← hk]
    exact IsLocalization.ker_map (M := (𝔓.comap π).primeCompl) (T := 𝔓.primeCompl) (S := B) (Localization.AtPrime 𝔓) π
      (Submonoid.map_comap_eq_of_surjective hπ 𝔓.primeCompl)
  have : IsLocalHom (algebraMap A B) := ⟨fun a ha => by_contra fun n =>
    (ha.map φ).ne_zero (ker.ge (Ideal.mem_map_of_mem _ n))⟩
  refine (IsCM.flat_quotient (A := A) (B := B) ?_).1
  let e := (Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  refine (e.toAddEquiv.isWeaklyRegular_congr ?_).2 reg
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro a _ y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  change φ (algebraMap S B a * y) = _ * φ y
  rw [map_mul, Localization.localRingHom_to_map]

end ArtinAllFields.BaseChange₃.Near
