import Gln.AnabelianGeometry.CoveringTowers.Algebra.RegularFamily

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] {x : ι → R} {I : Ideal R}

namespace Height

theorem le_height_iff {n : ℕ∞} :
    n ≤ I.height ↔ ∀ q : Ideal R, q.IsPrime → I ≤ q → n ≤ q.height := by
  refine ⟨fun h q _ hq => h.trans (Ideal.height_mono hq), fun h => ?_⟩
  rw [I.height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun q hq => h q hq.1.1 hq.1.2

theorem height_add_one_le {J : Ideal R} (hJ : J ≤ I) {a : R} (ha : a ∈ I)
    (hreg : ∀ r, a * r ∈ J → r ∈ J) : J.height + 1 ≤ I.height := by
  refine le_height_iff.2 fun q _ hq => ?_
  obtain ⟨q', hq', hle⟩ := Ideal.exists_minimalPrimes_le (hJ.trans hq)
  have := hq'.1.1
  refine (add_le_add (Ideal.height_mono hq'.1.2) le_rfl).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (hle.lt_of_ne ?_))
  rintro rfl
  obtain ⟨r, hr, har⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq' (hq ha)
  exact hr (hreg r har)

theorem height_add_height_ker_le {f : R →+* S} (hf : Function.Surjective f) (J : Ideal S) :
    J.height + (RingHom.ker f).height ≤ (J.comap f).height := by
  have prime (n : ℕ) : ∀ q : Ideal S, q.IsPrime → n ≤ q.height →
      n + (RingHom.ker f).height ≤ (q.comap f).height := by
    induction n with
    | zero => exact fun q _ _ => by simpa using Ideal.height_mono (Ideal.ker_le_comap f (K := q))
    | succ n ih =>
      intro q _ hn
      have : ¬q.height ≤ n := fun h => n.not_succ_le_self (Nat.cast_le.1 (hn.trans h))
      simp only [Ideal.height_le_iff, not_forall, not_lt] at this
      obtain ⟨q', hq', hlt, hn'⟩ := this
      rw [Nat.cast_succ, add_right_comm]
      exact (add_le_add (ih q' hq' hn') le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime
        ((Ideal.orderEmbeddingOfSurjective f hf).strictMono hlt))
  have key (n : ℕ) (hn : n ≤ J.height) : n + (RingHom.ker f).height ≤ (J.comap f).height := by
    rw [(J.comap f).height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => ?_
    obtain ⟨q, hq, rfl⟩ := Ideal.exists_minimalPrimes_comap_eq f P hP
    exact prime n q hq.1.1 (hn.trans (Ideal.height_mono hq.1.2))
  cases hJ : J.height with
  | top => exact ENat.forall_natCast_le_iff_le.1 fun n _ => le_self_add.trans (key n (by simp [hJ]))
  | coe n => exact key n hJ.ge

theorem encard_range_le {α : Type*} (x : ι → α) : (Set.range x).encard ≤ Fintype.card ι := by
  simpa using Set.encard_image_le x Set.univ

theorem le_height_map_add_card [IsNoetherianRing R] {f : R →+* S} (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span (Set.range x)) (I : Ideal R) :
    I.height ≤ (I.map f).height + Fintype.card ι := by
  refine tsub_le_iff_right.1 (le_height_iff.2 fun q _ hq => tsub_le_iff_right.2 ?_)
  refine (Ideal.height_mono (Ideal.le_comap_of_map_le hq)).trans <|
    (Ideal.height_le_height_add_encard_of_subset (Set.range x)
      (Ideal.span_le.1 (hker ▸ Ideal.ker_le_comap f))).trans (add_le_add ?_ (encard_range_le x))
  rw [← hker, ← (RingHom.quotientKerEquivOfSurjective hf).height_comap q]
  exact Ideal.height_mono (Ideal.map_le_of_le_comap fun _ h => h)

end Height

namespace IsRegularFamily

theorem card_le_height (hx : IsRegularFamily R x) (hI : ∀ i, x i ∈ I) :
    Fintype.card ι ≤ I.height := by
  classical
  suffices ∀ s : Finset ι, s.card ≤ (Ideal.span (x '' s)).height from
    (this .univ).trans (Ideal.height_mono (Ideal.span_le.2 (Set.image_subset_iff.2 fun i _ => hI i)))
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_succ]
    exact (add_le_add ih le_rfl).trans <| Height.height_add_one_le
      (Ideal.span_mono (Set.image_mono (by simp))) (Ideal.subset_span ⟨i, by simp, rfl⟩)
      (isRegularFamily_self_iff.1 hx s i hi)

theorem height_span [IsNoetherianRing R] (hx : IsRegularFamily R x)
    (hne : Ideal.span (Set.range x) ≠ ⊤) : (Ideal.span (Set.range x)).height = Fintype.card ι :=
  ((Ideal.height_span_le_encard_of_span_ne_top hne).trans (Height.encard_range_le x)).antisymm
    (hx.card_le_height fun i => Ideal.subset_span ⟨i, rfl⟩)

theorem height_comap [IsNoetherianRing R] (hx : IsRegularFamily R x) {f : R →+* S}
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span (Set.range x)) (J : Ideal S) :
    (J.comap f).height = J.height + Fintype.card ι := by
  apply le_antisymm
  · simpa only [Ideal.map_comap_of_surjective f hf] using
      Height.le_height_map_add_card hf hker (J.comap f)
  · exact (add_le_add le_rfl (hx.card_le_height fun i => hker.ge (Ideal.subset_span ⟨i, rfl⟩))).trans
      (Height.height_add_height_ker_le hf J)

theorem height_map [IsNoetherianRing R] (hx : IsRegularFamily R x) {f : R →+* S}
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span (Set.range x)) (I : Ideal R) :
    (I.map f).height + Fintype.card ι = (I ⊔ Ideal.span (Set.range x)).height := by
  rw [← hx.height_comap hf hker, Ideal.comap_map_of_surjective' f hf, hker]

theorem singleton {a : R} (ha : IsSMulRegular R a) : IsRegularFamily R fun _ : Unit => a := by
  refine isRegularFamily_self_iff.2 fun s i hi r => ?_
  obtain rfl : s = ∅ := Finset.eq_empty_of_forall_notMem fun _ => hi
  simpa using ha.right_eq_zero_of_smul (x := r)

end IsRegularFamily

theorem Height.height_comap_eq_add_one [IsNoetherianRing R] {a : R} (ha : IsSMulRegular R a)
    {f : R →+* S} (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {a})
    (J : Ideal S) : (J.comap f).height = J.height + 1 := by
  simpa using (IsRegularFamily.singleton ha).height_comap hf (by simpa using hker) J

end MainClauses.AnabelianReciprocity.Tower
