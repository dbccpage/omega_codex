import Mathlib
set_option autoImplicit false

namespace ArtinAllFieldsProofs.HomStack

open IsLocalRing

variable {A : Type} [CommRing A]

theorem isLocalRing_quotient_span [IsLocalRing A] {x : A} (hx : x ∈ maximalIdeal A) :
    IsLocalRing (A ⧸ Ideal.span {x}) := by
  have : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).1 hx)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem isRegularLocalRing_of_maximalIdeal_eq_bot [IsLocalRing A] [IsNoetherianRing A]
    (hm : maximalIdeal A = ⊥) : IsRegularLocalRing A := by
  refine IsRegularLocalRing.mk ?_
  rw [hm, Submodule.spanFinrank_bot, ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 hm)]
  rfl

theorem maximalIdeal_eq_bot_of_free [IsLocalRing A] (h : Module.Free A (ResidueField A)) :
    maximalIdeal A = ⊥ := by
  let b := Module.Free.chooseBasis A (ResidueField A)
  obtain ⟨i⟩ := b.index_nonempty
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  have h0 : y • b i = 0 := by
    rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff y).2 hy, zero_mul]
  have := congrArg (fun v => b.repr v i) h0
  simpa using this

theorem exists_regular_not_mem_sq [IsLocalRing A] [IsNoetherianRing A] (hm0 : maximalIdeal A ≠ ⊥)
    (hass : maximalIdeal A ∉ associatedPrimes A A) :
    ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧ IsSMulRegular A x := by
  classical
  have hfin := associatedPrimes.finite A A
  let S := hfin.toFinset
  let f : Option (Ideal A) → Ideal A := fun o => o.elim (maximalIdeal A ^ 2) id
  let s : Finset (Option (Ideal A)) := insert none (S.image some)
  have hprime : ∀ i ∈ s, i ≠ none → i ≠ none → (f i).IsPrime := by
    intro i hi h1 _
    obtain ⟨P, rfl⟩ := Option.ne_none_iff_exists'.1 h1
    have : P ∈ S := by simpa [s, h1] using hi
    exact IsAssociatedPrime.isPrime (hfin.mem_toFinset.1 this)
  have hnot : ¬ ∃ i ∈ s, maximalIdeal A ≤ f i := by
    rintro ⟨i, hi, hle⟩
    cases i with
    | none =>
      apply hm0
      refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) (maximalIdeal A)
        (IsNoetherian.noetherian _) ?_ ?_
      · change maximalIdeal A ≤ maximalIdeal A ^ 2 at hle
        rw [pow_two] at hle; simpa [smul_eq_mul] using hle
      · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    | some P =>
      have hi' : P ∈ S := by simpa [s] using hi
      have hP : P ∈ associatedPrimes A A := hfin.mem_toFinset.1 hi'
      have : P = maximalIdeal A := ((maximalIdeal.isMaximal A).eq_of_le (IsAssociatedPrime.isPrime hP).ne_top hle).symm
      exact hass (this ▸ hP)
  have hsub : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ i ∈ (s : Set (Option (Ideal A))), (f i : Set A)) :=
    fun h => hnot ((Ideal.subset_union_prime none none hprime).1 h)
  obtain ⟨x, hxm, hxu⟩ := Set.not_subset.1 hsub
  simp only [Set.mem_iUnion, not_exists] at hxu
  refine ⟨x, hxm, fun h => hxu none (by simp [s]) h, ?_⟩
  by_contra hreg
  have : x ∈ ⋃ p ∈ associatedPrimes A A, (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hreg
  simp only [Set.mem_iUnion] at this
  obtain ⟨P, hP, hxP⟩ := this
  exact hxu (some P) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hP))) hxP

end ArtinAllFieldsProofs.HomStack

namespace ArtinAllFieldsProofs.HomStack

open IsLocalRing

variable {A : Type} [CommRing A]

theorem mk_mem_maximalIdeal_iff [IsLocalRing A] {x : A} (hx : x ∈ maximalIdeal A) [IsLocalRing (A ⧸ Ideal.span {x})]
    (y : A) : Ideal.Quotient.mk (Ideal.span {x}) y ∈ maximalIdeal (A ⧸ Ideal.span {x}) ↔ y ∈ maximalIdeal A := by
  constructor
  · intro h
    by_contra hy
    exact h (((mem_maximalIdeal y).not.1 hy |> not_not.1).map _)
  · intro hy hu
    obtain ⟨c', hc'⟩ := hu.exists_right_inv
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    have h1 : y * c - 1 ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq, map_mul, hc', map_one]
    have h2 : y * c - 1 ∈ maximalIdeal A :=
      (Ideal.span_singleton_le_iff_mem _).2 hx h1
    have h3 : (1 : A) ∈ maximalIdeal A := by
      have := sub_mem (Ideal.mul_mem_right c _ hy) h2
      simpa using this
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem spanFinrank_le_quotient_add_one [IsLocalRing A] [IsNoetherianRing A] {x : A} (hx : x ∈ maximalIdeal A)
    [IsLocalRing (A ⧸ Ideal.span {x})] :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 := by
  classical
  set mk := Ideal.Quotient.mk (Ideal.span {x})
  have hsurj : Function.Surjective mk := Ideal.Quotient.mk_surjective
  obtain ⟨s', hcard, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (A ⧸ Ideal.span {x})))
  have hfin : s'.Finite := Set.encard_ne_top_iff.1 (by rw [hcard]; exact ENat.natCast_ne_top _)
  let g := Function.surjInv hsurj
  let s : Set A := insert x (g '' s')
  have hs_le : Ideal.span s ≤ maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨z, hz, rfl⟩)
    · exact hx
    · have : z ∈ maximalIdeal (A ⧸ Ideal.span {x}) := hspan ▸ Submodule.subset_span hz
      rw [← Function.surjInv_eq hsurj z] at this
      exact (mk_mem_maximalIdeal_iff hx _).1 this
  have hs_ge : maximalIdeal A ≤ Ideal.span s := by
    intro y hy
    have hker : RingHom.ker mk ≤ Ideal.span s := by
      rw [Ideal.mk_ker]
      exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert x _))
    have hmap : maximalIdeal (A ⧸ Ideal.span {x}) ≤ (Ideal.span s).map mk := by
      rw [← hspan, Ideal.map_span]
      refine Ideal.span_mono ?_
      intro z hz
      exact ⟨g z, Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩, Function.surjInv_eq hsurj z⟩
    have : y ∈ Ideal.comap mk ((Ideal.span s).map mk) :=
      hmap ((mk_mem_maximalIdeal_iff hx y).2 hy)
    rw [Ideal.comap_map_of_surjective' mk hsurj, sup_eq_left.2 hker] at this
    exact this
  have heq : Ideal.span s = maximalIdeal A := le_antisymm hs_le hs_ge
  have hsfin : s.Finite := (hfin.image g).insert x
  calc (maximalIdeal A).spanFinrank = (Submodule.span A s).spanFinrank := by rw [← heq]
    _ ≤ s.ncard := Submodule.spanFinrank_span_le_ncard_of_finite hsfin
    _ ≤ (g '' s').ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ s'.ncard + 1 := by gcongr; exact Set.ncard_image_le hfin
    _ = (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 := by
      congr 1
      rw [← hfin.cast_ncard_eq] at hcard
      exact_mod_cast hcard

theorem isRegularLocalRing_of_quotient [IsLocalRing A] [IsNoetherianRing A] {x : A} (hx : x ∈ maximalIdeal A)
    (reg : IsSMulRegular A x) [IsRegularLocalRing (A ⧸ Ideal.span {x})] : IsRegularLocalRing A := by
  refine IsRegularLocalRing.mk ?_
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson reg
    (by rw [ringJacobson_eq_maximalIdeal]; exact hx)
  have hreg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ Ideal.span {x})
  have hle := spanFinrank_le_quotient_add_one hx (A := A)
  have hge := ringKrullDim_le_spanFinrank_maximalIdeal A
  refine le_antisymm ?_ hge
  calc ((maximalIdeal A).spanFinrank : WithBot ℕ∞)
      ≤ (((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hle
    _ = ringKrullDim (A ⧸ Ideal.span {x}) + 1 := by rw [← hreg]; push_cast; rfl
    _ = ringKrullDim A := hdim

end ArtinAllFieldsProofs.HomStack
