import Mathlib
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RCm2
open IsLocalRing RingTheory.Sequence

theorem exists_dim (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ n : ℕ, ringKrullDim R = n := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1
    (Ideal.height_ne_top (I := maximalIdeal R) Ideal.IsPrime.ne_top')
  exact ⟨n, by rw [← hn]; rfl⟩

theorem exists_height {R : Type} [CommRing R] [IsNoetherianRing R] (P : Ideal R) [P.IsPrime] :
    ∃ n : ℕ, P.height = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top (I := P) Ideal.IsPrime.ne_top')
  exact ⟨n, hn.symm⟩

theorem ofList_le_iff {R : Type} [CommRing R] {l : List R} {I : Ideal R} :
    Ideal.ofList l ≤ I ↔ ∀ a ∈ l, a ∈ I := Ideal.span_le

theorem quot_smul_top {R : Type} [CommRing R] (J : Ideal R) : J • (⊤ : Submodule R R) = J := by
  simp

theorem append_singleton_iff {R : Type} [CommRing R] (l : List R) (x : R) :
    IsWeaklyRegular R (l ++ [x]) ↔
      IsWeaklyRegular R l ∧ ∀ y, x * y ∈ Ideal.ofList l → y ∈ Ideal.ofList l := by
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_cons_iff]
  simp only [IsWeaklyRegular.nil, and_true]
  rw [LinearEquiv.isSMulRegular_congr
    (Submodule.quotEquivOfEq _ _ (quot_smul_top (Ideal.ofList l))) x]
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h => ?_⟩
  · have h1 : x • (Ideal.Quotient.mk (Ideal.ofList l) y) = x • (0 : R ⧸ Ideal.ofList l) := by
      rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hy
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h h1)
  · intro a b hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq] at hab ⊢
    exact h _ (by rwa [mul_sub])

theorem weaklyRegular_take {R : Type} [CommRing R] {l : List R} (h : IsWeaklyRegular R l) (i : ℕ) :
    IsWeaklyRegular R (l.take i) := by
  rw [← List.take_append_drop i l, isWeaklyRegular_append_iff] at h
  exact h.1

theorem isRegular_of_mem {R : Type} [CommRing R] [IsLocalRing R] {l : List R}
    (m : ∀ a ∈ l, a ∈ maximalIdeal R) (h : IsWeaklyRegular R l) : IsRegular R l := by
  refine ⟨h, fun e => ?_⟩
  rw [quot_smul_top] at e
  have hle := (ofList_le_iff (I := maximalIdeal R)).2 m
  exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (e.le.trans hle))

theorem height_zero_minimal {R : Type} [CommRing R] [IsNoetherianRing R] {P : Ideal R} [P.IsPrime]
    (h : P.height = 0) : P ∈ minimalPrimes R := by
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := P))
  have := hq.1.1
  have : q = P := Ideal.eq_of_le_of_height_le _ hqP (by rw [h]; exact bot_le)
  exact this ▸ hq

theorem minimalPrimes_subset_associatedPrimes (R : Type) [CommRing R] [IsNoetherianRing R] :
    minimalPrimes R ⊆ associatedPrimes R R := by
  intro P hP
  apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R R
  have : Module.annihilator R R = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    simpa using Module.mem_annihilator.1 hr 1
  rw [this]
  exact hP

theorem associatedPrimes_eq_minimalPrimes (R : Type) [CommRing R] [IsNoetherianRing R] [ArtinAllFields.IsCM R] :
    associatedPrimes R R = minimalPrimes R := by
  refine Set.Subset.antisymm (fun P hP => ?_) (minimalPrimes_subset_associatedPrimes R)
  have hp : P.IsPrime := hP.isPrime
  obtain ⟨l, hl, hr, hh⟩ := ArtinAllFields.IsCM.out (A := R) P hp
  cases l with
  | nil => exact height_zero_minimal (le_antisymm (by simpa using hh) bot_le)
  | cons a t =>
    exfalso
    have h1 := ((isWeaklyRegular_cons_iff R a t).1 hr).1
    have h2 : a ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) :=
      Set.mem_biUnion hP (hl a List.mem_cons_self)
    rw [biUnion_associatedPrimes_eq_compl_regular] at h2
    exact h2 h1

theorem exists_min_of_zero_div {R : Type} [CommRing R] [IsNoetherianRing R] [ArtinAllFields.IsCM R]
    {x y : R} (h : x * y = 0) (hy : y ≠ 0) : ∃ P ∈ minimalPrimes R, x ∈ P := by
  have h1 : x ∈ {r : R | ∃ z : R, z ≠ 0 ∧ r • z = 0} := ⟨y, hy, h⟩
  rw [← biUnion_associatedPrimes_eq_zero_divisors, associatedPrimes_eq_minimalPrimes] at h1
  simpa using h1

theorem mem_nonZeroDivisors {R : Type} [CommRing R] [IsNoetherianRing R] [ArtinAllFields.IsCM R]
    {a : R} (h : ∀ P ∈ minimalPrimes R, a ∉ P) : a ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  by_contra hy0
  obtain ⟨P, hP, haP⟩ := exists_min_of_zero_div (x := a) (y := y) (by rwa [mul_comm]) hy0
  exact h P hP haP

theorem comap_minimal {R : Type} [CommRing R] {I : Ideal R} {P : Ideal (R ⧸ I)}
    (h : P ∈ minimalPrimes (R ⧸ I)) : P.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
  rw [Ideal.minimalPrimes_eq_comap]
  exact ⟨P, h, rfl⟩

theorem mem_of_minimalPrimes {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [ArtinAllFields.IsCM (R ⧸ I)] {a : R} (h : ∀ P ∈ I.minimalPrimes, ∃ s ∉ P, s * a ∈ I) : a ∈ I := by
  by_contra ha
  have ha' : Ideal.Quotient.mk I a ≠ 0 := fun e => ha (Ideal.Quotient.eq_zero_iff_mem.1 e)
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (R ⧸ I) _ ha'
  have hP' : P ∈ minimalPrimes (R ⧸ I) := associatedPrimes_eq_minimalPrimes (R ⧸ I) ▸ hP
  obtain ⟨s, hs, hsa⟩ := h _ (comap_minimal hP')
  refine hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hsa

theorem height_le_length {R : Type} [CommRing R] [IsNoetherianRing R] {l : List R} {p : Ideal R}
    (hp : p ∈ (Ideal.ofList l).minimalPrimes) : p.height ≤ l.length := by
  classical
  have e : Ideal.ofList l = Ideal.span (↑l.toFinset : Set R) := by
    simp [Ideal.ofList, List.coe_toFinset]
  refine le_trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset (e ▸ hp)) ?_
  exact_mod_cast List.toFinset_card_le l

theorem exists_regular {R : Type} [CommRing R] [IsNoetherianRing R]
    (hq : ∀ l : List R, IsWeaklyRegular R l → ArtinAllFields.IsCM (R ⧸ Ideal.ofList l))
    (I : Ideal R) {n : ℕ} (h : n ≤ I.height) :
    ∃ l : List R, (∀ a ∈ l, a ∈ I) ∧ IsWeaklyRegular R l ∧ l.length = n := by
  classical
  induction n with
  | zero => exact ⟨[], by simp, by simp, rfl⟩
  | succ i ih =>
    obtain ⟨l, hlI, hl, hlen⟩ := ih (le_trans (by exact_mod_cast i.le_succ) h)
    suffices ∃ x ∈ I, ∀ y, x * y ∈ Ideal.ofList l → y ∈ Ideal.ofList l by
      obtain ⟨x, hx, hr⟩ := this
      exact ⟨l ++ [x], by simpa [or_imp, forall_and, hx] using hlI,
        (append_singleton_iff l x).2 ⟨hl, hr⟩, by simp [hlen]⟩
    by_contra hne
    push Not at hne
    have := hq l hl
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.ofList l)
    have hsub : (I : Set R) ⊆ ⋃ p ∈ (↑hfin.toFinset : Set (Ideal R)), (id p : Ideal R) := by
      intro x hx
      obtain ⟨y, hy, hy0⟩ := hne x hx
      obtain ⟨P, hP, hxP⟩ := exists_min_of_zero_div (R := R ⧸ Ideal.ofList l)
        (x := Ideal.Quotient.mk _ x) (y := Ideal.Quotient.mk _ y)
        (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 hy)
        (fun e => hy0 (Ideal.Quotient.eq_zero_iff_mem.1 e))
      simp only [Set.mem_iUnion, Set.Finite.coe_toFinset]
      exact ⟨_, comap_minimal hP, hxP⟩
    obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime (⊥ : Ideal R) ⊥
      (fun q hq _ _ => (hfin.mem_toFinset.1 hq).1.1)).1 hsub
    have h1 := h.trans ((Ideal.height_mono hIp).trans (height_le_length (hfin.mem_toFinset.1 hp)))
    rw [hlen] at h1
    exact absurd (ENat.natCast_le_natCast.1 h1) (by omega)

end ArtinAllFieldsProofs.RCm2
