import Mathlib
namespace ArtinSoluble.CA
open Polynomial
variable {R : Type} [CommRing R] (I : Ideal R)

theorem exists_standard_basis (hI : I.FG) [IsNoetherianRing (R ⧸ I)] (J : Ideal R) :
    ∃ (D : ℕ) (J' : Ideal R), J'.FG ∧ J' ≤ J ∧ ∀ n, J ⊓ I ^ n ≤ I ^ (n - D) * J' ⊔ I ^ (n + 1) := by
  classical
  have key : ∀ (P : Type) [CommRing P] [Algebra R P] [Algebra.FiniteType R P] (s : Set P),
      ∃ t : Finset P, ↑t ⊆ s ∧ s ⊆ (Ideal.span t ⊔ I.map (algebraMap R P) : Ideal P) := by
    intro P _ _ _ s
    let q := Ideal.Quotient.mk (I.map (algebraMap R P))
    have : Algebra.FiniteType (R ⧸ I) (P ⧸ I.map (algebraMap R P)) := .of_restrictScalars_finiteType R _ _
    have := Algebra.FiniteType.isNoetherianRing (R ⧸ I) (P ⧸ I.map (algebraMap R P))
    obtain ⟨u, hu, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (q '' s)))
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hu
    refine ⟨t, ht, fun x hx => Ideal.mem_quotient_iff_mem_sup.1 ?_⟩
    rw [Ideal.map_span, ← Finset.coe_image]
    exact e.le (Submodule.subset_span ⟨x, hx, rfl⟩)
  have : Algebra.FiniteType R (reesAlgebra I) := ⟨(Subalgebra.fg_top _).2 (reesAlgebra.fg hI)⟩
  obtain ⟨t, ht, hs⟩ := key (reesAlgebra I) {f | ∀ n, f.1.coeff n ∈ J}
  obtain ⟨D, hD⟩ : ∃ D, ∀ f ∈ t, f.1.natDegree ≤ D := ⟨_, fun f hf => Finset.le_sup (f := fun f : reesAlgebra I => f.1.natDegree) hf⟩
  let J' : Ideal R := Ideal.span (t.biUnion fun f => f.1.coeffs)
  refine ⟨D, J', ⟨_, rfl⟩, Ideal.span_le.2 fun a ha => ?_, fun n a ha => ?_⟩
  · obtain ⟨f, hf, h⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 h
    exact ht hf n
  let Q : Ideal (reesAlgebra I) :=
    { carrier := {f | ∀ n, f.1.coeff n ∈ I ^ (n - D) * J' ⊔ I ^ (n + 1)}
      zero_mem' := fun n => by simp
      add_mem' := fun a b n => by simpa using add_mem (a n) (b n)
      smul_mem' := fun c f h n => by
        show (c.1 * f.1).coeff n ∈ _
        rw [coeff_mul]
        refine sum_mem fun x hx => ?_
        replace hx : x.1 + x.2 = n := by simpa using hx
        have := Ideal.mul_mem_mul (c.2 x.1) (h x.2)
        rw [Ideal.mul_sup, ← mul_assoc, ← pow_add, ← pow_add] at this
        refine SetLike.le_def.1 ?_ this
        exact sup_le_sup (Ideal.mul_mono_left (Ideal.pow_le_pow_right (by omega))) (Ideal.pow_le_pow_right (by omega)) }
  have hQ : Ideal.span t ⊔ I.map (algebraMap R _) ≤ Q := by
    refine sup_le (Ideal.span_le.2 fun f hf n => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha n => ?_)
    · by_cases h : f.1.coeff n = 0
      · simp [h]
      rw [Nat.sub_eq_zero_of_le ((le_natDegree_of_ne_zero h).trans (hD f hf)), pow_zero, one_mul]
      exact Ideal.mem_sup_left (Ideal.subset_span (Finset.mem_biUnion.2 ⟨f, hf, coeff_mem_coeffs h⟩))
    · refine Ideal.mem_sup_right (show (C a).coeff n ∈ _ from ?_)
      cases n <;> simp [ha]
  simpa using hQ (hs (a := ⟨monomial n a, reesAlgebra.monomial_mem.2 ha.2⟩) fun k => by
    simp only [coeff_monomial]; split_ifs; exacts [ha.1, zero_mem _]) n

theorem isNoetherianRing_of_isAdicComplete (hI : I.FG) [IsNoetherianRing (R ⧸ I)] [IsAdicComplete I R] :
    IsNoetherianRing R := by
  refine (isNoetherianRing_iff_ideal_fg R).2 fun J => ?_
  obtain ⟨D, J', fg, le, h⟩ := exists_standard_basis I hI J
  suffices J ≤ J' from le_antisymm le this ▸ fg
  obtain ⟨k, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have mem : ∀ c : Fin k → R, ∑ i, c i * g i ∈ Submodule.span R (Set.range g) := fun c =>
    (Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, rfl⟩
  intro a ha
  have step : ∀ n (c : Fin k → R), a - ∑ i, c i * g i ∈ I ^ n →
      ∃ d : Fin k → R, (∀ i, c i - d i ∈ I ^ (n - D)) ∧ a - ∑ i, d i * g i ∈ I ^ (n + 1) := fun n c hc => by
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 (h n ⟨sub_mem ha (le (mem c)), hc⟩)
    obtain ⟨d, hd, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ g x).1 hx
    rw [Finsupp.sum_fintype _ _ (by simp)] at e
    refine ⟨fun i => c i + d i, by simpa using hd, ?_⟩
    simpa [add_mul, Finset.sum_add_distrib, ← sub_sub, ← e] using hy
  choose! next h1 h2 using step
  let c : ℕ → Fin k → R := fun n => Nat.rec 0 next n
  have hc : ∀ n, a - ∑ i, c n i * g i ∈ I ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact h2 n _ ih
  have lim : ∀ i, ∃ L, ∀ n, c (n + D) i - L ∈ I ^ n := fun i => by
    have := IsPrecomplete.prec' (I := I) fun n => c (n + D) i
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
    refine this fun {m n} l => ?_
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l ih =>
      rw [← sub_add_sub_cancel _ (c (n + D) i), Nat.add_right_comm]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega) (h1 (n + D) _ (hc _) i))
  choose L hL using lim
  suffices a - ∑ i, L i * g i = 0 from sub_eq_zero.1 this ▸ mem L
  refine IsHausdorff.haus' (I := I) _ fun n => ?_
  simpa [SModEq.zero, sub_mul] using add_mem (Ideal.pow_le_pow_right (Nat.le_add_right n D) (hc (n + D)))
    (Ideal.sum_mem _ (t := Finset.univ) fun i _ => Ideal.mul_mem_right (g i) _ (hL i n))

end ArtinSoluble.CA
