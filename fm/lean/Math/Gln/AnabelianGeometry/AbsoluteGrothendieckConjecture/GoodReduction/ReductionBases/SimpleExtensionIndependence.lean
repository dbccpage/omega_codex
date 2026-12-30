import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceReductionStatement

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)

open scoped IntermediateField
variable {K : Type} [Field K] {F : Type} [Field F] [Algebra K F]

theorem on_den {ι : Type} [Fintype ι] (s : F) (c : ι → K⟮s⟯) :
    ∃ (d : K[X]) (q : ι → K[X]), aeval s d ≠ 0 ∧ ∀ i : ι, aeval s d * (c i : F) = aeval s (q i) := by
  classical
  have h : ∀ i : ι, ∃ n m : K[X], aeval s m ≠ 0 ∧ aeval s m * (c i : F) = aeval s n := fun i => by
    obtain ⟨n, m, e⟩ := (IntermediateField.mem_adjoin_simple_iff K (c i : F)).1 (c i).2
    by_cases hm : aeval s m = 0
    · exact ⟨0, 1, by simp, by simp [e, hm]⟩
    · exact ⟨n, m, hm, by rw [e, mul_div_cancel₀ _ hm]⟩
  choose n m hm e using h
  refine ⟨∏ i : ι, m i, fun i => (∏ j ∈ Finset.univ.erase i, m j) * n i, ?_, fun i => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hm i
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_assoc, e]

theorem on_pow {s : F} (hs : Transcendental K s) : LinearIndependent K fun n : ℕ => s ^ n := by
  have h := (basisMonomials K).linearIndependent.map' (aeval s : K[X] →ₐ[K] F).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hs))
  have e : (fun n : ℕ => s ^ n) = ⇑(aeval s : K[X] →ₐ[K] F).toLinearMap ∘ ⇑(basisMonomials K) := by
    ext n
    simp [aeval_monomial]
  rw [e]
  exact h

theorem on_trans {s : F} (h : LinearIndependent K fun n : ℕ => s ^ n) : Transcendental K s := by
  refine transcendental_iff.2 fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  ext n
  by_cases hn : n < p.natDegree + 1
  · exact linearIndependent_iff'.1 h _ _ hp n (Finset.mem_range.2 hn)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem on_pow_mul {ι : Type} {s : F} (hs : Transcendental K s) (c : ι → F) (hc : LinearIndependent K⟮s⟯ c) :
    LinearIndependent K fun p : ℕ × ι => s ^ p.1 * c p.2 := by
  have h : LinearIndependent K fun n : ℕ => IntermediateField.AdjoinSimple.gen K s ^ n :=
    LinearIndependent.of_comp K⟮s⟯.val.toLinearMap (on_pow hs)
  exact linearIndependent_smul h hc

theorem on_expand {ι : Type} [Fintype ι] (s : F) (u : ι → F) (q : ι → K[X]) :
    ∃ n : ℕ, (∀ i : ι, (q i).natDegree < n) ∧ ∑ i : ι, aeval s (q i) * u i =
      ∑ p ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (q p.2).coeff p.1 • (s ^ p.1 * u p.2) := by
  have h : ∀ i : ι, (q i).natDegree < (∑ j : ι, (q j).natDegree) + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j : ι => (q j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  refine ⟨_, h, ?_⟩
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_eq_sum_range' (h i), Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _

theorem on_of_pow {ι : Type} [Fintype ι] (s : F) (u : ι → F)
    (h : LinearIndependent K fun p : ℕ × ι => s ^ p.1 * u p.2) : LinearIndependent K⟮s⟯ u := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  obtain ⟨d, q, hd, e⟩ := on_den s c
  obtain ⟨n, hn, e2⟩ := on_expand s u q
  have h1 : ∑ j : ι, aeval s (q j) * u j = 0 := by
    have := congrArg (fun z : F => aeval s d * z) hc
    rw [mul_zero, Finset.mul_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [← e, mul_assoc]; rfl
  have h2 : q i = 0 := by
    ext m
    by_cases hm : m < n
    · exact linearIndependent_iff'.1 h _ _ (e2.symm.trans h1) (m, i) (by simpa using hm)
    · exact coeff_eq_zero_of_natDegree_lt (by have := hn i; omega)
  have h3 := e i
  rw [h2, map_zero] at h3
  exact Subtype.ext ((mul_eq_zero.1 h3).resolve_left hd)

end
end AbsoluteGrothendieck.ReductionOfPlaces
