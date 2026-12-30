import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.FiniteSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.RiemannHurwitzWithPoints₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem mul_card_le_finsum_sub_one_add_card {α β : Type} (π : α → β) (e : α → ℤ) (d : ℤ) (S : Finset β) (S' : Finset α)
    (h1 : ∀ a, 1 ≤ e a) (hs : (Function.support fun a => e a - 1).Finite)
    (hd : ∀ b, ∑ᶠ a ∈ {a | π a = b}, e a = d) (hS : ∀ a, π a ∈ S → a ∈ S') :
    d * S.card ≤ ∑ᶠ a, (e a - 1) + S'.card := by
  classical
  let U := S'.filter fun a => π a ∈ S
  have k1 : ∑ a ∈ U, e a = d * S.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := U) (t := S) (g := π) fun a ha => (Finset.mem_filter.1 ha).2]
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← hd b, ← finsum_mem_coe_finset]
    refine finsum_mem_congr (Set.ext fun a => ?_) fun _ _ => rfl
    simp only [U, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨hS a (h ▸ hb), h ▸ hb⟩, h⟩⟩
  have k2 : ∑ a ∈ U, (e a - 1) ≤ ∑ᶠ a, (e a - 1) := by
    rw [finsum_eq_sum_of_support_subset (s := U ∪ hs.toFinset) _ fun a ha => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inr ha]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun a _ _ => sub_nonneg.2 (h1 a)
  have k3 : (U.card : ℤ) ≤ S'.card := by exact_mod_cast Finset.card_filter_le _ _
  rw [Finset.sum_sub_distrib, k1, Finset.sum_const, nsmul_eq_mul, mul_one] at k2
  linarith

theorem riemannHurwitz_with_points : RiemannHurwitzWithPoints := by
  intro k _ _ _ M _ _ _ _ _ M' _ _ _ _ _ _ _ _ S S' hS
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M M'
  choose π hπ using hπ0
  choose tb htb using fun b : Place k M => exists_isUnif_thm b
  let e : Place k M' → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M M' (tb (π V')))
  have he : ∀ (V' : Place k M') (V0 : Place k M) (s : M),
      V'.1.comap (algebraMap M M') = V0.1 → IsUnif V0 s → e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M M' s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨hs, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k M M' e he
  have hset : ∀ b : Place k M, {V' : Place k M' | V'.1.comap (algebraMap M M') = b.1} = {V' | π V' = b} :=
    fun b => Set.ext fun V' => ⟨fun h => Subtype.ext ((hπ V').symm.trans h), fun h => by
      show _ = _
      rw [hπ V', show π V' = b from h]⟩
  have hc := mul_card_le_finsum_sub_one_add_card π e (Module.finrank M M') S S'
    (fun V' => (hF2 (π V') _ (htb _)).2.1 V' (hπ V')) hs (fun b => by
      rw [← (hF2 b _ (htb b)).2.2, hset b]
      exact finsum_mem_congr rfl fun V' hV' => by
        show FunctionFieldAdelesRiemannRoch.ord V' _ = _
        rw [show π V' = b from hV']) (fun V' hV' => hS V' _ hV' (hπ V'))
  rw [hrh, mul_add]
  linarith

end AbsoluteGrothendieck.ProPCurveIsomorphisms.RiemannHurwitzWithPoints₂
