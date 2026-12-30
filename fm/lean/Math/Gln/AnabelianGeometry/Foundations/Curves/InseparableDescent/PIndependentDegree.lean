import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.DerivationExists

noncomputable section

open Classical Polynomial IntermediateField Module

namespace PadicSections.G.DegreeAscent

open PadicSections.G.DerivationExtensionMinpoly

theorem degUp {F E : Type} [Field F] [Field E] [Algebra F E] (p : ℕ) (hp : p.Prime) [CharP E p]
    (T : Finset E) (hpow : ∀ y ∈ T, ∃ a : F, algebraMap F E a = y ^ p)
    (hind : ∀ y ∈ T, y ∉ adjoin F ((T.erase y : Finset E) : Set E)) :
    finrank F (adjoin F (T : Set E)) = p ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    have hpow' : ∀ z ∈ T, ∃ a : F, algebraMap F E a = z ^ p :=
      fun z hz => hpow z (Finset.mem_insert_of_mem hz)
    have hind' : ∀ z ∈ T, z ∉ adjoin F ((T.erase z : Finset E) : Set E) := by
      intro z hz hmem
      refine hind z (Finset.mem_insert_of_mem hz) (adjoin.mono F _ _ ?_ hmem)
      intro w hw
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
        Finset.coe_insert, Set.mem_insert_iff] at hw ⊢
      exact ⟨Or.inr hw.1, hw.2⟩
    have hT := ih hpow' hind'
    set K := adjoin F (T : Set E) with hK
    obtain ⟨a, ha⟩ := hpow y (Finset.mem_insert_self y T)
    have hyK : y ∉ K := by
      have := hind y (Finset.mem_insert_self y T)
      rwa [Finset.erase_insert hy] at this
    have hcK : CharP K p := (RingHom.charP_iff_charP (algebraMap K E) p).2 inferInstance
    set a' : K := algebraMap F K a
    have ha' : algebraMap K E a' = y ^ p := by
      rw [← ha, ← IsScalarTower.algebraMap_apply]
    have hx : ∀ b : K, algebraMap K E b ≠ y := fun b hb => hyK (hb ▸ b.2)
    have hm := minpoly_eq p hp y a' ha' hx
    have hint : IsIntegral K y := by
      refine ⟨X ^ p - C a', monic_X_pow_sub_C a' hp.ne_zero, ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ha', sub_self]
    have hdeg : finrank K K⟮y⟯ = p := by
      rw [adjoin.finrank hint, hm, natDegree_X_pow_sub_C]
    have heq : adjoin F ((insert y T : Finset E) : Set E) = (adjoin K {y}).restrictScalars F := by
      rw [hK, adjoin_adjoin_left, Finset.coe_insert, Set.insert_eq, Set.union_comm]
    rw [heq, Finset.card_insert_of_notMem hy, pow_succ, ← hT, ← hdeg]
    exact (Module.finrank_mul_finrank F K (adjoin K {y})).symm

end PadicSections.G.DegreeAscent
