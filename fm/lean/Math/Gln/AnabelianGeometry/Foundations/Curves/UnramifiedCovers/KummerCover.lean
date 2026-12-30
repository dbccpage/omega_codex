import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.KummerRamificationIndex

noncomputable section

namespace PadicSections
namespace G
namespace KummerUnramifiedCover

open B V K UnramifiedGaloisCover

theorem claim_all {k F F' : Type} [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] (hF : IsFunField k F)
    (hfd : FiniteDimensional F F') {n : ℕ} (hn : 1 ≤ n) (hnk : (n : k) ≠ 0) (S : Finset F')
    (hgen : ∀ r ∈ S, ∃ (f : F) (D : HDiv k F), f ≠ 0 ∧ IsDivOf k F f (n • D) ∧
      r ^ n = algebraMap F F' f) :
    KummerTowerIndexOne.Claim (k := k) hfd (IntermediateField.adjoin F (S : Set F')) := by
  classical
  have key : ∀ T : Finset F', T ⊆ S →
      KummerTowerIndexOne.Claim (k := k) hfd (IntermediateField.adjoin F (T : Set F')) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, IntermediateField.adjoin_empty]
      exact KummerTowerIndexOne.claim_bot hfd
    | insert r T _ ih =>
      intro hT
      have hrS : r ∈ S := hT (Finset.mem_insert_self r T)
      obtain ⟨f, D, hf0, hfD, hr⟩ := hgen r hrS
      have h := KummerTowerIndexOne.claim_step hF hfd hn hnk _ (ih ((Finset.subset_insert r T).trans hT))
        hf0 hfD hr
      rw [IntermediateField.adjoin_adjoin_left] at h
      rwa [Finset.coe_insert, Set.insert_eq, Set.union_comm]
  exact key S le_rfl

theorem kummerExtensionIsUnramified_holds : KummerCoverUnramified.KummerExtensionIsUnramified := by
  intro k F F' _ _ _ _ _ _ _ _ hF hfd hgal n hn hnk S hS hgen
  have hc := claim_all hF hfd hn hnk S hgen
  rw [hS] at hc
  have hunif : ∀ (W : HPlace k F') (t : F), IsUnif (KummerCoverPlaceMap.res hfd W) t →
      IsUnif W (algebraMap F F' t) := by
    intro W t ht
    refine ⟨?_, fun a ha => hc W t ht a trivial ha⟩
    have := (KummerTowerIndexOne.lt_iff hfd W t 1).1 (by simpa using ht.1)
    simpa using this
  exact ⟨{ hfin := hfd
           hgal := hgal
           res := KummerCoverPlaceMap.res hfd
           hres := fun W => ⟨KummerCoverPlaceMap.res_over hfd W, fun t t' ht ht' => by
             have u := hunif W t ht
             rw [pow_one]
             exact le_antisymm (ht'.2 _ u.1) (u.2 t' ht'.1)⟩
           exists_place_above₆ := KummerCoverPlaceMap.fib hfd hgal
           hfree := KummerCoverPlaceMap.free hF hfd hn S hS hgen }⟩

end KummerUnramifiedCover
end G
end PadicSections
