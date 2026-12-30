import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenGoodOfTowers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GoodMembersOfFinite
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂

theorem of_finite (hfin : ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (e : ℕ), (Tw.Floor e).Finite)
    (h13 : TowerMembersOftenGood) : InducedOftenGoodPrimeRank := by
  intro k k' L K _ _ _ _ hS hk hH T N₀
  obtain ⟨N, hN, hNp, hg⟩ := hH (max N₀ (T.d + 1))
  refine ⟨N, le_trans (le_max_left _ _) hN, hNp, fun g₀ => ?_⟩
  obtain ⟨Tw, hTN, hgap, δ, hδ, x₀, hx⟩ := hg g₀
  have hd : T.d < Tw.N := by have := le_trans (le_max_right _ _) hN; omega
  obtain ⟨c, hC, hcd, e₁, he₁⟩ := h13 k k' L K hS T Tw hk hd
  refine ⟨Tw, hTN, hgap, c, hC, hcd, δ, hδ, max x₀ e₁, fun x hx' => ?_⟩
  obtain ⟨e, hxe, he2, hcard⟩ := hx x (le_trans (le_max_left _ _) hx')
  have he : e₁ ≤ e := by exact_mod_cast (le_trans (le_trans (le_max_right _ _) hx') hxe)
  refine ⟨e, hxe, he2, hcard.trans ?_⟩
  refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ((hfin k Tw e).subset fun t ht => ht.1))
  exact fun t ht => ⟨ht.1, he₁ e he t ht.1 ht.2.1 ht.2.2⟩

end ArtinGaloisProofs.GoodMembersOfFinite
