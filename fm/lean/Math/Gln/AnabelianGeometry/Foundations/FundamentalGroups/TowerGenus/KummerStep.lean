import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.PlacesOver
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ptTwBigE_step (hK : TowerKummerTheory) {S : Set (HPlace k L)} (hT : twTowHyp k L A l S)
    (R : Subgroup (towerGaloisGroup₂ k L A l S)) (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra R
    ∀ (S' : Finset (HPlace k (towerLayerField R))), (∀ V, V ∈ S' ↔ V ∈ layerPlaces₂ R) → 1 ≤ S'.card →
    ∀ g : ℕ, IsGenus k (towerLayerField R) (g : ℤ) → ∀ f ∈ twU k (towerLayerField R) S' l, f ∉ twPow (towerLayerField R) l →
    ∀ D : HDiv k (towerLayerField R), IsDivOf k (towerLayerField R) (f : towerLayerField R) D →
    ∃ H : Subgroup (towerGaloisGroup₂ k L A l S), H ≤ R ∧ IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) ∧
      (letI := layerConstantAlgebra H
       ∃ S'' : Finset (HPlace k (towerLayerField H)), (∀ V, V ∈ S'' ↔ V ∈ layerPlaces₂ H) ∧
        ∃ g' : ℕ, IsGenus k (towerLayerField H) (g' : ℤ) ∧
          2 * (g' : ℤ) - 2 = (l : ℤ) * (2 * g - 2) +
            ((l : ℤ) - 1) * ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) ∧
          (S''.card : ℤ) = (l : ℤ) * S'.card -
            ((l : ℤ) - 1) * ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ)) := by
  letI := layerConstantAlgebra R
  intro S' hS' hs1 g hg f hf hfp D hD
  have hb := ptTwBigA_base hT
  have hk : IsAlgClosed k := hT.1
  have hlp : l.Prime := hT.2.2.2.2.2.1
  have hl0 : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hlp hl0
  have hfU : f ∈ twUSet k (towerLayerField R) (layerPlaces₂ R) (l ^ 1) := by
    obtain ⟨E, hE, hn⟩ := hf
    exact ⟨E, hE, fun V hV => by rw [pow_one]; exact hn V (fun h => hV ((hS' V).1 h))⟩
  obtain ⟨y, hy⟩ := (hK k L A l S hb z hz R hR 1).1 f hfU
  set H := ptTwBigB_H R y with hHdef
  have hle : H ≤ R := ptTwBigB_le R hR y
  have hHo : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) := ptTwBigB_open R hR y
  obtain ⟨hFR, -⟩ := ptFun_holds k L A l S hT R hR
  obtain ⟨-, g', hg', -⟩ := ptFun_holds k L A l S hT H hHo
  letI := layerFieldInclusionAlgebra hle
  letI := layerFieldConstAlgebra H
  haveI := isScalarTower_constants_layers₂ hle
  have hyp : twHyp k (towerLayerField R) g l := ⟨hk, hFR, hg, hlp.one_lt.le, hl0⟩
  have hy' : ptTwBigC_y R y ^ l = algebraMap (towerLayerField R) (layerField H) (f : towerLayerField R) := by
    apply ptTwBigC_val_inj
    rw [map_pow]
    show y ^ l = ((f : towerLayerField R) : twT k L A l S)
    rw [← hy, pow_one]
  obtain ⟨-, hgen, hcount⟩ := kummerCoverHurwitzFormula_holds k (towerLayerField R) S' g l hyp hlp f hf hfp D hD (layerField H)
    (ptTwBigC_y R y) hy' (ptTwBigC_adj R hR y)
  have hset : {W : HPlace k (layerField H) | twOverS k (towerLayerField R) S' (layerField H) W.1} =
      (letI := layerConstantAlgebra H; (layerPlaces₂ H : Set (HPlace k (towerLayerField H)))) :=
    Set.ext fun W => ptTwBigD_over hle S' hS' W
  rw [hset] at hcount
  set r := ((S'.filter fun V => ¬ (l : ℤ) ∣ D V).card : ℤ) with hr
  have hrs : r ≤ (S'.card : ℤ) := by
    rw [hr]; exact_mod_cast Finset.card_filter_le _ _
  have hl1 : (1 : ℤ) ≤ (l : ℤ) - 1 := by have := hlp.two_le; omega
  have hpos : 0 < (letI := layerConstantAlgebra H; (layerPlaces₂ H : Set (HPlace k (towerLayerField H)))).ncard := by
    have : (0 : ℤ) < (l : ℤ) * S'.card - ((l : ℤ) - 1) * r := by
      have h1 : ((l : ℤ) - 1) * r ≤ ((l : ℤ) - 1) * S'.card :=
        mul_le_mul_of_nonneg_left hrs (by omega)
      have h2 : (1 : ℤ) ≤ S'.card := by exact_mod_cast hs1
      nlinarith
    rw [← hcount] at this
    exact_mod_cast this
  letI := layerConstantAlgebra H
  have hfin := Set.finite_of_ncard_pos hpos
  refine ⟨H, hle, hHo, hfin.toFinset, fun V => Set.Finite.mem_toFinset hfin, g', hg',
    hgen g' hg', ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  exact hcount

end G
end PadicSections

end
