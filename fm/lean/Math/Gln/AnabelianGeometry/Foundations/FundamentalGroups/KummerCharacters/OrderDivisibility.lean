import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.RootsInTower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.FactorizationModuloPowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain WithZero RatFuncValuations RatFuncLinearPrimes

variable {k' : Type} [Field k'] [IsAlgClosed k']

omit [IsAlgClosed k'] in
theorem place_notMem_cusps_of_ne {n : ℕ} (a : Fin n → Option k') (ha : PtNorm a)
    (c : {i : Fin n // i.1 ≠ 2} → k') (hc : ∀ i, a i.1 = some (c i))
    (u : HeightOneSpectrum k'[X]) (hu : ∀ i, u ≠ ue (c i)) : pl (some u) ∉ ptS a := by
  rintro ⟨i, hi⟩
  rw [overPt_iff_eq_pointToPlace] at hi
  cases hai : a i with
  | none => rw [hai] at hi; exact absurd hi (by simp [pointToPlace])
  | some ci =>
    rw [hai] at hi
    have hi2 : i.1 ≠ 2 := fun h2 => by rw [(ha.2 i).2.2 h2] at hai; cases hai
    have hce : ci = c ⟨i, hi2⟩ := by
      have := hc ⟨i, hi2⟩; rw [hai] at this; exact Option.some_injective _ this
    apply hu ⟨i, hi2⟩
    rw [← hce]
    exact Option.some_injective _ hi

theorem dvd_order_finite_place_of_bottom_layer {l n : ℕ} (a : Fin n → Option k') (ha : PtNorm a)
    (c : {i : Fin n // i.1 ≠ 2} → k') (hc : ∀ i, a i.1 = some (c i))
    (f : (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a)))ˣ)
    (hf : letI := layerConstantAlgebra (⊤ : Subgroup (MarkedLineGaloisGroup l a))
      f ∈ twUSet k' (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) (layerPlaces₂ (⊤ : Subgroup (MarkedLineGaloisGroup l a))) (l ^ 1)) :
    ∃ g0 : RatFunc k', g0 ≠ 0 ∧
      ((f : towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) : MarkedLineTower l a) = algebraMap (RatFunc k') (MarkedLineTower l a) g0 ∧
      ∀ u, (∀ i, u ≠ ue (c i)) → ∃ d : ℤ, (l : ℤ) ∣ d ∧ wv (some u) g0 = exp (-d) := by
  let _ := layerConstantAlgebra (⊤ : Subgroup (MarkedLineGaloisGroup l a))
  set e := ptTwBigK_e (k := k') (A := AlgebraicClosure (RatFunc k')) (l := l) (ptS a) with he
  set g0 := e.symm f with hg0
  have hfe : e g0 = f := e.apply_symm_apply _
  refine ⟨g0, fun h => f.ne_zero (by rw [← hfe, h, map_zero]), ?_, ?_⟩
  · rw [← hfe]; rfl
  intro u hu
  have hcomp : ∀ x : k', e (algebraMap k' (RatFunc k') x) =
      algebraMap k' (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) ((RingEquiv.refl k') x) := fun x => rfl
  set V : HPlace k' (RatFunc k') := pl (some u) with hVdef
  set V' := UnivB.pmap (RingEquiv.refl k') e hcomp V with hV'def
  have hV'S : V' ∉ layerPlaces₂ (⊤ : Subgroup (MarkedLineGaloisGroup l a)) := by
    rintro ⟨V₀, hV₀, hV₀e⟩
    have hcm : V'.1.comap (algebraMap (RatFunc k') (towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a)))) = V.1 := by
      ext x
      show e.symm (e x) ∈ V.1 ↔ x ∈ V.1
      rw [RingEquiv.symm_apply_apply]
    apply place_notMem_cusps_of_ne a ha c hc u hu
    have hVV : V = V₀ := Subtype.ext (hcm.symm.trans hV₀e)
    rw [← hVdef, hVV]; exact hV₀
  obtain ⟨D, hD, hdv⟩ := hf
  obtain ⟨t, ht⟩ := exists_wv_eq_exp_neg_one (k := k') (some u)
  have hu1 : IsUnif V t := (isUnif_iff _ t).2 ht
  have hu2 : IsUnif V' (e t) := (UnivB.isUnif_iff (RingEquiv.refl k') e hcomp V (e t)).2
    (by rw [RingEquiv.symm_apply_apply]; exact hu1)
  have h1 := hD V' (e t) hu2
  rw [← hfe, ← map_zpow₀] at h1
  have h2 : V.1.valuation g0 = V.1.valuation (t ^ (D V')) := by
    rw [map_zpow₀]
    have a1 := (UnivB.vle_iff (RingEquiv.refl k') e hcomp V _ _).1 h1.le
    have a2 := (UnivB.vle_iff (RingEquiv.refl k') e hcomp V _ _).1 h1.ge
    simp only [map_zpow₀, RingEquiv.symm_apply_apply] at a1 a2
    exact le_antisymm a1 a2
  refine ⟨D V', by have := hdv V' hV'S; simpa using this, ?_⟩
  rw [(pl_valuation_isEquiv_wv (some u)).eq_iff.1 h2, map_zpow₀, ht, ← exp_zsmul]
  simp

end HR
end G
end PadicSections
