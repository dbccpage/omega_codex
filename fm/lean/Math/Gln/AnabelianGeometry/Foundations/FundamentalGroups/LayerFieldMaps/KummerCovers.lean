import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCovers.RootExistence
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.NotPower

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def stabilizerIn (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : Subgroup (fullTowerGaloisGroup k L A l) :=
  H ⊓ MulAction.stabilizer (fullTowerGaloisGroup k L A l) y

theorem stabilizerIn_le (H : Subgroup (fullTowerGaloisGroup k L A l)) (y : maximalProLExtension k L A l) : stabilizerIn H y ≤ H :=
  inf_le_left

theorem fixedLayer_le_of_le {S H : Subgroup (fullTowerGaloisGroup k L A l)} (h : S ≤ H) : fixedLayer H ≤ fixedLayer S := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  exact fun g hg => hx g (h hg)

abbrev layerInclusionAlgebra {S H : Subgroup (fullTowerGaloisGroup k L A l)} (h : S ≤ H) : Algebra (fixedLayer H) (fixedLayer S) :=
  (IntermediateField.inclusion (fixedLayer_le_of_le h)).toAlgebra

abbrev layerConstantsAlgebra {S H : Subgroup (fullTowerGaloisGroup k L A l)} (h : S ≤ H) : Algebra (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S) :=
  ((IntermediateField.inclusion (fixedLayer_le_of_le h)).toRingHom.comp
    (algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H))).toAlgebra

abbrev layerDegree {S H : Subgroup (fullTowerGaloisGroup k L A l)} (h : S ≤ H) : ℕ :=
  @Module.finrank (fixedLayer H) (fixedLayer S) _ _ (layerInclusionAlgebra h).toModule

theorem isScalarTower_layerConstants {S H : Subgroup (fullTowerGaloisGroup k L A l)} (h : S ≤ H) :
    @IsScalarTower (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) (fixedLayer S) _ (layerInclusionAlgebra h).toSMul (layerConstantsAlgebra h).toSMul :=
  @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _ (layerInclusionAlgebra h) (layerConstantsAlgebra h) (fun _ => rfl)

theorem partnerSubgroup_mono (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) {S H : Subgroup (fullTowerGaloisGroup k L A l)}
    (h : S ≤ H) : partnerSubgroup₂ al S ≤ partnerSubgroup₂ al H :=
  Subgroup.map_mono h

end

theorem layerDegree_congr {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} {H S₁ S₂ : Subgroup (fullTowerGaloisGroup k L A l)} (h₁ : S₁ ≤ H) (h₂ : S₂ ≤ H) (e : S₁ = S₂) :
    layerDegree h₁ = layerDegree h₂ := by
  subst e
  rfl

theorem not_dvd_of_isReducedDivisor {k F : Type} [Field k] [Field F] [Algebra k F] {E : HDiv k F}
    (hred : IsReducedDivisor E) {l : ℕ} (hl : l.Prime) (V : HPlace k F) (hV : E V ≠ 0) :
    ¬ (l : ℤ) ∣ E V := by
  intro hd
  have h1 : (l : ℤ) ∣ 1 := by
    rcases hred V with h | h | h
    · rw [h] at hd; exact (dvd_neg.1 hd)
    · exact absurd h hV
    · rw [h] at hd; exact hd
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact hl.one_lt.ne' (by exact_mod_cast this)

def TowerHasLthRoots : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A → ∀ h : maximalProLExtension k L A l, ∃ y : maximalProLExtension k L A l, y ^ l = h

def RootStabilizerOpen : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ h ∈ fixedLayer H, ∀ y : maximalProLExtension k L A l, y ^ l = h → (¬ ∃ c ∈ fixedLayer H, c ^ l = h) →
      IsOpen (stabilizerIn H y : Set (fullTowerGaloisGroup k L A l)) ∧ y ∈ fixedLayer (stabilizerIn H y) ∧
        layerDegree (stabilizerIn_le H y) = l

def KummerPartnerStabilizers : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    towerPairHypotheses p l k L A k' L' A' al → TowerKummerRelationProps al z z' →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ h ∈ fixedLayer H, ∀ h'' ∈ fixedLayer (partnerSubgroup₂ al H), TowerKummerRelation al z z' H 1 h h'' →
    ∀ (y : maximalProLExtension k L A l) (y'' : maximalProLExtension k' L' A' l), y ^ l = h → y'' ^ l = h'' →
      partnerSubgroup₂ al (stabilizerIn H y) = stabilizerIn (partnerSubgroup₂ al H) y''

def UpperLayerFunField : Prop :=
  ∀ (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    p.Prime → l.Prime → l ≠ p → fullTowerHypotheses p l k L A →
    ∀ H S : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    IsOpen (S : Set (fullTowerGaloisGroup k L A l)) → ∀ hSH : S ≤ H,
      letI := layerConstantsAlgebra hSH; IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S)

def UpperLayerPlaceBijection : Prop :=
  LayerPlaceBijection → PlaceBijectionKeepsPrincipal → LayerConstantsFunField →
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H S : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    IsOpen (S : Set (fullTowerGaloisGroup k L A l)) → ∀ hSH : S ≤ H,
    ∀ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)) →
      letI := layerInclusionAlgebra hSH; letI := layerConstantsAlgebra hSH
      letI := layerInclusionAlgebra (partnerSubgroup_mono al hSH); letI := layerConstantsAlgebra (partnerSubgroup_mono al hSH)
      ∃ be₁ : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S) ≃
          HPlace (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al S)),
        (∀ D : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S), D ∈ Prin (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S) ↔
          DivisorPushforward be₁ D ∈ Prin (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al S))) ∧
        ∀ (V : layerPlace H) (V₁ : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S)), PlaceLiesOver₂ V₁ V ↔ PlaceLiesOver₂ (be₁ V₁) (bH V)

def KummerPartnerOrderCoprime : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l), towerPairHypotheses p l k L A k' L' A' al →
    TowerKummerRelationProps al z z' → matchesPlacesByInertia al be → TowerPlaceMatchingProps al z z' be → KeepsPrincipalDivisorsOnLayers al be →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)) →
    ∀ (h : fixedLayer H) (h'' : fixedLayer (partnerSubgroup₂ al H)), TowerKummerRelation al z z' H 1 h h'' →
    ∀ (E : HDiv (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H)) (D'' : HDiv (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H))),
      IsDivOf (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) h E →
      IsDivOf (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) h'' D'' →
      ∀ V : layerPlace H, ¬ (l : ℤ) ∣ E V → ¬ (l : ℤ) ∣ D'' (bH V)

theorem layerKummerCovers_of (hS : LayerConstantsFunField) (hB : LayerPlaceBijection) (hP : PlaceBijectionKeepsPrincipal) (hR : TowerHasLthRoots)
    (hSt : RootStabilizerOpen) (hPa : KummerPartnerStabilizers) (hU : UpperLayerFunField) (hPl : UpperLayerPlaceBijection)
    (hUn : KummerPartnerOrderCoprime) : LayerKummerCovers := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hb hA hL H hO hN bH hW h E hnc hE
    hred hE0 h' hE'
  obtain ⟨hp, hl, hlp, hs, hs', -, -⟩ := id hH
  have hO' := partnerSubgroup_isOpen al H hO
  obtain ⟨-, n1, a1, f1⟩ := hS p l k L A hp hl hlp hs H hO
  obtain ⟨-, n2, a2, f2⟩ := hS p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hO'
  haveI := a1
  haveI := a2
  have hh0 : h ≠ 0 := fun e => hnc ⟨0, by rw [e, map_zero]⟩
  have hh0M : (h : maximalProLExtension k L A l) ≠ 0 := fun e => hh0 (Subtype.ext e)
  have hEx : ∃ V, ¬ (l : ℤ) ∣ E V := by
    obtain ⟨V, hV⟩ : ∃ V, E V ≠ 0 := by
      by_contra hc0
      push_neg at hc0
      exact hE0 (Finsupp.ext hc0)
    exact ⟨V, not_dvd_of_isReducedDivisor hred hl V hV⟩
  have hnp := not_exists_pow_eq_of_not_dvd_divisor f1 hl hE hEx
  have hnpM : ¬ ∃ c ∈ fixedLayer H, c ^ l = (h : maximalProLExtension k L A l) := by
    rintro ⟨c, hc, e⟩
    exact hnp ⟨⟨c, hc⟩, Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact e)⟩
  obtain ⟨y, hy⟩ := hR p l k L A hp hl hlp hs h
  obtain ⟨hSO, hyS, hdeg⟩ := hSt p l k L A hp hl hlp hs H hO h h.2 y hy hnpM
  have hSH : stabilizerIn H y ≤ H := stabilizerIn_le H y
  obtain ⟨h'', hh''m, hK''⟩ := (hK.2.2 H hO 1).1 h h.2 hh0M
  have hnp'' : ¬ ∃ c ∈ fixedLayer (partnerSubgroup₂ al H), c ^ l = h'' := by
    intro hc
    have h4 := ((hK.2.2 H hO 1).2.2.2.1 h h.2 h'' hh''m hK'').2 (by simpa only [pow_one] using hc)
    exact hnpM (by simpa only [pow_one] using h4)
  obtain ⟨y'', hy''⟩ := hR p l k' L' A' hp hl hlp hs' h''
  obtain ⟨-, hyS'', hdeg''⟩ :=
    hSt p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) hO' h'' hh''m y'' hy'' hnp''
  have hEq := hPa p l k L A k' L' A' al z z' hH hK H hO h h.2 h'' hh''m hK'' y y'' hy hy''
  have hSO' := partnerSubgroup_isOpen al (stabilizerIn H y) hSO
  have hyS' : y'' ∈ fixedLayer (partnerSubgroup₂ al (stabilizerIn H y)) := by rw [hEq]; exact hyS''
  have hdeg' : layerDegree (partnerSubgroup_mono al hSH) = l :=
    (layerDegree_congr _ _ hEq).trans hdeg''
  have hF1 := hU p l k L A hp hl hlp hs H (stabilizerIn H y) hO hSO hSH
  have hF1' := hU p l k' L' A' hp hl hlp hs' (partnerSubgroup₂ al H) (partnerSubgroup₂ al (stabilizerIn H y)) hO' hSO'
    (partnerSubgroup_mono al hSH)
  obtain ⟨be₁, hprin₁, hov⟩ := hPl hB hP hS p l k L A k' L' A' al z z' be hH hK hb hA hL H
    (stabilizerIn H y) hO hSO hSH bH hW
  have hh''0 : (⟨h'', hh''m⟩ : fixedLayer (partnerSubgroup₂ al H)) ≠ 0 := fun e => hK''.2.1 (congrArg Subtype.val e)
  obtain ⟨-, -, hdv', -, -, -, -⟩ := PadicSections.V.CBaseT_base _ _ f2
  obtain ⟨D'', hD''⟩ := hdv' _ hh''0
  have hram : ∀ V, E V ≠ 0 → ¬ (l : ℤ) ∣ D'' (bH V) := fun V hV =>
    hUn p l k L A k' L' A' al z z' be hH hK hb hA hL H hO bH hW h ⟨h'', hh''m⟩ hK'' E D'' hE hD'' V
      (not_dvd_of_isReducedDivisor hred hl V hV)
  letI i1 := layerInclusionAlgebra hSH
  letI i2 := layerConstantsAlgebra hSH
  haveI i3 := isScalarTower_layerConstants hSH
  letI j1 := layerInclusionAlgebra (partnerSubgroup_mono al hSH)
  letI j2 := layerConstantsAlgebra (partnerSubgroup_mono al hSH)
  haveI j3 := isScalarTower_layerConstants (partnerSubgroup_mono al hSH)
  have hyl : (⟨y, hyS⟩ : fixedLayer (stabilizerIn H y)) ^ l =
      algebraMap (fixedLayer H) (fixedLayer (stabilizerIn H y)) h :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hy)
  have hyl'' : (⟨y'', hyS'⟩ : fixedLayer (partnerSubgroup₂ al (stabilizerIn H y))) ^ l =
      algebraMap (fixedLayer (partnerSubgroup₂ al H)) (fixedLayer (partnerSubgroup₂ al (stabilizerIn H y))) ⟨h'', hh''m⟩ :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hy'')
  obtain ⟨y', hy'⟩ := gLCovCore _ _ _ _ _ _ f1 hF1 f2 hF1' l hl n1 n2 hdeg hdeg' bH be₁ hov
    hprin₁ h E hh0 hE hred _ hyl h' hE' _ D'' hh''0 hD'' hram _ hyl''
  exact ⟨_, _, inferInstance, inferInstance, i1, j1, i2, j2, i3, j3, be₁, _, y', hF1, hF1', hdeg,
    hdeg', hyl, hy', hprin₁, hov⟩

end G
end PadicSections

end
