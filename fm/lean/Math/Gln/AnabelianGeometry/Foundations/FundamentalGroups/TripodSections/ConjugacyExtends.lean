import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.FrobeniusOnCuspsStatement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.GoodPlaceStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.GeometricGroupStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodGroup.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TripodSections.Continuity

noncomputable section

namespace PadicSections
namespace G

open NrLE

theorem kummer_section_conj_of_conj_on_open_subgroup (hSq : CuspGeneratorsGenerate) (hGd : GoodOfDegreeOneFrobenius) (hFk : TripodGeometricGroup) (l : ℕ) (hl : l.Prime)
    (hl2 : l ≠ 2) (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K))
    (hOL : Fin0.ContainsPlacesOverPrime l S) (W : Subgroup (HE.GK K)) (hW : IsOpen (W : Set (HE.GK K)))
    (hFr0 : ∀ N : Subgroup W, N.Normal → IsOpen (N : Set W) → ∃ σ ∈ N, ∃ (p : ℕ)
      (u : ValuationSubring (HE.Cl K)), p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr p (σ : HE.GK K) u 1)
    (t t' : W →* Fin0.TripodPairGroup K l) (htπ : ∀ g, Fin0.Tpi K l (t g) = g)
    (ht'π : ∀ g, Fin0.Tpi K l (t' g) = g) (G : Subgroup W) (hGo : IsOpen (G : Set W))
    (f : Fin0.TripodPairGroup K l) (hf : f ∈ (Fin0.Tpi K l).ker) (heq : ∀ γ ∈ G, t' γ = f⁻¹ * t γ * f) :
    ∀ g, t' g = f⁻¹ * t g * f := by
  classical
  obtain ⟨_, hKc, hKt, hSepTf, -, hcj⟩ := hFk l hl hl2 K
  obtain ⟨hSep, hTf⟩ := @hSepTf inferInstance
  let τ : W →* Fin0.TripodPairGroup K l := (MulAut.conj f⁻¹).toMonoidHom.comp t
  have hτ : ∀ g, τ g = f⁻¹ * t g * f := fun g => by simp [τ]
  have hf1 : Fin0.Tpi K l f = 1 := hf
  have hτπ : ∀ g, Fin0.Tpi K l (τ g) = g := fun g => by
    simp only [hτ, map_mul, map_inv, htπ, hf1, inv_one, one_mul, mul_one]
  have hdk : ∀ g, t' g * (τ g)⁻¹ ∈ (Fin0.Tpi K l).ker := fun g => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ht'π, hτπ, mul_inv_cancel]
  let d : W → (Fin0.Tpi K l).ker := fun g => ⟨t' g * (τ g)⁻¹, hdk g⟩
  let al : W →* MulAut (Fin0.Tpi K l).ker := Fin0.AdS τ
  have hal : ∀ g (y : (Fin0.Tpi K l).ker), ((al g y : (Fin0.Tpi K l).ker) : Fin0.TripodPairGroup K l) =
      τ g * y * (τ g)⁻¹ := fun g y => MulAut.conjNormal_apply _ _
  have hcoc : IsCocycle al d := by
    intro g h
    apply Subtype.ext
    simp only [d, Subgroup.coe_mul, hal, map_mul]
    group
  have halc : ∀ g, Continuous (al g) := fun g => continuous_conjNormal_tripodKer hcj (τ g)
  have hWc : CompactSpace W :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen W hW).isCompact
  have hGfi : G.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen G hGo
    exact Subgroup.finiteIndex_of_finite_quotient
  let N := G.normalCore
  have hNo : IsOpen (N : Set W) := Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (G.normalCore_isClosed (Subgroup.isClosed_of_isOpen G hGo))
  have hdN : ∀ n ∈ N, d n = 1 := by
    intro n hn
    apply Subtype.ext
    show t' n * (τ n)⁻¹ = 1
    rw [heq n (G.normalCore_le hn), hτ, mul_inv_cancel]
  obtain ⟨σ, hσN, p, u, hp, hu, hS, hFr⟩ := hFr0 N G.normalCore_normal hNo
  have hl0 : ((l : ℕ) : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0 := fun h => hS (hOL u hu h)
  obtain ⟨hpl, -, -⟩ := hGd K l p hl hp u σ hu hFr hl0
  obtain ⟨x, hx, hxq⟩ := hSq l hl hl2 K
  have hSc : Fin0.FgSc x al σ p := by
    refine ⟨hp.two_le, fun i => ?_⟩
    have hFrτ : HE.Fr p (Fin0.Tpi K l (τ σ)) u 1 := by rw [hτπ]; exact hFr
    have hq := hxq p hp hpl u hu hl0 (τ σ) hFrτ i
    obtain ⟨g, hg, hge⟩ := hq
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    rw [hal, hge]
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_inv]
  intro g
  have h1 := fin0Up_of deviation_filtration_rigid (Fin0.Tpi K l).ker (Fin 2) x hx hSep hTf W al halc d hcoc N
    G.normalCore_normal hdN σ hσN p hSc g
  have h2 : t' g * (τ g)⁻¹ = 1 := congrArg Subtype.val h1
  rw [← hτ]; exact mul_inv_eq_one.mp h2

end G
end PadicSections
