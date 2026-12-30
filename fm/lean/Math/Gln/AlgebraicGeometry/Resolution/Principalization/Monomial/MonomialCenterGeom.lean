import Mathlib
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.ClopenPiece
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.Monomial
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialChartFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialComponentsGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialCenterGeom

theorem isClosed_sUnion_components (T : MarkedTriple.{u}) (hT : T.Valid)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ components T.boundary J) :
    IsClosed (⋃₀ 𝒞) := by
  classical
  have hfin : 𝒞.Finite := Set.Finite.subset (components_finite T hT J) h𝒞
  rw [Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion
    (fun C hC => isClosed_of_mem_components_list T.boundary J C (h𝒞 hC))

theorem isClosed_componentsOpens (T : MarkedTriple.{u}) (hT : T.Valid)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ components T.boundary J)
    (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    IsClosed ((componentsOpens T.boundary J 𝒞 hop : Set ↥(interIdeal T.boundary J).subscheme)) := by
  have hK : IsClosed (⋃₀ 𝒞) := isClosed_sUnion_components T hT J 𝒞 h𝒞
  have h1 : IsOpen ((⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)ᶜ) := by
    rw [← Set.preimage_compl]
    exact ((interIdeal T.boundary J).subschemeι ⁻¹ᵁ ⟨(⋃₀ 𝒞)ᶜ, hK.isOpen_compl⟩).isOpen
  exact isOpen_compl_iff.mp h1

theorem componentsIdeal_eq_pieceIdeal (T : MarkedTriple.{u})
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    componentsIdeal T.boundary J 𝒞 hop
      = pieceIdeal (interIdeal T.boundary J) (componentsOpens T.boundary J 𝒞 hop) := by
  rw [componentsIdeal_eq, pieceIdeal_eq]

theorem center_smooth : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ components T.boundary J,
        ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          AlgebraicGeometry.Smooth
            ((componentsIdeal T.boundary J 𝒞 hop).subschemeι ≫ T.structMap) := by
  intro T hT J 𝒞 h𝒞 hop
  have hsm : AlgebraicGeometry.Smooth ((interIdeal T.boundary J).subschemeι ≫ T.structMap) :=
    MonomialChart.stratum_smooth T hT J
  rw [componentsIdeal_eq_pieceIdeal T J 𝒞 hop]
  exact smooth_subschemeι_pieceIdeal_comp (interIdeal T.boundary J)
    (componentsOpens T.boundary J 𝒞 hop)
    (isClosed_componentsOpens T hT J 𝒞 h𝒞 hop) T.structMap

theorem markedOrderReductionField1 : ∀ (T : MarkedTriple.{u}), T.Valid →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ 𝒞 ⊆ components T.boundary J,
        ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
          CoordinatesDef1 T.structMap (componentsIdeal T.boundary J 𝒞 hop) T.boundary := by
  classical
  intro T hT J 𝒞 h𝒞 hop
  refine coordinates_lemma14 ?_
  intro x hx
  have hWcl : IsClosed
      ((componentsOpens T.boundary J 𝒞 hop : Set ↥(interIdeal T.boundary J).subscheme)) :=
    isClosed_componentsOpens T hT J 𝒞 h𝒞 hop
  have hce : componentsIdeal T.boundary J 𝒞 hop
      = pieceIdeal (interIdeal T.boundary J) (componentsOpens T.boundary J 𝒞 hop) :=
    componentsIdeal_eq_pieceIdeal T J 𝒞 hop
  have hximg : x ∈ ⇑(interIdeal T.boundary J).subschemeι.base ''
      ((componentsOpens T.boundary J 𝒞 hop : Set ↥(interIdeal T.boundary J).subscheme)) := by
    rw [← support_pieceIdeal (interIdeal T.boundary J)
      (componentsOpens T.boundary J 𝒞 hop) hWcl, ← hce]
    exact hx
  obtain ⟨U₁, hxU₁, hU₁⟩ := exists_opens_preimage_le (interIdeal T.boundary J)
    (componentsOpens T.boundary J 𝒞 hop) x hximg
  obtain ⟨U₀, hxU₀, m, c₀, a, ha1, ha2, ha3⟩ :=
    (((coordinates_lemma28 T.structMap T.boundary).mp hT.snc).2 x).exists_chart
  have hxV : x ∈ U₀ ⊓ U₁ := ⟨hxU₀, hxU₁⟩
  have hxsupp : x ∈ ((interIdeal T.boundary J).support : Set ↥T.scheme) := by
    have hxs : x ∈ ⋃₀ 𝒞 := by
      rw [← componentsIdeal_support_eq_sUnion T hT J 𝒞 h𝒞 hop]
      exact hx
    obtain ⟨C, hC, hxC⟩ := hxs
    exact (h𝒞 hC).2.1 hxC
  have hbs : restrictIdeal (interIdeal T.boundary J) (U₀ ⊓ U₁)
      = ⨆ j ∈ J, restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) :=
    MonomialChart.restrictIdeal_biSup_finset (U₀ ⊓ U₁) (fun j => T.boundary.get j) J
  have h4 : restrictIdeal (componentsIdeal T.boundary J 𝒞 hop) (U₀ ⊓ U₁)
      = restrictIdeal (interIdeal T.boundary J) (U₀ ⊓ U₁) := by
    rw [hce]
    exact restrictIdeal_pieceIdeal_of_preimage_le (interIdeal T.boundary J)
      (componentsOpens T.boundary J 𝒞 hop) hWcl (U₀ ⊓ U₁)
      (le_trans (Scheme.Hom.preimage_mono _ inf_le_right) hU₁)
  have hJsome : ∀ j ∈ J, ∃ t : Fin m, a (j : ℕ) = some t := by
    intro j hj
    by_cases hn : a (j : ℕ) = none
    · exfalso
      have htop : restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) = ⊤ :=
        restrictIdeal_eq_top_of_le (T.boundary.get j) inf_le_left
          (ha2 (j : ℕ) j.isLt hn)
      have hle : restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)
          ≤ ⨆ i ∈ J, restrictIdeal (T.boundary.get i) (U₀ ⊓ U₁) :=
        le_iSup₂ (f := fun (i : Fin T.boundary.length) (_ : i ∈ J) =>
          restrictIdeal (T.boundary.get i) (U₀ ⊓ U₁)) j hj
      rw [htop] at hle
      have htop' : restrictIdeal (interIdeal T.boundary J) (U₀ ⊓ U₁) = ⊤ :=
        hbs.trans (top_le_iff.mp hle)
      exact Scheme.IdealSheafData.notMem_support_of_comap_ι_eq_top (interIdeal T.boundary J)
        htop' hxV hxsupp
    · exact Option.ne_none_iff_exists'.mp hn
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t => ∃ j ∈ J, a (j : ℕ) = some t), by intro t; simp⟩
  have key : ∀ j ∈ J, ∃ t : Fin m, t ∈ S ∧
      restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)
        = (c₀.restrict (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t} := by
    intro j hj
    obtain ⟨t, hat⟩ := hJsome j hj
    exact ⟨t, (hS t).mpr ⟨j, hj, hat⟩,
      restrictIdeal_coordIdeal_of_le inf_le_left c₀ (T.boundary.get j) {t}
        (ha3 (j : ℕ) j.isLt t hat)⟩
  have key2 : ∀ t ∈ S, ∃ j ∈ J,
      (c₀.restrict (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t}
        = restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁) := by
    intro t ht
    obtain ⟨j, hj, hat⟩ := (hS t).mp ht
    exact ⟨j, hj, (restrictIdeal_coordIdeal_of_le inf_le_left c₀ (T.boundary.get j) {t}
      (ha3 (j : ℕ) j.isLt t hat)).symm⟩
  refine ⟨U₀ ⊓ U₁, hxV, m, c₀.restrict (inf_le_left : U₀ ⊓ U₁ ≤ U₀), a, S, ha1, ?_, ?_, ?_⟩
  · intro i hi hin
    exact restrictIdeal_eq_top_of_le _ inf_le_left (ha2 i hi hin)
  · intro i hi t hit
    exact restrictIdeal_coordIdeal_of_le inf_le_left c₀ _ {t} (ha3 i hi t hit)
  · rw [h4, hbs, MonomialChart.coordIdeal_eq_biSup T.structMap (U₀ ⊓ U₁) m
      (c₀.restrict (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) S]
    refine le_antisymm (iSup₂_le ?_) (iSup₂_le ?_)
    · intro j hj
      obtain ⟨t, htS, heq⟩ := key j hj
      rw [heq]
      exact le_iSup₂ (f := fun (t : Fin m) (_ : t ∈ S) =>
        (c₀.restrict (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).coordIdeal {t}) t htS
    · intro t ht
      obtain ⟨j, hj, heq⟩ := key2 t ht
      rw [heq]
      exact le_iSup₂ (f := fun (j : Fin T.boundary.length) (_ : j ∈ J) =>
        restrictIdeal (T.boundary.get j) (U₀ ⊓ U₁)) j hj

end MonomialCenterGeom

end Hironaka

end
