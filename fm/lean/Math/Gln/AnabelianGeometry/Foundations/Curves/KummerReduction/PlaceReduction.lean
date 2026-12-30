import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.KummerGalois
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaussRing
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem kummer_reduction_restricts_of_place_reduction (hRP : Api_RedPlace5G.{0}) : KummerReductionRestricts := by
  classical
  intro E _ O F _ _ Fb _ _ F' _ _ _ _ l Fb' _ _ _ _ hS hl hlk G hND f y hfA hfv hy hadj hdeg
    G' hND' hyA hadjb hdegb hcomap hred Vp Vq W W' hVq hRW hRW'
  have hN : 0 < l := hl.pos
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, map_zero] at hfv
    exact zero_ne_one hfv
  have hCl : ClosedRk1G E O := isClosedEquicharValuedField_iff_closedRankOne.1 hS
  have : IsAlgClosed E := hS.1
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hS.2.2.1
  have hlE : (l : E) ≠ 0 := natCast_ne_zero_of_ringChar_eq hS.2.2.2.2 l hlk
  obtain ⟨hFD, hGal⟩ := isGalois_of_kummer_generator hS.1 l hlE hN y f hf0 hy hadj hdeg
  have hA'A : ∀ a : F, algebraMap F F' a ∈ G'.A ↔ a ∈ G.A := by
    intro a
    rw [← hcomap]
    rfl
  have hpow : G'.red (y ^ l) = G'.red y ^ l := by
    rw [Defs_red_mem G' (pow_mem hyA l), Defs_red_mem G' hyA, ← map_pow]
    rfl
  have hyb : G'.red y ^ l = algebraMap Fb Fb' (G.res ⟨f, hfA⟩) := by
    rw [← hpow, hy, hred f hfA, Defs_red_mem G hfA]
  have hIrr : Irreducible (X ^ l - C (G.res ⟨f, hfA⟩)) :=
    irreducible_X_pow_sub_C_of_finrank_eq l hN _ (G'.red y) hyb hadjb hdegb
  have hgen : Algebra.adjoin F {y} = ⊤ := algebra_adjoin_eq_top_of_finrank_eq l hN y hadj hdeg
  obtain ⟨B0, -, huniq, -⟩ := PadicSections.Z.kummer_gauss_ring_exists.{0} F G.A Fb G.res G.res_surj G.res_eq_zero
    F' l y f hN hy hgen hdeg hfA hfv hIrr
  have hAB : G'.A = B0 := huniq G'.A hA'A
  have hσA : ∀ σ : F' ≃ₐ[F] F', ∀ z ∈ G'.A, σ z ∈ G'.A := by
    intro σ z hz
    have hc : G'.A.comap (σ : F' →+* F') = B0 := by
      refine huniq _ fun a => ?_
      rw [ValuationSubring.mem_comap]
      change σ (algebraMap F F' a) ∈ G'.A ↔ a ∈ G.A
      rw [σ.commutes]
      exact hA'A a
    have : z ∈ G'.A.comap (σ : F' →+* F') := hc ▸ hAB ▸ hz
    exact this
  obtain ⟨g', hg'A, hg'reg, hg'W⟩ := hRW'
  obtain ⟨cb, hcb⟩ := PadicSections.Z.exists_const_one_le_valuation_add W'.1 W'.2.1 (fun σ : F' ≃ₐ[F] F' => G'.red (σ g'))
  obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective cb
  set cE : F' := algebraMap E F' (c0 : E) with hcE
  have hcEA : cE ∈ G'.A := (G'.int_iff _).2 c0.2
  have hcEr : G'.red cE = algebraMap (IsLocalRing.ResidueField O) Fb'
      (IsLocalRing.residue O c0) := by
    rw [Defs_red_mem G' hcEA]
    exact G'.res_const _ c0.2
  have hσc : ∀ σ : F' ≃ₐ[F] F', σ cE = cE := by
    intro σ
    rw [hcE, IsScalarTower.algebraMap_apply E F F']
    exact σ.commutes _
  set z : F' := g' + cE with hz
  have hzA : z ∈ G'.A := add_mem hg'A hcEA
  have hσz : ∀ σ : F' ≃ₐ[F] F', σ z ∈ G'.A := fun σ => hσA σ z hzA
  have hσzr : ∀ σ : F' ≃ₐ[F] F', G'.red (σ z) =
      G'.red (σ g') + algebraMap (IsLocalRing.ResidueField O) Fb' (IsLocalRing.residue O c0) := by
    intro σ
    rw [hz, map_add, hσc, PadicSections.Z.goodReduction_red_add₂ G' (hσA σ g' hg'A) hcEA, hcEr]
  set g : F := Algebra.norm F z with hg
  have hgp : algebraMap F F' g = ∏ σ : F' ≃ₐ[F] F', σ z := Algebra.norm_eq_prod_automorphisms F z
  have hgA' : algebraMap F F' g ∈ G'.A := by
    rw [hgp]
    exact prod_mem fun σ _ => hσz σ
  have hgA : g ∈ G.A := (hA'A g).1 hgA'
  have hgreg : ∀ V1 : HPlace E F, V1 ≠ Vp → g ∈ V1.1 := by
    intro V1 hV1
    obtain ⟨U, hU⟩ := PadicSections.H.YFixQuotA.exists_above (K := E) (FY := F') (F' := F) V1
    have hmem : ∀ σ : F' ≃ₐ[F] F', σ z ∈ U.1 := by
      intro σ
      let U2 : HPlace E F' := ⟨U.1.comap (σ : F' →+* F'), fun a => by
          rw [ValuationSubring.mem_comap]
          change σ (algebraMap E F' a) ∈ U.1
          rw [IsScalarTower.algebraMap_apply E F F', σ.commutes,
            ← IsScalarTower.algebraMap_apply E F F']
          exact U.2.1 a, fun htop => by
          apply U.2.2
          rw [eq_top_iff]
          intro x _
          have hx : σ.symm x ∈ U.1.comap (σ : F' →+* F') := by
            rw [htop]; exact ValuationSubring.mem_top _
          rw [ValuationSubring.mem_comap] at hx
          change σ (σ.symm x) ∈ U.1 at hx
          rwa [σ.apply_symm_apply] at hx⟩
      have hU2 : U2 ≠ Vq := by
        intro h
        apply hV1
        apply Subtype.ext
        rw [← hU, ← hVq, ← h]
        ext a
        simp only [ValuationSubring.mem_comap]
        change algebraMap F F' a ∈ U.1 ↔ σ (algebraMap F F' a) ∈ U.1
        rw [σ.commutes]
      have h1 : z ∈ U2.1 := add_mem (hg'reg U2 hU2) (U2.2.1 _)
      exact h1
    have : algebraMap F F' g ∈ U.1 := by
      rw [hgp]
      exact prod_mem fun σ _ => hmem σ
    rw [← hU]
    exact this
  have hgW : algebraMap Fb Fb' (G.red g) ∉ W'.1 := by
    rw [← hred g hgA, hgp, PadicSections.Z.goodReduction_red_prod G' _ _ hσz]
    refine PadicSections.Z.prod_not_mem_of_one_le_valuation W'.1 _ (fun σ => ?_) 1 ?_
    · rw [hσzr]; exact hcb σ
    · rw [hσzr]
      intro hin
      apply hg'W
      have h2 := sub_mem hin (W'.2.1 (IsLocalRing.residue O c0))
      rwa [add_sub_cancel_right] at h2
  let W0 : HPlace (IsLocalRing.ResidueField O) Fb := ⟨W'.1.comap (algebraMap Fb Fb'), fun a => by
      rw [ValuationSubring.mem_comap]
      change algebraMap Fb Fb' (algebraMap (IsLocalRing.ResidueField O) Fb a) ∈ W'.1
      rw [← IsScalarTower.algebraMap_apply]
      exact W'.2.1 a, fun htop => by
      apply hgW
      have : G.red g ∈ W'.1.comap (algebraMap Fb Fb') := htop ▸ ValuationSubring.mem_top _
      exact this⟩
  have hR0 : G.RedAt Vp W0 := ⟨g, hgA, hgreg, hgW⟩
  have hV : Vp.deg = 1 := PadicSections.V.CPDeg1_all E F G.fun_F Vp
  have hWW : W = W0 := ((hRP E O F Fb hCl inferInstance G hND) Vp hV).2 W W0 hRW hR0
  rw [hWW]

end G
end PadicSections
