import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.FromRiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DivisibilityByConstants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.CoefficientReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.ValueAsSum
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.PointWithValue
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Constants
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.TaylorExpansion
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.DifferenceQuotient
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.UniformizerZero
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Additivity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.FromMinimalDivisor
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.ReduceRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorExists
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.DimensionUpperBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.PoleBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.Main
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaloisExtension
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Unconditional

noncomputable section

namespace PadicSections
namespace G
namespace Z

open PadicSections.Z

open PadicSections.B PadicSections.V Polynomial

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem goodRed_red_add₂ (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [Defs_red_mem G (add_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_add]
  rfl

theorem red_mulG (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G (mul_mem ha hb), Defs_red_mem G ha, Defs_red_mem G hb, ← map_mul]
  rfl

theorem red_prodG (G : GoodRed E O F Fb) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (x : ι → F) (hx : ∀ i, x i ∈ G.A) :
    G.red (∏ i ∈ s, x i) = ∏ i ∈ s, G.red (x i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Defs_red_mem G (one_mem _), ← map_one G.res]
    rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      red_mulG G (hx j) (prod_mem fun i _ => hx i), ih]

end

theorem kummerCoverPlaceReduction_of_unique_reduction (hRP : Api_RedPlace5G.{0}) (hGa : KummerGaussRing.{0}) (hIr : KummerReductionIrreducible.{0}) :
    KummerCoverPlaceReduction.{0} := by
  classical
  intro E _ O F _ _ Fb _ _ F' _ _ _ _ N Fb' _ _ hCl hPk hPE hNk G hND c hcA hcv G' ι hND' hι
    hyA hadj hfin hA'A hred Vp Vq W W' hV hVq hRW hRW'
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => hNk (by rw [h]; exact Nat.cast_zero)
  have hf0 : c.f ≠ 0 := by
    intro h
    rw [h, map_zero] at hcv
    exact zero_ne_one hcv
  obtain ⟨hFD, hGal⟩ := F0Help_gal (E := E) hCl.1 N (F0Help_natCast hCl N hNk) hN c.y c.f hf0 c.pow c.gen c.deg
  have hIrr := (hIr E O F Fb F' N hCl hPk hPE hNk G hND c hcA hcv G'.fun_F).1
  rw [Defs_red_mem G hcA] at hIrr
  obtain ⟨B0, -, huniq, -⟩ :=
    hGa F G.A Fb G.res G.res_surj G.res_eq_zero F' N c.y c.f hN c.pow c.gen c.deg hcA hcv hIrr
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
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hCl.2.2.2.1
  have hinf : Infinite (IsLocalRing.ResidueField O) := inferInstance
  obtain ⟨cb, hcb⟩ := exists_const_one_le_valuation_add W'.1 W'.2.1 (fun σ : F' ≃ₐ[F] F' => G'.red (σ g'))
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
    rw [hz, map_add, hσc, goodRed_red_add₂ G' (hσA σ g' hg'A) hcEA, hcEr]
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
  have hgW : ι (G.red g) ∉ W'.1 := by
    rw [← hred g hgA, hgp, red_prodG G' _ _ hσz]
    refine prod_not_mem_of_one_le_valuation W'.1 _ (fun σ => ?_) 1 ?_
    · rw [hσzr]; exact hcb σ
    · rw [hσzr]
      intro hin
      apply hg'W
      have h2 := sub_mem hin (W'.2.1 (IsLocalRing.residue O c0))
      rwa [add_sub_cancel_right] at h2
  let W0 : HPlace (IsLocalRing.ResidueField O) Fb := ⟨W'.1.comap ι, fun a => by
      rw [ValuationSubring.mem_comap, hι]; exact W'.2.1 a, fun htop => by
      apply hgW
      have : G.red g ∈ W'.1.comap ι := htop ▸ ValuationSubring.mem_top _
      exact this⟩
  have hR0 : G.RedAt Vp W0 := ⟨g, hgA, hgreg, hgW⟩
  have hWW : W = W0 := ((hRP E O F Fb hCl hPk G hND) Vp hV).2 W W0 hRW hR0
  rw [hWW]

theorem kummerCoverPlaceReduction_of_gaussRing_of_irreducible (hGa : KummerGaussRing.{0}) (hIr : KummerReductionIrreducible.{0}) : KummerCoverPlaceReduction.{0} :=
  kummerCoverPlaceReduction_of_unique_reduction PadicSections.G.K.reductionOfPlaces_holds hGa hIr

end Z
end G
end PadicSections
