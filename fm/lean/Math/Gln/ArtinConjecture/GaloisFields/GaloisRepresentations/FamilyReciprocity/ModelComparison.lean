import Gln.ArtinConjecture.GaloisFields.Assembly.Reciprocity.Models
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
import Gln.ArtinConjecture.GaloisFields.NumberFields.FieldChains.ModelHypotheses
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityModelComparison
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies Off WeightGroup Dg)
open ArtinGalois.ReciprocityTheoremAssembly ArtinSoluble.Main

theorem isCont_equiv {T A B : Type} [TopologicalSpace T] [CommRing A] [CommRing B] (σ : A ≃+* B) {h : T → A}
    (hc : IsCont A h) : IsCont B fun t => σ (h t) := by
  obtain ⟨N, hN, hm, hcont⟩ := hc
  refine ⟨(Ideal.map σ.toRingHom N : Ideal B), Ideal.FG.map hN σ.toRingHom,
    fun t => Ideal.mem_map_of_mem σ.toRingHom (hm t), fun n t => ?_⟩
  filter_upwards [hcont n t] with t' ht
  rw [← map_sub]
  have hj : (Ring.jacobson A : Ideal A).map σ.toRingHom ≤ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot, ← Ideal.jacobson_bot, Ideal.map_jacobson_of_bijective (f := σ.toRingHom) σ.bijective]
    simp
  have h1 := Ideal.mem_map_of_mem σ.toRingHom ht
  rw [smul_eq_mul, Ideal.map_mul, Ideal.map_pow] at h1
  exact Ideal.mul_mono (Ideal.pow_right_mono hj n) le_rfl h1

variable {B : Base} {Δ : Data B} {Bz : Z.Base B.p} {c : Coef B} {G : Ground Δ c} (M : G.Model Bz)

theorem badPlaces_condition_holds : G.D.S0p := G.seed.2.1

theorem H_eq (hS : SIn) (hgr : BelongsToGroundField (toReciprocityData Δ) G.A) (hfit : ArtinGalois.ReciprocityTheoremAssembly.Fits (toReciprocityData Δ) G.A M.S) (u : ∀ w : RamanujanSelberg.Pl G.D.K,
    (B.p : NumberField.RingOfIntegers G.D.K) ∈ w.asIdeal → ¬ G.D.LiesAbovePlaceSet₂ G.D.P w → ArtinGalois.Fam.UnrAt w G.φ0)
    {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c} (X : ArtinGalois.ReciprocityTheoremAssembly.Fam M.S k m) (l : IsFam G.fam e X)
    (w : Place B.p) (hw : w ∉ M.S.pR) :
    (X.H w) = (M.Y.H w).map (M.e.trans l.eT.symm).toRingHom := by
  let Λ : LevelFamily G.D c := ⟨G.D.S0, subset_rfl, G.D.qS, G.D.nn, G.D.hnn, G.φ0, G.𝔊, G.fam, u⟩
  obtain ⟨g, hg, v, w', rfl, hl, hoff⟩ := ArtinGalois.ReciprocityTheoremAssembly.placeConjugateToSequenceLimit_holds hS B (toReciprocityData Δ) G.D G.A M.S c Λ hgr hfit w
  have hpR : M.S.pR = FamilyThroughAnchor.SR G.D := ArtinGaloisProofs.ModelStandingSituation.setting_primeSet_eq badPlaces_condition_holds M.fits
  have hnS : ¬ g • Place.ofSeq B.p v ∈ FamilyThroughAnchor.SR G.D := hpR ▸ hw
  have ho : Off G.D w' := hoff.2 ⟨hw, fun h => hnS h.2⟩
  have hv : Place.ofSeq B.p v ∉ M.S.pR := by
    rintro (h | h)
    · exact hw (.inl ((ArtinGaloisProofs.ModelStandingSituation.smul_pPlaces g _).2 h))
    · exact hw (.inr (M.S.R_primeSet.stable g (M.S.K_le_F hg) _ h))
  have hv' : Place.ofSeq B.p v ∉ M.S.pR ∪ X.lev := by
    rintro (h | h)
    · exact hv h
    · exact hv (hpR ▸ ((l.lev _).1 h).2)
  rw [X.H_smul _ hv' g hg, M.H_smul _ g hg]
  apply Polynomial.map_injective l.eT.toRingHom l.eT.injective
  rw [l.H v w' hl ho, Polynomial.map_map]
  refine (M.H v w' hv hl).symm.trans ?_
  congr 1
  ext t
  simp

end ArtinGaloisProofs.ReciprocityModelComparison
