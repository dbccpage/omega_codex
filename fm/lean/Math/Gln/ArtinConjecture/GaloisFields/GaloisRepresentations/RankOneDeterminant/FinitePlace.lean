import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.AdeleInclusionFinite
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs

theorem nrm_transfer (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LF}
    (e : Ext x y) (w : x.W) (w' : y.W) (hw : (a y w' : y.K) = e.f (a x w)) (s : ℂ) :
    LocalCorrespondence.LF.nrm s w' = LocalCorrespondence.LF.nrm ((e.deg : ℂ) * s) w := by
  obtain ⟨w'', hw'', -⟩ := hLLC.2.1.2.1 x y e w'
  rw [← ArtinGaloisProofs.InducedConductorBound.nrm_im e hw'' s]
  have hN := ((hLLC.2.2.2.2.2.2 a ε r hL).2 x y e).1 w' w'' hw''
  have hN2 : (a x w'' : x.K) = (a x w : x.K) ^ e.deg := by
    rw [hN, hw]
    let _ := e.f.toAlgebra
    show Algebra.norm x.K (algebraMap x.K y.K (a x w : x.K)) = (a x w : x.K) ^ Module.finrank x.K y.K
    exact Algebra.norm_algebraMap _
  have hq : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.DegreeOneTowerBaseChange.q_gt x
  have h2 : (x.q : ℝ) ^ (LocalCorrespondence.LF.deg w'') = (x.q : ℝ) ^ (LocalCorrespondence.LF.deg w * (e.deg : ℤ)) := by
    rw [← (hL.1 x).2.1 w'', hN2, norm_pow, (hL.1 x).2.1 w, zpow_mul, zpow_natCast]
  have hdeg : LocalCorrespondence.LF.deg w'' = LocalCorrespondence.LF.deg w * (e.deg : ℤ) := (zpow_right_strictMono₀ hq).injective h2
  simp only [LocalCorrespondence.LF.nrm, hdeg]
  push_cast
  ring_nf

theorem nrm_prod {x : LF} {k : ℕ} (c : Fin k → ℂ) (w : x.W) :
    ∏ i, LocalCorrespondence.LF.nrm (c i) w = LocalCorrespondence.LF.nrm (∑ i, c i) w := by
  induction k with
  | zero => simp [LocalCorrespondence.LF.nrm]
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i => c i.succ), congrFun (ArtinGaloisProofs.ConductorExponentInduction.nrm_add _ _) w]
    rfl

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fin_place (hLLC : LocalCorrespondence.LLC) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono) (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor)
    (ω' φ1' : Fam K) (θ φ1 φ2 : Fam F) (hθ : Ind ω' θ) (h1 : Ind φ1' φ1) (hn' : ω'.n = 1) (hn1 : φ1'.n = 1)
    (hT : ∀ u g, (φ1'.fin u).ρ g = 1) (x : ℝ) (χ' : (RamanujanSelberg.Ad K)ˣ →* Circle) {ι : RamanujanSelberg.Ad F →+* RamanujanSelberg.Ad K} (hι : AdeleInclusionCompatible ι)
    (hω : ∀ u g, ((ω'.fin u).ρ g).det = LocalCorrespondence.LF.nrm (x : ℂ) g * (χ' (finitePlaceIdele₂ u (a _ g)) : ℂ))
    (hφ2 : ∀ v g, ((φ2.fin v).ρ g).det =
      LocalCorrespondence.LF.nrm (((θ.n : ℝ) * x : ℝ) : ℂ) g * (χ' (Units.map ι.toMonoidHom (finitePlaceIdele₂ v (a _ g))) : ℂ))
    (v : RamanujanSelberg.Pl F) (g : (lf v).W) : ((θ.fin v).ρ g).det = ((φ1.fin v).ρ g).det * ((φ2.fin v).ρ g).det := by
  have hS := hLLC.2.1
  obtain ⟨k, u, e, w', he, hw', hdet⟩ := det_fin hL hS hPsi hMono hSum ω' φ1' θ φ1 hθ h1 (hn'.trans hn1.symm) hT v g
  have hθn : θ.n = ∑ i, (e i).deg := by rw [(hθ.1 v _ u e he).1, hn']; simp
  rw [hdet, hφ2, map_finiteIdele_eq_prod hS hι v u e he, map_prod]
  congr 1
  simp only [hω]
  have ha : ∀ i, a _ (w' i) = Units.map (e i).f.toMonoidHom (a _ g) := fun i => Units.ext (hw' i)
  simp only [ha, fun i => nrm_transfer hLLC hL (e i) g (w' i) (hw' i), Finset.prod_mul_distrib, nrm_prod]
  congr 1
  · congr 1
    rw [hθn]; push_cast; rw [Finset.sum_mul]
  · exact (map_prod Circle.coeHom _ _).symm

end ArtinGaloisProofs.DeterminantRankOneFamily
