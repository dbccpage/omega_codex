import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RankOneDeterminant.EpsilonRatio
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.FinitePlaces
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.DeterminantRankOneFamily
open LocalCorrespondence (WD LF Ext Ms lf)
open ArtinGalois.Par

theorem det_sum (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) {x : LF} {n k : ℕ} {d : Fin k → ℕ} (V : WD x n) (W : ∀ i, WD x (d i))
    (h : V.tr = ∑ i, (W i).tr) (w : x.W) : (V.ρ w).det = ∏ i, ((W i).ρ w).det := by
  obtain ⟨U, hU, hUtr⟩ := ArtinGaloisProofs.ConductorExponentInduction.sum_ex W
  rw [ArtinGaloisProofs.MonomialFamilySmallness.det_of_tr V U (h.trans hUtr.symm) w]
  exact (hSum x k _ d W U hU).1 w

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem det_fin {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hS : LocalCorrespondence.LocalDataNonempty)
    (hPsi : ArtinGalois.DeligneLocalConstants.EpsPsi) (hMono : ArtinGalois.DeligneLocalConstants.EpsMono) (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor)
    (ω' φ1' : Fam K) (θ φ1 : Fam F) (hθ : Ind ω' θ) (h1 : Ind φ1' φ1) (hn : ω'.n = φ1'.n)
    (hT : ∀ u g, (φ1'.fin u).ρ g = 1) (v : RamanujanSelberg.Pl F) (w : (lf v).W) :
    ∃ (k : ℕ) (u : Fin k ≃ {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}) (e : ∀ i, Ext (lf v) (lf (u i).1))
      (w' : ∀ i, (lf (u i).1).W), (∀ i, (e i).Over) ∧ (∀ i, (a _ (w' i) : (lf (u i).1).K) = (e i).f (a _ w)) ∧
      ((θ.fin v).ρ w).det = ((φ1.fin v).ρ w).det * ∏ i, ((ω'.fin (u i).1).ρ (w' i)).det := by
  let _ : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite v).fintype
  let u := (Fintype.equivFin {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}).symm
  choose e he using fun i => ArtinGaloisProofs.WeilDeligneProjectionFormula.ext_at hS (u i).1 v (u i).2
  have hne : ∀ i, (e i).f (a _ w) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (e i).f.injective).2 (Units.ne_zero _)
  choose w' hw' using fun i => (hL.1 (lf (u i).1)).1 (Units.mk0 _ (hne i))
  have hw'' : ∀ i, (a _ (w' i) : (lf (u i).1).K) = (e i).f (a _ w) := fun i => by rw [hw' i]; rfl
  refine ⟨_, u, e, w', he, hw'', ?_⟩
  obtain ⟨d, W, hW, htr⟩ := ArtinGaloisProofs.ConductorExponentInduction.ind_split (hθ.1 v _ u e he)
  obtain ⟨d1, W1, hW1, htr1⟩ := ArtinGaloisProofs.ConductorExponentInduction.ind_split (h1.1 v _ u e he)
  rw [det_sum hSum _ W htr w, det_sum hSum _ W1 htr1 w, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => det_ind_core hL hS hPsi hMono (e i) hn _ _ (W i) (W1 i) (hT _)
    (hW i) (hW1 i) w (w' i) (hw'' i)

end ArtinGaloisProofs.DeterminantRankOneFamily
