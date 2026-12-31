import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeGL2.RemoveSummand
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.BaseChangeRankTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeGaloisConductor

theorem untwist (hM : Main) (hB : Base) (hOps : Ops) (hE23 : WeakInductionBaseChangeTransfer) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {K : Type} [Field K] [NumberField K] (π η τ' : RamanujanSelberg.Form ℚ) (hπ : Sph π.φ)
    (hηs : Sph η.φ) (hη1 : η.n = 1) (hae : EqAtAlmostAllPlaces (cuspFormDatum τ') (cuspFormDatum π * cuspFormDatum η)) (T : RamanujanSelberg.RealIsobaricSum K)
    (hTs : ∀ i, Sph (T.f i).φ) (hTae : EqAtAlmostAllPlaces (res K (cuspFormDatum τ')) (isobaricSumDatum T)) : ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC π S := by
  obtain ⟨g, hgs, hgn, hgae⟩ := (hB.tw ℚ).2.1 η hηs
  have hgn1 : g.n = 1 := hgn.trans hη1
  have hprod : EqAtAlmostAllPlaces (cuspFormDatum η * cuspFormDatum g) 1 := dat_mul_star hM hOps hL η g hηs hη1 hgs hgae
  obtain ⟨ξ, hξ⟩ := hM.norm ℚ K g hgn1 hgs
  have hξbc := hξ.1
  have hξsum : IsSum (single ξ) := (hB.dict ℚ K).2.2.2 g (single ξ) hξbc
  have hξae : EqAtAlmostAllPlaces (isobaricSumDatum (single ξ)) (res K (cuspFormDatum g)) := ((hB.dict ℚ K).2.1 g (single ξ) hgs hξsum).1 hξbc
  rw [datS_single] at hξae
  have hξs : Sph ξ.φ := hξsum.2 (⟨0, Nat.one_pos⟩ : Fin 1)
  have hξn : ξ.n = 1 := by
    have := hξbc.2.2.1
    change (∑ _i : Fin 1, ξ.n) = g.n at this
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at this
    exact this.trans hgn1
  choose gi hgis hgin hgiae using fun i => (hB.tw K).1 (T.f i) ξ (hTs i) hξs hξn
  let S : RamanujanSelberg.RealIsobaricSum K := ⟨T.r, gi, T.x⟩
  have hS1 : EqAtAlmostAllPlaces (isobaricSumDatum S) (isobaricSumDatum T * cuspFormDatum ξ) := by
    filter_upwards [Filter.eventually_all.2 hgiae] with v hv m hm
    simp only [isobaricSumDatum, S, Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv i m hm]; simp only [Pi.mul_apply, mul_assoc]
  have hS2 : EqAtAlmostAllPlaces (isobaricSumDatum T * cuspFormDatum ξ) (res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g)) :=
    ArtinGaloisProofs.BaseChangeGaloisConductor.ae_mul (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_symm hTae) (ae_res hae)) hξae
  have hS3 : res K (cuspFormDatum π * cuspFormDatum η) * res K (cuspFormDatum g) = res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g)) := by
    funext w m; simp only [res, Pi.mul_apply, mul_assoc]
  have hS4 : EqAtAlmostAllPlaces (res K (cuspFormDatum π * (cuspFormDatum η * cuspFormDatum g))) (res K (cuspFormDatum π)) := by
    have := ae_res (K := K) (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_mul (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_refl (cuspFormDatum π)) hprod)
    rwa [mul_one] at this
  have hSae : EqAtAlmostAllPlaces (isobaricSumDatum S) (res K (cuspFormDatum π)) :=
    ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans hS1 (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_trans hS2 (hS3 ▸ hS4))
  have hSu : S.Unitary := (hE23 ℚ K).2 π S hπ hgis (ArtinGaloisProofs.BaseChangeGaloisConductor.ae_symm hSae)
  exact ⟨S, ((hB.dict ℚ K).2.1 π S hπ ⟨hSu, hgis⟩).2 hSae⟩

end ArtinGaloisProofs.BaseChangeRankTwo
