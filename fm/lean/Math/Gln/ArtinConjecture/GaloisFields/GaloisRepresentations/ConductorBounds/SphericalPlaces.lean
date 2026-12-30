import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.SummandsUpperBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.DualConductor
set_option autoImplicit false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.condWF
open LocalCorrespondence (WD lf)
open ArtinGalois.Par

theorem spherical_of_weakBaseChange {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (SK : RamanujanSelberg.RealIsobaricSum K) (h : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK) :
    ∀ i, ArtinGalois.Aut.Sph (SK.f i).φ := by
  letI := ArtinGalois.alg hkK
  have hS : ∀ᶠ v : RamanujanSelberg.Pl k in Filter.cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hu := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) hS
  intro i
  unfold ArtinGalois.EntirenessBoundedConductor.IsBC at h
  filter_upwards [h, hu] with w hw hwS
  obtain ⟨b, hb, -⟩ := hw ⟨w.under (𝓞 k), hwS⟩ rfl
  exact ⟨b i, hb i⟩

theorem isobaricData_eq_powerSum_of_satake {F : Type} [Field F] [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (h : S.HasIsobaricSatakeParameters v a) (m : ℕ) : ArtinGalois.Pair.isobaricSumDatum S v m = ArtinGalois.Pair.ps a m := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [ArtinGaloisProofs.WeakTransferDataEquality.ps_sum]
  unfold ArtinGalois.Pair.isobaricSumDatum ArtinGalois.Pair.cuspFormDatum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (S.f i) (hb i)]
  have hq : (0 : ℝ) ≤ RamanujanSelberg.q v := by unfold RamanujanSelberg.q; positivity
  have e : ((RamanujanSelberg.q v ^ (-S.x i) : ℝ) : ℂ) ^ m = ((RamanujanSelberg.q v ^ (-(S.x i * m)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq, neg_mul]
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right, e]
  ring

theorem data_ae_eq_of_weakBaseChange {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) {S : Finset (RamanujanSelberg.Pl k)}
    (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) (SK SK' : RamanujanSelberg.RealIsobaricSum K) (h : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK)
    (h' : ArtinGalois.EntirenessBoundedConductor.IsBC hkK t SK') : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum SK) (ArtinGalois.Pair.isobaricSumDatum SK') := by
  letI := ArtinGalois.alg hkK
  have hS : ∀ᶠ v : RamanujanSelberg.Pl k in Filter.cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
  have hu := ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) hS
  unfold ArtinGalois.EntirenessBoundedConductor.IsBC at h h'
  show ∀ᶠ w in Filter.cofinite, _
  filter_upwards [h, h', hu] with w hw hw' hwS
  intro m _
  rw [isobaricData_eq_powerSum_of_satake (hw ⟨_, hwS⟩ rfl) m, isobaricData_eq_powerSum_of_satake (hw' ⟨_, hwS⟩ rfl) m]

theorem aW_fin_eq_zero_of_spherical {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree)
    (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (hSMO : ArtinGalois.AutomorphicAnalyticInputs.StrongMultiplicityOne₆) {F : Type} [Field F] [NumberField F] (SK SK' : RamanujanSelberg.RealIsobaricSum F)
    (hs : ∀ i, ArtinGalois.Aut.Sph (SK.f i).φ) (hs' : ∀ i, ArtinGalois.Aut.Sph (SK'.f i).φ)
    (hAE : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.isobaricSumDatum SK) (ArtinGalois.Pair.isobaricSumDatum SK')) (u : RamanujanSelberg.Pl F) (b : Multiset ℂ) (hsat : SK'.HasIsobaricSatakeParameters u b)
    (j : Fin SK.r) (φ : Fam F) (hφ : OfForm r (SK.f j) φ) : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (φ.fin u) = 0 := by
  obtain ⟨e, he⟩ := hSMO F SK SK' hs hs' hAE
  have hg : OfForm r (SK'.f (e j)) φ := (hNP a ε r hL F (SK.f j) φ hφ).1 _ (hs' _) (he j).2
  obtain ⟨bb, hbb, -⟩ := hsat
  have hU : (φ.fin u).Unr := ((hNP a ε r hL F _ φ hg).2.1 u (bb (e j)) (hbb (e j))).1
  have hU2 : ArtinGalois.Aut.Unr u (SK'.f (e j)).φ := ((hNP a ε r hL F _ φ hg).2.2.1 u).1 hU
  have h0 : ArtinGalois.AutomorphicAnalyticInputs.aExp (SK'.f (e j)) u = 0 := ((hT.conductorInfCharCompat₂ F _ (hs' _)).1 u).2 hU2
  have := aW_fin_le_aExp_of_ofForm hL hT hg u
  omega

end ArtinGaloisProofs.condWF
