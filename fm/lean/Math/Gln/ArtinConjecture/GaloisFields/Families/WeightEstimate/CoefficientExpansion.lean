import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.Coefficients
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

theorem mono_fin {k : Fld} [NumberField k] [IsCMField k] (hPl : PlAx) (Y : ℝ) :
    {p : (places k).P | ((ArtinGalois.AW.Places.nm p : ℕ) : ℝ) ≤ Y}.Finite :=
  ((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 (places k) (hPl k)).2.1 Y |>.1

theorem truncatedCoefficient_supp {k : Fld} [NumberField k] [IsCMField k] (hPl : PlAx) (Tw : Tower2 k) (Δ : Dat k) (Y : ℝ) (u : ℂ) :
    (Function.support (truncatedCoefficient Tw Δ Y u)).Finite := by
  refine (mono_fin hPl Y).subset fun p hp => ?_
  by_contra h
  apply hp
  unfold truncatedCoefficient
  rw [if_neg]
  exact fun hh => h hh.2

theorem hp_eq (hPl : PlAx) {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} (hM : MemShape) (hk : BaseField k) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ)
    (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw) (hN : Tw.N = 2 * n + 1) (i : Fam Tw) (τ : Mem Tw i) (Δ : Dat k)
    (Y : ℝ) (u : ℂ) :
    hp Tw.toTower Δ 0 Y τ.1 u =
      ∑ᶠ p, truncatedCoefficient Tw Δ Y u p * (worldOfWeightMass T Tw n gc D).x i p ((worldOfWeightMass T Tw n gc D).ev i τ).2 := by
  unfold hp
  set Sset := {p : ArtinGalois.InducedDatumApproximation.PS Tw.toTower | 0 < p.2 ∧ (0 : ℝ) < RamanujanSelberg.q p.1.1 ^ p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y} with hSset
  have hfinS : Sset.Finite := by
    refine Set.Finite.of_finite_image (f := iota) ?_ ?_
    · refine (mono_fin hPl Y).subset ?_
      rintro _ ⟨q, hq, rfl⟩
      show ((ArtinGalois.AW.Places.nm (B := places k) (iota q) : ℕ) : ℝ) ≤ Y
      rw [nm_of_towerPlace q hq.1]; exact hq.2.2
    · intro q hq q' hq' h; exact iota_inj hq.1 hq'.1 h
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinS]
  rw [finsum_eq_sum_of_support_subset (s := hfinS.toFinset.image iota) _ ?sub]
  · rw [Finset.sum_image (fun q hq q' hq' h => iota_inj (hfinS.mem_toFinset.1 hq).1 (hfinS.mem_toFinset.1 hq').1 h)]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := hfinS.mem_toFinset.1 hq
    have hs := iota_spec q hq'.1
    have hw : wOf (iota q) ∉ Tw.S := hs.1 ▸ q.1.2
    unfold truncatedCoefficient
    rw [if_pos ⟨hw, by rw [nm_of_towerPlace q hq'.1]; exact hq'.2.2⟩]
    unfold ArtinGalois.AW.TowerWithFamilies.x
    have hmu : ArtinGalois.AW.Places.mu (B := (ArtinGalois.PW.base T).toPlaces) (iota q) = ArtinGalois.InducedDatumApproximation.mu q.1.1 q.2 := mu_iota q hq'.1
    rw [ArtinGaloisProofs.g1true.trace_eq_satake_power_sum hM hk T Tw n gc D hN i τ (iota q) hw, hmu, hs.1, hs.2, satAt_val Tw τ.1 q.1]
    rw [show ArtinGalois.AW.Places.deg (B := (ArtinGalois.PW.base T).toPlaces) (iota q) = q.2 from hs.2]
    exact (coef_mul _ _ _ _ _ hq'.1 u).symm
  · intro p hp
    have ha : truncatedCoefficient Tw Δ Y u p ≠ 0 := left_ne_zero_of_mul hp
    unfold truncatedCoefficient at ha
    split_ifs at ha with hc
    · have hdeg : 0 < ArtinGalois.AW.Places.deg p := p.1.2.2.pos
      have e := iota_toPlaceNat (Tw := Tw) p hc.1
      set q : ArtinGalois.InducedDatumApproximation.PS Tw.toTower := ((⟨wOf p, hc.1⟩ : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), ArtinGalois.AW.Places.deg p) with hqdef
      have hnm := nm_of_towerPlace q hdeg
      rw [e] at hnm
      refine Finset.mem_image.2 ⟨q, hfinS.mem_toFinset.2 ⟨hdeg, ?_, ?_⟩, e⟩
      · have : (2 : ℝ) ≤ RamanujanSelberg.q q.1.1 := two_le_residueCard₂ _
        positivity
      · rw [← hnm]; exact hc.2
    · exact absurd rfl ha

end ArtinGaloisProofs.TraceWeightEstimate
