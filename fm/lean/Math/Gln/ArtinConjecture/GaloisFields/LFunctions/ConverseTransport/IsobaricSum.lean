import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseTransport.SatakeMultiset
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
set_option maxHeartbeats 800000
namespace ArtinGaloisProofs.ConverseIsobaricTransport

theorem place_transport_cancel {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)
    (pl : RamanujanSelberg.Pl k ≃ RamanujanSelberg.Pl F)
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ.symm : F →+* k) x ∈ v.asIdeal)
    (w : RamanujanSelberg.Pl F) : pl (AutomorphicRepresentationsGL.plE σ w) = w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [hpl, AutomorphicRepresentationsGL.over_placeTransport σ w]
  have e : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (σ.symm : F →+* k) y) = y := by
    apply RingOfIntegers.ext
    exact σ.apply_symm_apply _
  rw [e]

theorem exists_isobaric_sum_satake_eq_below {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) (A : AutomorphicTensorProduct.Isob k) :
    ∃ T : RamanujanSelberg.RealIsobaricSum F, ∀ w : RamanujanSelberg.Pl F, SphI A (AutomorphicRepresentationsGL.plE σ w) → T.HasIsobaricSatakeParameters w (satI A (AutomorphicRepresentationsGL.plE σ w)) := by
  have hx : ∀ π : AutomorphicTensorProduct.CF k, ∃ x : ℝ, (π.f.twAbs x).Unitary := fun π => by
    have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
    exact AutomorphicRepresentationsGL.Cusp.exists_unitary π.f
  choose x hx using hx
  obtain ⟨pl, hpl, H⟩ := RamanujanSelberg.tr F k σ.symm
  choose tr htr using H
  let u : AutomorphicTensorProduct.CF k → AutomorphicRepresentationsGL.UC k := fun π => ⟨⟨π.rk, π.f.twAbs (x π)⟩, π.2, hx π⟩
  let R : RamanujanSelberg.IsobaricMultiset F := A.map fun π => (tr (u π), -x π)
  obtain ⟨T, -, -, hT, -⟩ := RamanujanSelberg.upS' RamanujanSelberg.up F R
  have main : ∀ v : RamanujanSelberg.Pl k, SphI A v → RamanujanSelberg.HasIsobaricSatake R (pl v) (satI A v) := by
    intro v hv
    have hq : RamanujanSelberg.q (pl v) = RamanujanSelberg.q v := (AutomorphicRepresentationsGL.Over.residue_card_eq_of_over (σ := σ.symm) (hpl v)).symm
    have hs : ∀ π ∈ A, RamanujanSelberg.sph (tr (u π)) (pl v) := fun π hπ =>
      ((htr (u π)).2.2 v).1.2 (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ))
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
      exact hs π hπ
    · rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
      refine Multiset.bind_congr fun π hπ => ?_
      show AutomorphicTensorProduct.sat (π.f.loc v) = (RamanujanSelberg.sat (tr (u π)) (pl v)).map fun z : ℂ => z * (RamanujanSelberg.q (pl v) ^ (-(-x π)) : ℝ)
      rw [((htr (u π)).2.2 v).2.1 (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ)), hq]
      have e := BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π.f π.2 (x π : ℂ) (hv π hπ) (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ))
      show AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat ((π.f.twAbs (x π)).loc v)).map _
      rw [e, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (AutomorphicTensorProduct.sat (π.f.loc v))]
      refine Multiset.map_congr rfl fun z _ => ?_
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
      show z = z * (SymplecticTransfer.qv v : ℂ) ^ (-(x π : ℂ)) * (((SymplecticTransfer.qv v : ℝ) ^ (- -x π) : ℝ) : ℂ)
      rw [neg_neg, Complex.ofReal_cpow q0.le, mul_assoc,
        ← Complex.cpow_add _ _ (by exact_mod_cast q0.ne'), neg_add_cancel, Complex.cpow_zero, mul_one]
  refine ⟨T, fun w hv => hT w _ ?_⟩
  have := main (AutomorphicRepresentationsGL.plE σ w) hv
  rwa [place_transport_cancel σ pl hpl w] at this

end ArtinGaloisProofs.ConverseIsobaricTransport
