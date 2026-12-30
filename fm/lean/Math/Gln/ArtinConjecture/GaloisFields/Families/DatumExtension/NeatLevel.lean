import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.TorsionFreeLevel
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ExtendedLevelNeat
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb)

theorem ex_lies' {K : Fld} [NumberField K] (w : RamanujanSelberg.Pl K) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal := by
  have := w.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) Zb)]; exact bot_le)
  exact ⟨P, hP, e⟩

theorem ov_und_place {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (w : RamanujanSelberg.Pl K') : PlaceLiesAbove w (AutomorphicTensorProduct.und h w) := by
  obtain ⟨P, hP⟩ := ex_lies' w
  exact ⟨P, hP.1, hP.2, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2⟩

theorem eq_under_of_liesOver {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') {w : RamanujanSelberg.Pl K'} {v : RamanujanSelberg.Pl K}
    (hv : PlaceLiesAbove w v) : v = AutomorphicTensorProduct.und h w := by
  obtain ⟨P, -, h1, h2⟩ := hv
  exact HeightOneSpectrum.ext (h2.symm.trans (AutomorphicTensorProduct.under_eq_placeUnder_of_under h1))

theorem natCast_mem_asIdeal_iff_of_liesOver₂ {A C : Fld} {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl A} (h : PlaceLiesAbove w v) (p : ℕ) :
    (p : 𝓞 C) ∈ w.asIdeal ↔ (p : 𝓞 A) ∈ v.asIdeal := by
  obtain ⟨P, -, hw, hv⟩ := h
  rw [← hw, ← hv]
  simp only [Ideal.under, Ideal.mem_comap, map_natCast]

theorem exists_intermediate_place_liesOver {K K' F F' : Fld} [NumberField K] [NumberField K'] [NumberField F] [NumberField F']
    (hFK : F ≤ K) (hF'K' : F' ≤ K') (hK : K ≤ K') {w' : RamanujanSelberg.Pl K'} {v : RamanujanSelberg.Pl F} (hv : PlaceLiesAbove (AutomorphicTensorProduct.und hK w') v) :
    ∃ v' : RamanujanSelberg.Pl F', PlaceLiesAbove w' v' ∧ PlaceLiesAbove v' v := by
  obtain ⟨P, hP⟩ := ex_lies' w'
  have hPK : P.under (𝓞 K) = (AutomorphicTensorProduct.und hK w').asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2
  obtain ⟨Q, -, hQ1, hQ2⟩ := hv
  have e1 : P.under (𝓞 F) = (AutomorphicTensorProduct.und hFK (AutomorphicTensorProduct.und hK w')).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hPK
  have e2 : Q.under (𝓞 F) = (AutomorphicTensorProduct.und hFK (AutomorphicTensorProduct.und hK w')).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hQ1
  refine ⟨AutomorphicTensorProduct.und hF'K' w', ⟨P, hP.1, hP.2, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2⟩, ⟨P, hP.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2, ?_⟩⟩
  rw [e1, ← e2, hQ2]

theorem exists_zeta (p : ℕ) [hp : Fact p.Prime] : ∃ z : Qb, IsPrimitiveRoot z p := by
  have : NeZero (p : Qb) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Qb)
    (by rw [Polynomial.degree_cyclotomic]; simp [hp.out.ne_zero])
  exact ⟨x, Polynomial.isRoot_cyclotomic_iff.1 hx⟩

end ArtinGaloisProofs.ExtendedLevelNeat

namespace ArtinGaloisProofs.rks_one
open ArtinGalois.Fam ArtinGaloisProofs.ExtendedLevelNeat
open DworkFamily.St (Qb)

theorem levelUp_holds : ArtinGaloisProofs.rks_one.LevelUp := by
  unfold ArtinGaloisProofs.rks_one.LevelUp
  intro B D D' _ hK hcyc hnn hS0 hS0' hP' hNS hyp226
  obtain ⟨hF, hnn'⟩ := hnn
  refine ⟨fun v' hv' => ?_, ?_⟩
  · have hle : D.nn ≤ (AutomorphicTensorProduct.und hF v').asIdeal := by
      intro y hy
      have h1 : RingOfIntegers.mapRingHom (IntermediateField.inclusion hF).toRingHom y ∈ v'.asIdeal :=
        hv' (hnn' ▸ Ideal.mem_map_of_mem _ hy)
      exact (AutomorphicTensorProduct.mem_below (AutomorphicRepresentationsGL.incl hF) v' y).2 h1
    obtain ⟨hvS, hvP⟩ := hNS _ hle
    have hov := ov_und_place hF v'
    refine ⟨(hS0' v').2 ((natCast_mem_asIdeal_iff_of_liesOver₂ hov B.p).2 ((hS0 _).1 hvS)), fun hv'P => ?_⟩
    obtain ⟨u, hu, hou⟩ := (hP' v').1 hv'P
    exact hvP (eq_under_of_liesOver hF hou ▸ hu)
  · obtain ⟨w, ⟨v, hvSP, hwv⟩, hw⟩ := hyp226
    have : Fact B.p.Prime := B.fp
    obtain ⟨z, hz⟩ := exists_zeta B.p
    have hzK : z ∈ D.K := hcyc (IntermediateField.subset_adjoin ℚ _ (show z ^ B.p = 1 from hz.pow_eq_one))
    have hζ : IsPrimitiveRoot (⟨z, hzK⟩ : D.K) B.p :=
      IsPrimitiveRoot.of_map_of_injective (f := algebraMap D.K Qb) hz (algebraMap D.K Qb).injective
    have hs := nn_small D w hw hζ
    obtain ⟨w', hw'⟩ := AutomorphicTensorProduct.exists_placeUnder_eq hK w
    obtain ⟨v', hw'v', hv'v⟩ := exists_intermediate_place_liesOver D.hFK D'.hFK hK (w' := w') (by rw [hw']; exact hwv)
    have hpv' : (B.p : 𝓞 D'.F) ∈ v'.asIdeal := (natCast_mem_asIdeal_iff_of_liesOver₂ hv'v B.p).2 ((hS0 v).1 (Finset.mem_coe.1 hvSP.1))
    have hv'P : v' ∉ D'.P := fun h => by
      obtain ⟨u, hu, hou⟩ := (hP' v').1 h
      exact hvSP.2 ((eq_under_of_liesOver hF hv'v).trans (eq_under_of_liesOver hF hou).symm ▸ hu)
    have hζ' : IsPrimitiveRoot (AutomorphicRepresentationsGL.incl hK ⟨z, hzK⟩) B.p := hζ.map_of_injective (AutomorphicRepresentationsGL.incl hK).injective
    have hpw' : (B.p : 𝓞 D'.K) ∈ w'.asIdeal := (natCast_mem_asIdeal_iff_of_liesOver₂ hw'v' B.p).2 hpv'
    have hs' := nn_up D D' hF hK hnn' w' (c := (⟨z, hzK⟩ : D.K) - 1) (by rw [hw']; exact hs)
    rw [map_sub, map_one] at hs'
    exact ⟨w', ⟨v', ⟨Finset.mem_coe.2 ((hS0' v').2 hpv'), hv'P⟩, hw'v'⟩, tors_free D' w' hζ' hpw' hs'⟩

end ArtinGaloisProofs.rks_one
