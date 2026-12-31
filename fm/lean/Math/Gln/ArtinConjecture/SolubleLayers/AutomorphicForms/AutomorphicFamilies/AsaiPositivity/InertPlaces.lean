import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.PlacesOfCMField
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
namespace ArtinSoluble.X.Fr.Pos
open NumberField Filter

theorem inert (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] : ∃ᶠ w : RamanujanSelberg.Pl k in cofinite, ArtinGalois.PW.conjOf w = w := by
  refine (Z.PadicHeckeCharacter.tendsto_place_cofinite₃ (K := k)).frequently (frequently_comap.2 (frequently_atTop.2 fun n => ?_))
  obtain ⟨v, lt, -, h⟩ : ∃ v : QPlace, n < v.char ∧ (∀ w : QPlace, w.char = v.char → w.I ≤ k.fixingSubgroup) ∧
      ∀ φ, v.IsFrob φ → φ⁻¹ * Qb.conj ∈ k.fixingSubgroup := by first | exact GQ.chebotarev k.fixingSubgroup_isOpen Qb.conj n | exact QPlace.chebotarev k.fixingSubgroup_isOpen Qb.conj n
  obtain ⟨φ, f⟩ := v.exists_isFrob
  refine ⟨_, lt.le, v, rfl, ?_⟩
  ext x
  rw [ArtinGaloisProofs.g1true.conjOf_eq, ArtinGaloisProofs.a12_as.mem_conj_place_iff₂]
  have e : algebraMap (𝓞 k) (𝓞 Qb) (ArtinGaloisProofs.a12_as.cc k x) = φ • algebraMap (𝓞 k) (𝓞 Qb) x := RingOfIntegers.ext <|
    (Qb.toC.injective ((IsCMField.complexEmbedding_complexConj k (Qb.toC.comp (algebraMap k Qb)) x).trans (Qb.toComplex_conj _).symm)).trans
      (φ.symm_apply_eq.1 (h φ f x.1))
  show algebraMap (𝓞 k) (𝓞 Qb) (ArtinGaloisProofs.a12_as.cc k x) ∈ v.ideal ↔ algebraMap (𝓞 k) (𝓞 Qb) x ∈ v.ideal
  rw [e]
  nth_rw 1 [← show φ • v = v from f.mem_D]
  exact Ideal.smul_mem_pointwise_smul_iff

end ArtinSoluble.X.Fr.Pos
