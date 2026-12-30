import Gln.ArtinConjecture.GaloisFields.LFunctions.ConductorTower.NormProductBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalEigenvalueBound.SphericalSums
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

def βf {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] (hkK : k ≤ K) (Sd : Finset (RamanujanSelberg.Pl k)) (N e : ℕ)
    (v : RamanujanSelberg.Pl K) : ℕ :=
  letI := ArtinGalois.alg hkK
  if HeightOneSpectrum.under (𝓞 k) v ∈ Sd then v.asIdeal.ramificationIdx (𝓞 k) * N * e else 0

section ident
theorem under_of_map {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']
    (w : RamanujanSelberg.Pl F') (v : RamanujanSelberg.Pl F) (h : ∀ x : 𝓞 F, x ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 F') x ∈ w.asIdeal) :
    HeightOneSpectrum.under (𝓞 F) w = v := by
  apply HeightOneSpectrum.ext
  ext x
  exact (h x).symm

variable {K : DworkFamily.St.Fld} [NumberField K]

theorem res_refl (h : K ≤ K) (a : Dat K) (u : RamanujanSelberg.Pl K) (m : ℕ) : @res K K _ _ _ _ (ArtinGalois.alg h) a u m = a u m := by
  have hu := @under_of_map K K _ _ _ _ (ArtinGalois.alg h) u u (fun _ => Iff.rfl)
  haveI hst : @IsScalarTower ℚ K K _ (ArtinGalois.alg h).toSMul _ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht := @inert_tower ℚ K K _ _ _ _ _ _ _ (ArtinGalois.alg h) _ hst u
  have hp := inert_pos (F := ℚ) u
  rw [hu] at ht
  have hf := Nat.eq_of_mul_eq_mul_left hp (ht.symm.trans (mul_one _).symm)
  unfold res
  rw [hu, hf, one_mul]
end ident
end ArtinGaloisProofs.condJ
