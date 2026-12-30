import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.CompletionExtension
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section Qp
variable {F : Type} [Field F] [NumberField F] (p : ℕ) [hp : Fact p.Prime]
  (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal)

def uQ : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have : ((p : 𝓞 ℚ)) ∈ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) := by
      rw [Ideal.mem_comap, map_natCast]; exact hv
    rw [h, Ideal.mem_bot] at this
    exact hp.out.ne_zero (by exact_mod_cast this)

include hv in
theorem natGenerator_place_below_eq : Rat.HeightOneSpectrum.natGenerator (uQ p v hv) = p := by
  have h1 : Rat.HeightOneSpectrum.natGenerator (uQ p v hv) ∣ p := by
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff]
    have hm : ((p : 𝓞 ℚ)) ∈ (uQ p v hv).asIdeal := by
      change ((p : 𝓞 ℚ)) ∈ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 F))
      rw [Ideal.mem_comap, map_natCast]; exact hv
    have := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hm
    simpa using this
  exact (Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.prime_natGenerator _) hp.out).1 h1

def pP : Nat.Primes := ⟨p, hp.out⟩

theorem uQ_eq_primesEquiv_symm : uQ p v hv = Rat.HeightOneSpectrum.primesEquiv.symm (pP p) :=
  (Equiv.eq_symm_apply _).2 (Subtype.ext (natGenerator_place_below_eq p v hv))

instance liesOver_rationalPlace : v.asIdeal.LiesOver (uQ p v hv).asIdeal := ⟨rfl⟩

abbrev u0 : HeightOneSpectrum (𝓞 ℚ) := Rat.HeightOneSpectrum.primesEquiv.symm (pP p)

include hv in
theorem liesOver_u0 : v.asIdeal.LiesOver (u0 p).asIdeal := by
  show v.asIdeal.LiesOver (Rat.HeightOneSpectrum.primesEquiv.symm (pP p)).asIdeal
  rw [← uQ_eq_primesEquiv_symm p v hv]; exact ⟨rfl⟩

def eQ : ℚ_[p] →+* (u0 p).adicCompletion ℚ :=
  (Padic.adicCompletionEquiv (𝓞 ℚ) (pP p)).toAlgEquiv.toRingEquiv.toRingHom

theorem continuous_eQ : Continuous (eQ p) := (Padic.adicCompletionEquiv (𝓞 ℚ) (pP p)).continuous

theorem surj_eQ : Function.Surjective (eQ p) := (Padic.adicCompletionEquiv (𝓞 ℚ) (pP p)).surjective

include hv in
theorem exists_emb : ∃ τ : v.adicCompletion F →+* PadicAlgCl p, Continuous τ := by
  haveI := liesOver_u0 p v hv
  letI iK : Algebra ((u0 p).adicCompletion ℚ) (v.adicCompletion F) :=
    (ext (k := ℚ) (L := F) (u0 p) v).toAlgebra
  haveI : ContinuousSMul ((u0 p).adicCompletion ℚ) (v.adicCompletion F) :=
    continuousSMul_of_algebraMap _ _ (continuous_ext (k := ℚ) (L := F) (u0 p) v)
  haveI : IsScalarTower ℚ ((u0 p).adicCompletion ℚ) (v.adicCompletion F) :=
    IsScalarTower.of_algebraMap_eq (fun x => (ext_coe (k := ℚ) (L := F) (u0 p) v x).symm)
  haveI hfin1 : Module.Finite ((u0 p).adicCompletion ℚ) (v.adicCompletion F) := inferInstance
  letI iQ : Algebra ℚ_[p] ((u0 p).adicCompletion ℚ) := (eQ p).toAlgebra
  letI iQF : Algebra ℚ_[p] (v.adicCompletion F) :=
    ((ext (k := ℚ) (L := F) (u0 p) v).comp (eQ p)).toAlgebra
  haveI : IsScalarTower ℚ_[p] ((u0 p).adicCompletion ℚ) (v.adicCompletion F) :=
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : Module.Finite ℚ_[p] ((u0 p).adicCompletion ℚ) :=
    Module.Finite.of_surjective (Algebra.linearMap ℚ_[p] _) (surj_eQ p)
  haveI : Module.Finite ℚ_[p] (v.adicCompletion F) :=
    Module.Finite.trans ((u0 p).adicCompletion ℚ) _
  haveI : Algebra.IsAlgebraic ℚ_[p] (v.adicCompletion F) := inferInstance
  haveI : ContinuousSMul ℚ_[p] (v.adicCompletion F) := continuousSMul_of_algebraMap _ _
    ((continuous_ext (k := ℚ) (L := F) (u0 p) v).comp (continuous_eQ p))
  let f := IsAlgClosed.lift (R := ℚ_[p]) (S := v.adicCompletion F) (M := PadicAlgCl p)
  refine ⟨f.toRingHom, ?_⟩
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℚ_[p]) f.toLinearMap
end Qp
end ArtinGaloisProofs.LocalNormPrimesOver
