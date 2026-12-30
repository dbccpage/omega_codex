import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.LocalStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise Topology
noncomputable section
namespace ArtinGaloisProofs.PowerNeighbourhoods
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld)

theorem pow_nhds {L : Type*} [NontriviallyNormedField L] [CompleteSpace L] (n : ℕ) (hn : (n : L) ≠ 0) :
    Set.range (fun x : L => x ^ n) ∈ 𝓝 (1 : L) := by
  have h := hasStrictDerivAt_pow (𝕜 := L) n 1
  have e := h.map_nhds_eq (by simpa using hn)
  simp only [one_pow] at e
  rw [← e]
  exact Filter.range_mem_map

theorem mem_range {F : Type*} [Field F] {A K : Type*} [Field A] [Field K] [IsAlgClosed A] [Algebra F A] [Algebra F K]
    [Algebra.IsAlgebraic F A] (f g : A →ₐ[F] K) (z : A) : g z ∈ f.toRingHom.range := by
  have hz := (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits ((minpoly F z).map (algebraMap F A)))
    (Polynomial.map_ne_zero (minpoly.ne_zero hz)) ?_
  rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
  have e : f.toRingHom.comp (algebraMap F A) = algebraMap F K := RingHom.ext f.commutes
  rw [e, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

end ArtinGaloisProofs.PowerNeighbourhoods

open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld)

theorem ArtinGalois.Fam.LocalArtinImage.galTrans_holds : ArtinGalois.Fam.LocalArtinImage.GalTrans := by
  intro k _ P P' hP hP' h
  haveI := hP.isPrime
  haveI := hP'.isPrime
  obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes k P P' h
  exact ⟨g, hg, e.symm⟩

theorem ArtinGalois.Fam.LocalArtinImage.embSame_holds : ArtinGalois.Fam.LocalArtinImage.EmbSame := by
  intro F _ v i i' hi hi'
  letI : Algebra F (LocalCorrespondence.lf v).Kb :=
    ((algebraMap (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb).comp (algebraMap F (LocalCorrespondence.lf v).K)).toAlgebra
  let f : Qb →ₐ[F] (LocalCorrespondence.lf v).Kb := { i with commutes' := hi }
  let g : Qb →ₐ[F] (LocalCorrespondence.lf v).Kb := { i' with commutes' := hi' }
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  choose t ht using ArtinGaloisProofs.PowerNeighbourhoods.mem_range f g
  replace ht : ∀ z, f (t z) = g z := ht
  have hf : Function.Injective f := f.toRingHom.injective
  let τ : Qb →ₐ[F] Qb :=
    { toFun := t
      map_one' := hf (by simp [ht])
      map_mul' := fun x y => hf (by simp [ht])
      map_zero' := hf (by simp [ht])
      map_add' := fun x y => hf (by simp [ht])
      commutes' := fun r => hf (by rw [ht, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨(AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ)).restrictScalars ℚ, ?_,
    fun z => (ht z).symm⟩
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => τ.commutes ⟨x, hx⟩

open scoped Valued in
theorem ArtinGalois.Fam.LocalArtinImage.powNbhd_holds : ArtinGalois.Fam.LocalArtinImage.PowNbhd := by
  intro F _ v n hn
  have h0 : (n : v.adicCompletion F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (v.adicCompletion F)), map_ne_zero]
    exact Nat.cast_ne_zero.2 hn.ne'
  have hc : ContinuousAt (fun y : (v.adicCompletionIntegers F)ˣ => ((y : v.adicCompletionIntegers F) :
      v.adicCompletion F)) 1 := (continuous_subtype_val.comp Units.continuous_val).continuousAt
  refine ⟨_, hc.preimage_mem_nhds (by simpa using ArtinGaloisProofs.PowerNeighbourhoods.pow_nhds n h0), fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := hy
  have hz' : z ^ n = ((y : v.adicCompletionIntegers F) : v.adicCompletion F) := hz
  have hle : Valued.v z ≤ 1 := by
    refine (pow_le_one_iff hn.ne').1 ?_
    rw [← map_pow, hz']
    exact (y : v.adicCompletionIntegers F).2
  have he : (⟨z, hle⟩ : v.adicCompletionIntegers F) ^ n = (y : v.adicCompletionIntegers F) := Subtype.ext hz'
  refine ⟨((isUnit_pow_iff hn.ne').1 (he ▸ y.isUnit)).unit, Units.ext ?_⟩
  simpa using he
