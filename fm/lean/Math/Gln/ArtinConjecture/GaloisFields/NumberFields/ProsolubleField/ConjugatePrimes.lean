import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem trans_primes {F' : Fld} {Q R : Ideal Zb} (hR : R.IsPrime) (hQ : Q.IsPrime) (h : LieOverSamePlace F' Q R) :
    ∃ a ∈ Gal F', Q = a • R := by
  have : IsGalois F' Qb := IsGalois.tower_top_of_isGalois ℚ F' Qb
  have : SMulCommClass Gal(Qb/F') (𝓞 F') (𝓞 Qb) := ⟨fun g a b => by
    apply RingOfIntegers.ext
    change g ((algebraMap (𝓞 F') (𝓞 Qb) a : Qb) * (b : Qb)) = (algebraMap (𝓞 F') (𝓞 Qb) a : Qb) * g (b : Qb)
    rw [map_mul]
    congr 1
    exact g.commutes (a : F')⟩
  have : Algebra.IsInvariant (𝓞 F') (𝓞 Qb) Gal(Qb/F') := ⟨fun b hb => by
    have hb' : (b : Qb) ∈ (⊥ : IntermediateField F' Qb) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 fun f => congrArg (fun y : 𝓞 Qb => (y : Qb)) (hb f)
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hb'
    have ai : IsIntegral ℤ a := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F' Qb).injective).1 (ha ▸ b.2)
    exact ⟨(⟨a, ai⟩ : integralClosure ℤ F'), RingOfIntegers.ext ha⟩⟩
  let _ : TopologicalSpace (𝓞 Qb) := ⊥
  have : DiscreteTopology (𝓞 Qb) := ⟨rfl⟩
  have : ContinuousSMul Gal(Qb/F') (𝓞 Qb) := by
    refine continuousSMul_iff_stabilizer_isOpen.2 fun x => ?_
    have e : (MulAction.stabilizer Gal(Qb/F') x : Set Gal(Qb/F')) = MulAction.stabilizer Gal(Qb/F') (x : Qb) := by
      ext g
      exact ⟨fun h => congrArg (fun y : 𝓞 Qb => (y : Qb)) h, fun h => RingOfIntegers.ext h⟩
    rw [e]
    exact stabilizer_isOpen_of_isIntegral _
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F') (G := Gal(Qb/F')) R Q h.symm
  refine ⟨σ.restrictScalars ℚ, mem_Gal.mpr fun x hx => σ.commutes ⟨x, hx⟩, ?_⟩
  rw [hσ]
  ext y
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end ArtinGaloisProofs.b1_omega
