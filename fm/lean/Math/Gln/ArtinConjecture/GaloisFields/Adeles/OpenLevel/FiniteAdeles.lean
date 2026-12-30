import Gln.ArtinConjecture.GaloisFields.Adeles.OpenLevel.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupOpen₂

theorem val_nat_ne (k : Type) [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k)) (L : ℕ) (hL : 0 < L) :
    Valued.v ((L : ℕ) : v.adicCompletion k) ≠ 0 := by
  rw [ne_eq, map_eq_zero]
  exact_mod_cast hL.ne'

theorem isOpen_fin (k : Type) [Field k] [NumberField k] (L : ℕ) (hL : 0 < L) :
    IsOpen {a : FiniteAdeleRing (𝓞 k) k | ∀ v, Valued.v (a v) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)} := by
  have hA : ∀ v : HeightOneSpectrum (𝓞 k), IsOpen (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun v => Valued.isOpen_valuationSubring _
  have h1 := RestrictedProduct.isOpen_forall_mem hA
  let c : FiniteAdeleRing (𝓞 k) k := algebraMap k _ ((L : k)⁻¹)
  have hc : Continuous (fun a : FiniteAdeleRing (𝓞 k) k => c * a) := continuous_const.mul continuous_id
  have h2 := h1.preimage hc
  convert h2 using 1
  ext a
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun v => ?_
  have e : (c * a).1 v = algebraMap k (v.adicCompletion k) ((L : k)⁻¹) * a v := rfl
  rw [e, map_inv₀ (algebraMap k _), map_natCast (algebraMap k _), SetLike.mem_coe,
    HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, map_inv₀]
  have hne := val_nat_ne k v L hL
  rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hne), mul_one]

end ArtinGaloisProofs.LevelSubgroupOpen₂
