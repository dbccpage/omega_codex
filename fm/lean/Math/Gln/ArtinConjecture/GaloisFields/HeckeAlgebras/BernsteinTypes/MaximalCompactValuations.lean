import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.UnramifiedStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.SphericalLocalVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.SphericalIffUnramified

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem mem_maximalCompact_iff_valuation_le_one₂ (v : RamanujanSelberg.Pl K) (k : GL (Fin n) (v.adicCompletion K)) :
    k ∈ RamanujanSelberg.KO v n ↔ (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ ∀ i j, Valued.v (k⁻¹.val i j) ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i j => (g.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (g⁻¹.val i j).2
  · rintro ⟨h1, h2⟩
    let f := (v.adicCompletionIntegers K).subtype
    let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨k.val i j, h1 i j⟩
    let M' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨k⁻¹.val i j, h2 i j⟩
    have hM : M.map f = k.val := by ext i j; rfl
    have hM' : M'.map f = k⁻¹.val := by ext i j; rfl
    have inj : Function.Injective (fun A : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) => A.map f) :=
      Matrix.map_injective Subtype.val_injective
    refine ⟨⟨M, M', inj ?_, inj ?_⟩, Units.ext ?_⟩
    · show (M * M').map f = (1 : Matrix (Fin n) (Fin n) _).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero f) (map_one f)]
      exact k.mul_inv
    · show (M' * M).map f = (1 : Matrix (Fin n) (Fin n) _).map f
      rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero f) (map_one f)]
      exact k.inv_mul
    · exact hM

end ArtinGaloisProofs.SphericalIffUnramified
