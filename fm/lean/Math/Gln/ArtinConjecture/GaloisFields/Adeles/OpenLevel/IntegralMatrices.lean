import Gln.ArtinConjecture.GaloisFields.Adeles.OpenLevel.FiniteAdeles
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupOpen₂

theorem mem_integralGL_of_entries_mem₂ (k : Type) [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) (r : ℕ)
    (g : GL (Fin r) (v.adicCompletion k))
    (hg : ∀ i j, (g : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j ∈ v.adicCompletionIntegers k)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j
      ∈ v.adicCompletionIntegers k) : g ∈ RamanujanSelberg.KO v r := by
  let f := (v.adicCompletionIntegers k).subtype
  let A : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k) := Matrix.of fun i j => ⟨_, hg i j⟩
  let B : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k) := Matrix.of fun i j => ⟨_, hg' i j⟩
  have hA : f.mapMatrix A = (g : Matrix (Fin r) (Fin r) (v.adicCompletion k)) := by ext i j; rfl
  have hB : f.mapMatrix B = ((g⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) := by
    ext i j; rfl
  have hinj : Function.Injective (f.mapMatrix : Matrix (Fin r) (Fin r) _ → Matrix (Fin r) (Fin r) _) :=
    fun M N h => Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  have hAB : A * B = 1 := hinj (by rw [map_mul, map_one, hA, hB, Units.mul_inv])
  have hBA : B * A = 1 := hinj (by rw [map_mul, map_one, hA, hB, Units.inv_mul])
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  ext i j
  rfl

end ArtinGaloisProofs.LevelSubgroupOpen₂
