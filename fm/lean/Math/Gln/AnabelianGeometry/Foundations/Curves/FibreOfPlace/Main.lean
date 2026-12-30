import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Curves.FibreOfPlace.SumOverEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite

noncomputable section

open Classical

namespace PadicSections.G.LocalCurveModels

open PadicSections.B PadicSections.V

theorem fibreOfPlace_holds : PadicSections.G.LocalCurveModels.H.FibreEqSumConjugates := by
  intro K F L _ _ _ _ _ _ e hF hL
  letI : Algebra F L := e.toRingHom.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq (fun c => (e.commutes c).symm)
  have : FiniteDimensional F L := PadicSections.G.FunctionFieldMapFinite.fin_of hF hL
  let Ω := AlgebraicClosure L
  let A := algebraicClosure F Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : Normal F A := IsAlgClosure.normal F A
  let τ₀ : L →ₐ[F] A := IsAlgClosed.lift
  letI : Algebra L A := τ₀.toRingHom.toAlgebra
  have : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq (fun x => (τ₀.commutes x).symm)
  let N := IntermediateField.normalClosure F L A
  have : FiniteDimensional F N := inferInstance
  have : Normal F N := inferInstance
  letI : Algebra K N := ((algebraMap F N).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower K L N := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply K F L c, ← IsScalarTower.algebraMap_apply F L N]
    rfl)
  obtain ⟨n, r, σ, hN, h1, h2, h3, h4⟩ := PadicSections.G.FibreSumOverEmbeddings.fibre_sum_over_embeddings_tower (K := K) (F := F) (L := L) (N := N) hF
  have he : IsScalarTower.toAlgHom K F L = e := AlgHom.ext fun _ => rfl
  refine ⟨N, inferInstance, inferInstance, n, r, IsScalarTower.toAlgHom K F N, σ, hN, ?_, h2, h3, ?_⟩
  · intro i
    rw [← he]
    exact h1 i
  · intro U V D Q hUV hD hQ
    rw [← he] at hD
    exact h4 U V D Q hUV hD hQ

end PadicSections.G.LocalCurveModels
