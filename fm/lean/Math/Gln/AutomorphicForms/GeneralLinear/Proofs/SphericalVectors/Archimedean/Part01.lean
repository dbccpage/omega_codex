import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.CentralCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSphericalFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

theorem main : AdelicAnalysis.St_cmp → PureTensorWhittakerAtPlace := by
  intro hc k _ _ _ 𝕜 _ ι _ A n c v κ W i hF x g
  have C := hc k n
  set y : G k n := g * (jE (glInfiniteComponent g))⁻¹ * (x * (jE (glInfiniteComponent x))⁻¹) with hy
  have hy1 : glInfiniteComponent y = 1 := by
    rw [hy]; simp only [map_mul, map_inv, (C.jE _).1]; simp
  have hyv : ∀ u, gv u y = gv u g * gv u x := fun u => by
    rw [hy]; simp only [map_mul, map_inv, (C.jE _).2 u]; simp
  refine ⟨κ y * ∏ j ∈ Finset.univ.erase i, W j (gA A j g * gA A j x), fun o => ?_⟩
  have e : g * jA A i o * x = y * jE (glInfiniteComponent g * A.infinitePlaceEmbedding₃ i o * glInfiniteComponent x) := by
    apply C.ext
    · simp only [map_mul, hy1, (C.jE _).1, one_mul]
      show glInfiniteComponent g * glInfiniteComponent (jE (A.infinitePlaceEmbedding₃ i o)) * glInfiniteComponent x = _
      rw [(C.jE _).1]
    · intro u
      simp only [map_mul, hyv, (C.jE _).2 u, mul_one]
      show gv u g * gv u (jE (A.infinitePlaceEmbedding₃ i o)) * gv u x = _
      rw [(C.jE _).2 u, mul_one]
  rw [e, hF.2 y _ hy1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [map_mul, GeneralLinearForms.Proofs₂.UnitarityCentralCharacter.gI_jI_eq_ite, if_true]
  have : ∏ j ∈ Finset.univ.erase i, W j (A.gI j (glInfiniteComponent g) * (if j = i then o else 1) * A.gI j (glInfiniteComponent x))
      = ∏ j ∈ Finset.univ.erase i, W j (gA A j g * gA A j x) :=
    Finset.prod_congr rfl fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj), mul_one]; rfl
  rw [this]
  show κ y * (W i (gA A i g * o * gA A i x) * _) = _
  ring

end GeneralLinearForms.Proofs₂.ArchimedeanSphericalFirstPart
