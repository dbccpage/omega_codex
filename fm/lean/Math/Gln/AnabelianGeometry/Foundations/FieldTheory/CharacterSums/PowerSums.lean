import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Vieta
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.MinpolyPartition

noncomputable section

open Polynomial

namespace PadicSections
namespace G

theorem quadraticPrimeSumFormula_holds : QuadraticPrimeSumFormula := by
  intro p hp hp2 F _ _ _ hcard ψ χ hψ hχ t₀ m hm
  obtain ⟨h0, hadd, -, -⟩ := hψ
  obtain ⟨-, c1, cmul, -⟩ := hχ
  unfold EffectiveDivisorNewtonIdentity.powSum TwistedQuadraticSumExtension
  rw [FrobeniusRootPartitionProof.part F (AlgebraicClosure ℚ) (fun x => ψ (PreimageInBaseField (FrobeniusOrbitTrace F m
    (x ^ 2 + algebraMap F _ t₀ * x))) * χ (PreimageInBaseField (FrobeniusOrbitNorm F m x))) m hm]
  refine finsum_mem_congr rfl (fun P hP => ?_)
  rw [Finset.sum_congr rfl (fun x hx => QuadraticCharacterVieta.term h0 hadd c1 cmul t₀ P m hP x hx),
    Finset.sum_const, IrreducibleRootsEsymm.card_roots, nsmul_eq_mul]

end G
end PadicSections
