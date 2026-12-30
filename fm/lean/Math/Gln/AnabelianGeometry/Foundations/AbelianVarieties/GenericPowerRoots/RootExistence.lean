import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ConjugateGenericPoints

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem baseConstantField_isClosed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  have h := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.isAlgebraic hU.2.1.isAlgClosed
  refine ⟨h.1, ?_⟩
  show Algebra.trdeg K (IsScalarTower.toAlgHom K k Ω).fieldRange < Cardinal.aleph0
  rw [h.2]
  exact Cardinal.aleph0_pos

theorem genericPointHasGenericPowerRoot_of_multiplication (hPp : MultiplicationByIntegerProperty) : GenericPowerRootModuloLattice := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT c a ha
  have hCl := baseConstantField_isClosed hU
  obtain ⟨X, hX⟩ := hT.o6c _ hCl
  have hXc : ∀ n : ℕ, T.Gen h (k0 K k Ω) (p ^ n • X) := by
    intro n
    induction n with
    | zero => simpa using hX
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hU h T hT _ ih
  obtain ⟨s, -, -, h3⟩ := (hT.o6d _ hCl _ (hXc c)).2 a
  obtain ⟨σ, hσ, hσa⟩ := h3 ha
  refine ⟨σ • X, ?_, ?_⟩
  · exact (PadicSections.G.ThetaVarieties.ThetaProductGaloisAction.gen_smul T h (k0 K k Ω) hCl.2 σ hσ X ((hT.o4 σ).2.1 X)).2 hX
  · rw [← galois_smul_nsmul_comm]; exact hσa

end PadicSections.G.Mv
