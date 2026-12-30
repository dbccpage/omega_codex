import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.StabilizerDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.CuspAssembly

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspStabilizer_iff_of_forward_of_backward (hF : CuspStabilizerReductionForward) (hB : CuspStabilizerReductionBackward) :
    CuspStabilizerMapsOntoResidue := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN φ hφ i
  obtain ⟨-, -, Wp, hWp, hkeep⟩ := hy i
  obtain ⟨V, hV, hVeq⟩ := hWp
  rw [Set.mem_singleton_iff] at hV
  subst hV
  have hcomap : (Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S)))).comap (algebraMap L N) = (S i).1 := by
    rw [← hVeq]
    ext x
    exact Iff.rfl
  refine ⟨Wp.1.comap (algebraMap N (twT k₁ L A l (Set.range S))), ?_, ?_, hcomap, ?_⟩
  · intro h
    apply (S i).2.2
    rw [← hcomap, h]
    ext x
    simp
  · intro c
    exact Wp.2.2 c
  · intro σ
    exact ⟨hF hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN φ hφ i Wp ⟨S i, rfl, hVeq⟩ hkeep σ,
      hB hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN φ hφ i Wp ⟨S i, rfl, hVeq⟩ hkeep σ⟩

theorem reductionFixedPlacesCountEqAtCusp_of_forward_backward (hF : CuspStabilizerReductionForward) (hB : CuspStabilizerReductionBackward) :
    ReductionFixedPlacesCountEqAtCusp :=
  reductionFixedPlacesCountEqAtCusp_of_stabilizer (cuspStabilizer_iff_of_forward_of_backward hF hB)

end G
end PadicSections
