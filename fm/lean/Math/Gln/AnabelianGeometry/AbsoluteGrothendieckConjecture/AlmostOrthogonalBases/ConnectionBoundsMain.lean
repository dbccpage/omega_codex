import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Projection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

theorem anorm_nonneg {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) {k : ℕ} (v : Fin k → S.Ainf) :
    0 ≤ vectorSpectralNorm S v :=
  Real.iSup_nonneg fun i => AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_nonneg S (v i)

theorem firstCoordinates_le {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) {n R : ℕ} (eqv : Fin n ≃ Fin (R + R))
    (v : Fin n → S.Ainf) : vectorSpectralNorm S (firstCoordinates (S := S) eqv v) ≤ vectorSpectralNorm S v :=
  Real.iSup_le (fun i => le_ciSup (f := fun j => S.snorm (v j)) (Finite.bddAbove_range _)
    (eqv.symm (Fin.castAdd R i))) (anorm_nonneg S v)

theorem sen_projector_bound : senProjectorBound := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y D C C' N eqv hRe XX E mx hLC C0 hC0
  obtain ⟨K, n1, hK⟩ := normLeFirstCoordinates_holds p Cp G S hW L Y D C C' N eqv hRe
  obtain ⟨Cq, n2, hCq⟩ := projectors_uniformly_bounded p Cp G S hW L Y D C C' N eqv hRe XX E mx hLC C0 hC0
  refine ⟨max Cq 0 * max K 0, max n1 n2, ?_⟩
  intro n hn x hx v hv
  have h1 := firstCoordinates_le S eqv (((E x (Y.rho n)).map (Y.jt n)).mulVec v)
  have h2 := hCq n (le_of_max_le_right hn) x hx v hv
  have h3 := hK n (le_of_max_le_left hn) v hv
  have hv0 := anorm_nonneg S v
  have hf0 := anorm_nonneg S (firstCoordinates (S := S) eqv v)
  have h4 : Cq * vectorSpectralNorm S v ≤ max Cq 0 * vectorSpectralNorm S v :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hv0
  have h5 : vectorSpectralNorm S v ≤ max K 0 * vectorSpectralNorm S (firstCoordinates (S := S) eqv v) :=
    h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf0)
  have h6 : max Cq 0 * vectorSpectralNorm S v ≤
      max Cq 0 * (max K 0 * vectorSpectralNorm S (firstCoordinates (S := S) eqv v)) :=
    mul_le_mul_of_nonneg_left h5 (le_max_right _ _)
  calc vectorSpectralNorm S (firstCoordinates eqv (((E x (Y.rho n)).map (Y.jt n)).mulVec v))
      ≤ vectorSpectralNorm S (((E x (Y.rho n)).map (Y.jt n)).mulVec v) := h1
    _ ≤ Cq * vectorSpectralNorm S v := h2
    _ ≤ max Cq 0 * vectorSpectralNorm S v := h4
    _ ≤ max Cq 0 * (max K 0 * vectorSpectralNorm S (firstCoordinates (S := S) eqv v)) := h6
    _ = max Cq 0 * max K 0 * vectorSpectralNorm S (firstCoordinates eqv v) := by ring

end AbsoluteGrothendieck.UniformSenBounds.Core
