import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OverSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelCongruence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.LinearIndependence
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Cm6h
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {S : Sv P r} {S' : Sv P r'} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem const_mem_rationalSeriesSubring₂ {s : ℂ_[l]} (hs : s ∈ k.1) : S.C.c s ∈ RationalSeriesSubring₂ S := by
  intro j n
  rw [S.C.cs]
  split_ifs
  · exact hs
  · exact zero_mem _

theorem source_const_mem_B (s : ℂ_[l]) : S.C.c s ∈ S.C.B := by
  refine (S.C.ft (S.C.c s)).2.1.2 (funext fun p => ?_)
  simp only [po, S.C.cs]; split_ifs with h
  · omega
  · rfl

theorem const_mem_rationalOffDiscSubring {s : ℂ_[l]} (hs : s ∈ k.1) : S.C.c s ∈ RationalOffDiscSubring S := ⟨const_mem_cover_A S.C s, const_mem_rationalSeriesSubring₂ hs⟩
theorem const_mem_rationalOnDiscSubring {s : ℂ_[l]} (hs : s ∈ k.1) : S.C.c s ∈ RationalOnDiscSubring S := ⟨source_const_mem_B s, const_mem_rationalSeriesSubring₂ hs⟩

theorem series_eval_const (s : ℂ_[l]) (j : Fin (r + 1)) (z : ℂ_[l]) : S.C.ev (S.C.c s) j z = s := by
  unfold Lr.ev
  simp only [S.C.cs]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

theorem psi_expansion_generatorCombination (W : DoubleSeries S S') (q : ℕ) (w : PoleGeneratorIndex S'.D q → Ω) :
    W.ψ (X'.ex (GeneratorCombination X' q w)) = SeriesGeneratorCombination X' W q (fun p => S.C.c (b.j (w p))) := by
  unfold GeneratorCombination SeriesGeneratorCombination
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [expansion_smul, map_mul, psi_const₃]
end Cm6h
end PadicSections.G.LocalCurveModels.Q
