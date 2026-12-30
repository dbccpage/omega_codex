import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FixedVectorProjections
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def BoundedConductor₂ : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  (∃ g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S, AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) = 1 ∧ X.ρ g ≠ 1) →
  ∃ J : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ), IsOpen (J : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) ∧
    ∀ T ∈ LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j, ∀ k ∈ J, ∀ u, (LC ∅ hD').ρ (BoundedConductorFiniteness.jS f k) (T u) = T u
namespace BoundedConductorFiniteness
theorem finb_of_boundedConductor (hs : DivisionIdeleGroupProperties) (hc : BoundedConductor₂) : FiniteMultiplicityAwayFromS := by
  intro n E _ _ _ B _ _ _ A S h1 hce hr hd hsp _ _ μ' _ D' hD' f X hX
  obtain ⟨J, hJ, hT⟩ := hc n E B A S h1 hce hr hd hsp μ' D' hD' f X hX
  obtain ⟨-, -, -, -, -, -, -, -, hΓ, -, ⟨D0, -, ⟨Q, hQ, hDQ⟩, hfd⟩, -⟩ := hs n E B A S h1 hce hr hd hsp
  have hD0 := hfd μ'
  have hf : μ' D' < ⊤ := by
    rw [hD'.measure_eq hD0]; exact (measure_mono hDQ).trans_lt hQ.measure_lt_top
  have hsm0 : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D0 := UnitaryTraceComparison.Spec.smoother hD0 ⟨Q, hQ, hDQ⟩
  have hsm : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D' := fun U hU => by
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := hsm0 U hU
    exact ⟨α, a1, a2, a3, a4, a5, fun φ hφ => a6 φ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.c2_tr hD0 hD' hφ)⟩
  have hcai := LocalHarmonicAnalysis.compactApproximateIdentity_of_smoother (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') hD' hΓ hf hsm
  have he : ∀ x : DivisionAlgebraAdelicUnits A, x = f.j (f.e x).1 * jS f (f.e x).2 := fun x => by
    simp only [Fr.j, jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change x = f.e.symm _ * f.e.symm _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]
  have hcomm : ∀ a b, f.j a * jS f b = jS f b * f.j a := fun a b => by
    simp only [Fr.j, jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change f.e.symm _ * f.e.symm _ = f.e.symm _ * f.e.symm _
    rw [← map_mul, ← map_mul]
    exact congrArg f.e.symm (Prod.ext (by simp) (by simp))
  have hj : Continuous f.j := f.e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have fd := finiteDimensional_intertwinersFixedBySubgroup sep (LC ∅ hD') μ' hcai f.j (jS f) hj (fun x => (f.e x).1) (fun x => (f.e x).2)
    (continuous_fst.comp f.e.continuous) (continuous_snd.comp f.e.continuous) (by simp) (by simp) he hcomm X J hJ
  have := fd
  exact Submodule.finiteDimensional_of_le (fun T hT' =>
    show T ∈ IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (jS f) J from ⟨hT', fun k hk u => hT T hT' k hk u⟩)
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open scoped NumberField TensorProduct Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open AutomorphyLiftingStatement (Ad)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
def SmoothingStatement : Prop := Cmp fun n E _ _ B _ _ _ A S _ _ μ' _ D' hD' f => ∀ X : SymplecticTransfer.URep (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S),
  ∀ J : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ), J.Normal → IsOpen (J : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) →
    (∀ J' : Subgroup (∀ w : S, (LocalAlgebraAt B w.1)ˣ), J'.Normal → IsOpen (J' : Set (∀ w : S, (LocalAlgebraAt B w.1)ˣ)) → J' ≤ J →
      BoundedConductorFiniteness.IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (BoundedConductorFiniteness.jS f) J' ≤ BoundedConductorFiniteness.IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (BoundedConductorFiniteness.jS f) J) →
    LocalHarmonicAnalysis.BoundedIntertwiners X (LC ∅ hD') f.j ≤ BoundedConductorFiniteness.IntertwinersFixedBySubgroup X (LC ∅ hD') f.j (BoundedConductorFiniteness.jS f) J
end SimpleTraceFormula
end
end
