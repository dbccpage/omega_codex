import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.BoundedConductor
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.IsotypicTrace
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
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
theorem smo_of_divisionIdeleGroupProperties_of_div (hs : DivisionIdeleGroupProperties) (hdv : DivisionAlgebraUnitsProperties) : SmoothingStatement := by
  intro n E _ _ _ B _ _ _ A S h1 hce hr hd hsp _ _ μ' _ D' hD' f X J hn hJo hyp
  obtain ⟨-, -, hlw, hmt, hcf, -, -, -, hΓ, -, ⟨D0, -, ⟨Q, hQ, hDQ⟩, hfd⟩, -⟩ := hs n E B A S h1 hce hr hd hsp
  have hD0 := hfd μ'
  have hf : μ' D' < ⊤ := by
    rw [hD'.measure_eq hD0]; exact (measure_mono hDQ).trans_lt hQ.measure_lt_top
  have hsm0 : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D0 := UnitaryTraceComparison.Spec.smoother hD0 ⟨Q, hQ, hDQ⟩
  have hsm : LocalHarmonicAnalysis.Smoother (RationalUnitsLattice A) ∅ μ' D' := fun U hU => by
    obtain ⟨α, a1, a2, a3, a4, a5, a6⟩ := hsm0 U hU
    exact ⟨α, a1, a2, a3, a4, a5, fun φ hφ => a6 φ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.c2_tr hD0 hD' hφ)⟩
  have he : ∀ x : DivisionAlgebraAdelicUnits A, x = f.j (f.e x).1 * BoundedConductorFiniteness.jS f (f.e x).2 := fun x => by
    simp only [Fr.j, BoundedConductorFiniteness.jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change x = f.e.symm _ * f.e.symm _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, ContinuousMulEquiv.symm_apply_apply]
  have hcomm : ∀ a b, f.j a * BoundedConductorFiniteness.jS f b = BoundedConductorFiniteness.jS f b * f.j a := fun a b => by
    simp only [Fr.j, BoundedConductorFiniteness.jS, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    change f.e.symm _ * f.e.symm _ = f.e.symm _ * f.e.symm _
    rw [← map_mul, ← map_mul]
    exact congrArg f.e.symm (Prod.ext (by simp) (by simp))
  have hjS : Continuous (BoundedConductorFiniteness.jS f) := f.e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hlw' : ∀ w : S, LG (LocalAlgebraAt B w.1)ˣ := fun w => hlw w.1
  have hn0 : 0 < n := by omega
  have fd : ∀ w : S, FiniteDimensional (Fv E w.1) (LocalAlgebraAt B w.1) := fun w =>
    Module.finite_of_finrank_pos (by rw [(hcf w.1).2]; positivity)
  have hmt' : ∀ w : S, IsModuleTopology (Fv E w.1) (LocalAlgebraAt B w.1) := fun w => hmt w.1
  have hbas : IsotypicTrace.HasOpenNormalSubgroupBasis (∀ w : S, (LocalAlgebraAt B w.1)ˣ) := IsotypicTrace.nhdsBasis_pi fun w =>
    IsotypicTrace.nhdsBasis_units w.1 hn0 (hd w.1 w.2) (hcf w.1).1 (hcf w.1).2 (hlw' w).toIsTopologicalGroup
  have hlg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (∀ w : S, (LocalAlgebraAt B w.1)ˣ) := JacquetLanglandsIdentity.lGrp_pi_of_lGrp fun w =>
    (hdv E w.1 n (LocalAlgebraAt B w.1) hn0 (hd w.1 w.2) (hcf w.1).1 (hcf w.1).2).2.2.2.2.1
  refine IsotypicTrace.homG_le_homJ_of_forall_normal_le (LC ∅ hD') hcomm (fun x => ⟨_, _, he x⟩) X J hn (fun Z hZ h0 => ?_) hyp
  obtain ⟨V, le, hV, hc⟩ := LocalHarmonicAnalysis.exists_cusp (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') hD' hΓ hf hsm hZ h0
  obtain ⟨φ, φ0, sm⟩ := LocalHarmonicAnalysis.RestrictedProductFlath.exists_smooth hc.1 hD' hjS hlg hc.2.1
  let ψ : LocalHarmonicAnalysis.C2S (RationalUnitsLattice A) μ' D' ∅ := ⟨φ.1, LocalHarmonicAnalysis.back_le (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') V φ.2⟩
  have hvV : EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') ψ ∈ V := (LocalHarmonicAnalysis.mem_back (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') ψ).1 φ.2
  have hvne : EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') ψ ≠ 0 := fun e => by
    have e' : ψ = 0 := EisensteinContinuation.N.hilbertEmbedding_injective (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') hD' (e.trans (map_zero _).symm)
    have e'' : ψ.1 = 0 := congrArg Subtype.val e'
    exact φ0 (Subtype.ext e'')
  have hsm' := (LocalHarmonicAnalysis.RestrictedProductFlath.mem_smoothVectors_iff_eventually_translate_eq (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := ∅) hD') hD' (j2 := BoundedConductorFiniteness.jS f) ψ).2 sm
  obtain ⟨J1, n1, o1, s1⟩ := hbas _ (inter_mem hsm' (hJo.mem_nhds J.one_mem))
  exact ⟨V, le, hV, J1, n1, o1, fun k hk => (s1 hk).2, _, hvV, hvne, fun k hk => (s1 hk).1⟩
end SimpleTraceFormula
