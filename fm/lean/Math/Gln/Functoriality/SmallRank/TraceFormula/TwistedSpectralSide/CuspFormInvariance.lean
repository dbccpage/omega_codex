import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBoundHypotheses
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem cusp_inv (h : d.g.H) {v} (hv : v ∈ cuspidalL2Submodule d) : (L2A d).ρ h v ∈ cuspidalL2Submodule d := by
  have hcl : IsClosed (((cuspidalL2Submodule d).comap ((L2A d).ρ h).toLinearEquiv.toLinearMap : Submodule ℂ _) : Set (L2A d).E) :=
    (Submodule.isClosed_topologicalClosure _).preimage ((L2A d).ρ h).continuous
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hcl) hv
  rintro _ ⟨φ, hφ, hc, rfl⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  refine ⟨_, ((EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup d.g.H))) d.g.hD) h ⟨φ, hφ⟩)).2, ?_,
    (EisensteinContinuation.N.π0_j (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup d.g.H))) d.g.hD) d.g.hD h ⟨φ, hφ⟩)⟩
  intro U hU ν F q g
  show ∫ u in F, φ (u.1 * g * h) ∂ν = 0
  simpa only [mul_assoc] using hc U hU ν F q (g * h)
instance cuspL_p : (cuspidalL2Submodule d).HasOrthogonalProjection :=
  haveI : CompleteSpace (cuspidalL2Submodule d) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  inferInstance
def CuspidalProjection : (L2A d).E →L[ℂ] (L2A d).E := (cuspidalL2Submodule d).starProjection
theorem Qc_comm (h v) : CuspidalProjection d ((L2A d).ρ h v) = (L2A d).ρ h (CuspidalProjection d v) :=
  CochainOperators.proj_comm (L2A d) (cuspidalL2Submodule d) (fun g v hv => cusp_inv d g hv) h v
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem mem_orth {x : GlobalCochainSpace d δ} : x ∈ (cuspidalCochains d δ)ᗮ ↔ ∀ p, CuspidalProjection d (x p) = 0 := by
  simp only [CuspidalProjection, Submodule.starProjection_apply_eq_zero_iff]
  constructor
  · intro h p
    refine (Submodule.mem_orthogonal _ _).2 fun v hv => ?_
    have hm : (WithLp.toLp 2 (Pi.single p v) : GlobalCochainSpace d δ) ∈ cuspidalCochains d δ := fun p' => by
      by_cases e : p' = p
      · subst e; simpa using hv
      · simp [e]
    have := (Submodule.mem_orthogonal _ _).1 h _ hm
    rw [PiLp.inner_apply, Finset.sum_eq_single p] at this
    · simpa using this
    · intro b _ hb; simp [hb]
    · simp
  · intro h
    refine (Submodule.mem_orthogonal _ _).2 fun a ha => ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun p _ => (Submodule.mem_orthogonal _ _).1 (h p) _ (ha p)
end S
end TwistedTraceFormula
