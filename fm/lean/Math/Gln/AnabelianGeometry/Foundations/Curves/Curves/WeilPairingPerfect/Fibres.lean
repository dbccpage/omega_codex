import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PlaceRestriction
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

namespace PadicSections
namespace K

open B V

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerfFib_res (c : ClPerf_Cov k F F' l f) (P' : HPlace k F') (P : HPlace k F)
    (h : ∀ a : F, algebraMap F F' a ∈ P'.1 ↔ a ∈ P.1) : c.res P' = P := by
  apply Subtype.ext
  ext a
  rw [← ClPerfRes_mem c P' a]
  exact h a

theorem ClPerfFib_mem (e : F' ≃ₐ[F] F') (W : HPlace k F') (x : F') :
    x ∈ (HPlace.push (ConstantPreservingAut₄ (k := k) e) W).1 ↔ e.symm x ∈ W.1 := by
  show x ∈ W.1.comap _ ↔ _
  rw [ValuationSubring.mem_comap]
  rfl

theorem ClPerf_fib : KummerCoverFibreIsOrbit := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd P
  obtain ⟨U, hU⟩ := S3SpecCut.pointExtensionExists_holds F F' P.1
  have hmemU : ∀ a : F, algebraMap F F' a ∈ U ↔ a ∈ P.1 := by
    intro a; rw [← hU, ValuationSubring.mem_comap]
  let W : HPlace k F' := ⟨U, fun a => by
      rw [IsScalarTower.algebraMap_apply k F F', hmemU]; exact P.2.1 a,
    fun h => P.2.2 (by
      apply eq_top_iff.2
      intro a _
      rw [← hmemU, h]; exact ValuationSubring.mem_top _)⟩
  have hW : c.res W = P := ClPerfFib_res c W P hmemU
  refine ⟨W, hW, fun P' => ⟨fun hP' => ?_, ?_⟩⟩
  · have htr : ∀ a : F, algebraMap F F' a ∈ W.1 ↔ algebraMap F F' a ∈ P'.1 := by
      intro a
      rw [ClPerfRes_mem c P' a, hP']
      exact hmemU a
    obtain ⟨σ, hσ⟩ := valuationSubringsConjugate_holds₂ F F' c.hgal W.1 P'.1 htr
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext x
    rw [ClPerfFib_mem]
    have := hσ (σ.symm x)
    rwa [AlgEquiv.apply_symm_apply] at this
  · rintro ⟨τ, rfl⟩
    apply ClPerfFib_res
    intro a
    rw [ClPerfFib_mem, AlgEquiv.commutes]
    exact hmemU a

end K
end PadicSections
