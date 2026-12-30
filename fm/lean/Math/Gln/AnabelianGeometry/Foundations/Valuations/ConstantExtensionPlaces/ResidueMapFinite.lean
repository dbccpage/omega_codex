import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FiniteImageCyclic
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.DominatingValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.EvaluationKernel

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem finite_range_place_residueHom {ka K Om : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field Om]
    [Algebra ka Om] (hK : IsFunField ka K) (V : HPlace ka K) (ψ : V.1 →+* Om)
    (h0 : ∀ a : V.1, V.1.valuation (a : K) < 1 → ψ a = 0)
    (hc : ∀ c : ka, ψ ⟨algebraMap ka K c, V.2.1 c⟩ = algebraMap ka Om c) :
    (Set.range ψ).Finite := by
  classical
  have hfd := placeResidueFieldFinite_holds ka K hK V
  let l : V.ring →ₗ[ka] Om :=
    { toFun := fun a => ψ ⟨a.1, a.2⟩
      map_add' := fun a b => by
        rw [← map_add]; rfl
      map_smul' := fun c a => by
        have e : (⟨(c • a : V.ring).1, (c • a).2⟩ : V.1) = ⟨algebraMap ka K c, V.2.1 c⟩ * ⟨a.1, a.2⟩ := by
          apply Subtype.ext
          show c • a.1 = algebraMap ka K c * a.1
          exact Algebra.smul_def c a.1
        rw [e, map_mul, hc, RingHom.id_apply, Algebra.smul_def] }
  have hl : (V.max).comap V.ring.subtype ≤ LinearMap.ker l := by
    intro a ha
    rw [LinearMap.mem_ker]
    exact h0 ⟨a.1, a.2⟩ ha
  let l' := ((V.max).comap V.ring.subtype).liftQ l hl
  have hr : LinearMap.range l' = LinearMap.range l := Submodule.range_liftQ _ _ _
  have hfin : Finite (LinearMap.range l') := Module.finite_of_finite ka
  refine Set.Finite.subset (s := (LinearMap.range l : Set Om)) ?_ ?_
  · rw [← hr]; exact Set.toFinite _
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a.1, a.2⟩, rfl⟩

end G
end PadicSections

end
