import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.FractionFieldFinite

noncomputable section

open Classical Polynomial

namespace PadicSections.G.MonomialIntegralGenerators

open PadicSections.G.GradedPolynomialSubring PadicSections.G.PolynomialSubringIntegrality PadicSections.G.PolynomialSubringFractions PadicSections.G.FractionFieldFiniteDim

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E1 : IntermediateField F Ω)

def ev (t : Ω) : E1[X] →ₐ[F] Ω := (Polynomial.aeval t).restrictScalars F

theorem ev_apply (t : Ω) (Q : E1[X]) : ev E1 t Q = Polynomial.aeval t Q := rfl

theorem ev_inj (t : Ω) (ht : Transcendental E1 t) : Function.Injective (ev E1 t) :=
  transcendental_iff_injective.mp ht

theorem map_PS {r : ℕ} (ye : Fin (r + 1) → E1) (t : Ω) :
    (PS E1 ye).map (ev E1 t) = Algebra.adjoin F (Set.range fun i => (ye i : Ω) * t) := by
  unfold PS
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  have : (⇑(ev E1 t) ∘ fun i => C (ye i) * X) = fun i => (ye i : Ω) * t := by
    funext i
    simp [ev_apply]
  rw [this]

theorem mono_int {r : ℕ} (ye : Fin (r + 1) → E1) (t : Ω) (ht : Transcendental E1 t) (v : E1) (n : ℕ)
    (h : IsIntegral (Algebra.adjoin F (Set.range fun i => (ye i : Ω) * t)) ((v : Ω) * t ^ n)) :
    IsIntegral (PS E1 ye) (C v * X ^ n) := by
  refine int_transport (φ := ev E1 t) (ev_inj E1 t ht) (PS E1 ye) _ ?_
  rw [map_PS]
  have e : ev E1 t (C v * X ^ n) = (v : Ω) * t ^ n := by simp [ev_apply]
  rw [e]
  exact h

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem gens_of (hFN : PadicSections.G.Mv.FiniteTypeDomainPerfectFieldStatement) [PerfectField F] {r : ℕ} (ye : Fin (r + 1) → E1) (hy0 : ye 0 = 1)
    (hE0 : IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)) ≤ E1)
    (hfin : IntermediateField.relfinrank (IntermediateField.adjoin F (Set.range fun i => (ye i : Ω)))
      E1 ≠ 0) (t : Ω) (ht : Transcendental E1 t) (V : ℕ → Submodule F Ω)
    (hint : ∀ n (v : E1), (v : Ω) ∈ V n →
      IsIntegral (Algebra.adjoin F (Set.range fun i => (ye i : Ω) * t)) ((v : Ω) * t ^ n)) :
    ∃ S : Finset E1[X], ∀ n (v : E1), (v : Ω) ∈ V n → ∃ f : E1[X] → E1[X],
      (∀ g, f g ∈ PS E1 ye) ∧ C v * X ^ n = ∑ g ∈ S, f g * g := by
  letI := FractionRing.liftAlgebra (PS E1 ye) (FractionRing E1[X])
  haveI := FractionRing.isScalarTower_liftAlgebra (PS E1 ye) (FractionRing E1[X])
  haveI := fd_frac E1 ye hy0 hE0 hfin
  haveI : Algebra.FiniteType F (PS E1 ye) := by
    unfold PS; exact .adjoin_of_finite (Set.finite_range _)
  have hFi : Module.Finite (PS E1 ye) (integralClosure (PS E1 ye) (FractionRing E1[X])) :=
    hFN F (PS E1 ye) (FractionRing E1[X])
  haveI : IsNoetherianRing (PS E1 ye) := Algebra.FiniteType.isNoetherianRing F _
  let Mon : Set E1[X] := {Q | ∃ (n : ℕ) (v : E1), (v : Ω) ∈ V n ∧ Q = C v * X ^ n}
  let N : Submodule (PS E1 ye) E1[X] := Submodule.span (PS E1 ye) Mon
  let jl : E1[X] →ₗ[PS E1 ye] FractionRing E1[X] :=
    (IsScalarTower.toAlgHom (PS E1 ye) E1[X] (FractionRing E1[X])).toLinearMap
  have hjl : Function.Injective jl := IsFractionRing.injective E1[X] (FractionRing E1[X])
  have hle : N.map jl ≤ Subalgebra.toSubmodule (integralClosure (PS E1 ye) (FractionRing E1[X])) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨n, v, hv, rfl⟩
    exact (mono_int E1 ye t ht v n (hint n v hv)).algebraMap
  have hcl : (Subalgebra.toSubmodule (integralClosure (PS E1 ye) (FractionRing E1[X]))).FG :=
    Module.Finite.iff_fg.mp hFi
  have hNo := isNoetherian_of_fg_of_noetherian _ hcl
  have hmfg : (N.map jl).FG := isNoetherian_submodule.1 hNo _ hle
  obtain ⟨S, hS⟩ := Submodule.fg_of_fg_map_injective jl hjl hmfg
  refine ⟨S, fun n v hv => ?_⟩
  have hm : C v * X ^ n ∈ Submodule.span (PS E1 ye) (S : Set E1[X]) := by
    rw [hS]; exact Submodule.subset_span ⟨n, v, hv, rfl⟩
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hm
  refine ⟨fun g => (f g : E1[X]), fun g => (f g).2, ?_⟩
  rw [← hf]
  rfl

end PadicSections.G.MonomialIntegralGenerators
