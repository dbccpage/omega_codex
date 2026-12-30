import Gln.AutomorphicForms.GeneralLinear.TwistsAndSmoothing.BoxMeans

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuityFromLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.TwistsAndSmoothing

theorem cont_of (k : Type) [Field k] [NumberField k] (n : ℕ) (hc : AdelicGLComponentProperties k n) (φ : G k n → ℂ) (M : (Ad k)ˣ)
    (hl : Lev Set.univ M φ) (hF : ∀ g : G k n, Continuous fun y : GL (Fin n) (EE k) => φ (jE y * g)) :
    Continuous φ := by
  obtain ⟨hgi, hjE, -⟩ := hc.cont
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  set f : G k n → G k n := fun u => g0⁻¹ * (jE (glInfiniteComponent u))⁻¹ * u * g0 with hf
  have fc : Continuous f := by
    have : Continuous fun u : G k n => (jE (glInfiniteComponent u))⁻¹ := (hjE.comp hgi).inv
    exact ((continuous_const.mul this).mul continuous_id).mul continuous_const
  have f1 : f 1 = 1 := by simp [hf]
  have hN : {u | Near Set.univ 1 M (f u)} ∈ 𝓝 (1 : G k n) :=
    fc.continuousAt.preimage_mem_nhds (by rw [f1]; exact hc.opn 1 M one_pos)
  have key : ∀ u, Near Set.univ 1 M (f u) → φ (u * g0) = φ (jE (glInfiniteComponent u) * g0) := by
    intro u hu
    have gf : glInfiniteComponent (f u) = 1 := by simp [hf, (hc.jE _).1]
    have h0 : Near Set.univ 0 M (f u) := ⟨by rw [gf]; simp, hu.2.1, hu.2.2⟩
    rw [← hl (f u) (jE (glInfiniteComponent u) * g0) h0]
    congr 1
    simp only [hf]
    group
  have e1 : (fun u => φ (u * g0)) =ᶠ[𝓝 1] fun u => φ (jE (glInfiniteComponent u) * g0) :=
    Filter.mem_of_superset hN fun u hu => key u hu
  have c1 : ContinuousAt (fun u => φ (u * g0)) 1 :=
    (((hF g0).comp hgi).continuousAt).congr e1.symm
  have t : Tendsto (fun g => g * g0⁻¹) (𝓝 g0) (𝓝 1) := by
    have := (continuous_mul_const g0⁻¹ : Continuous fun g : G k n => g * g0⁻¹).tendsto g0
    simpa using this
  have := c1.tendsto.comp t
  simpa [ContinuousAt, Function.comp_def] using this

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_cont :=
  fun _ _ hc k _ _ n φ M hl hF => cont_of k n (hc k n) φ M hl hF

end GeneralLinearForms.Proofs₂.ContinuityFromLevel
