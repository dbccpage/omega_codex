import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.UnitEntry

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCutoffOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def Top {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → G k n) : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n := ∑ i ∈ s, c i • RightTranslationOperator₂ (y i)

theorem Top_app {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → G k n) (φ : AdelicBoundedContinuous k n) (g : G k n) : Top s c y φ g = ∑ i ∈ s, c i * φ (g * y i) := by
  unfold Top
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
    BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul]
  rfl

theorem Top_co (h1 : St_co1) {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → G k n) (c' : k) (φ : AdelicBoundedContinuous k n) (g : G k n) :
    co c' 0 (Top s c y φ) g = ∑ i ∈ s, c i * co c' 0 φ (g * y i) := by
  obtain ⟨L, -, hL⟩ := (h1 k n c').clm 0
  rw [← hL]
  unfold Top
  simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
    BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL, ← (h1 k n c').rt 0 φ (y i) g]
  rfl

theorem comm_on (hc : AdelicGLComponentProperties k n) (v : Pl k) (y z : G k n) (hy : IsTrivialOffPlaces {v} y) (hz : gv v z = 1) : y * z = z * y := by
  apply hc.ext
  · rw [map_mul, map_mul, hy.1, one_mul, mul_one]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_mul, map_mul, hz, one_mul, mul_one]
    · rw [map_mul, map_mul, hy.2 u (by simpa using hu), one_mul, mul_one]

theorem Top_keep (hc : AdelicGLComponentProperties k n) (hrt : RightTranslationProperties k n) (hsp : LevelEigenspaceClosed) {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → G k n) (v : Pl k) (hy : ∀ i ∈ s, IsTrivialOffPlaces {v} (y i))
    (η : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)) (hv : v ∈ S) (a : Sys k) (M₁ : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n) (hIn : In η S a φ) (hL : Lev {v}ᶜ M₁ φ) (hS : IsSmoothVector₃ φ) :
    In η S a (Top s c y φ) ∧ Lev {v}ᶜ M₁ (Top s c y φ) ∧ IsSmoothVector₃ (Top s c y φ) := by
  obtain ⟨⟨V, _, hV⟩, s2⟩ := hsp k n η (S : Set (Pl k)) {v}ᶜ a M₁ fun u hu => (hIn.2.2 u hu).1
  have hmem : Top s c y φ ∈ V := by
    unfold Top
    rw [ContinuousLinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [ContinuousLinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ((hV _).2 ⟨(s2 φ).1 (y i) (fun u hu => (hy i hi).2 u fun h => hu (by
      have : u = v := by simpa using h
      rw [this]; exact hv)) hIn, fun z g hz => ?_⟩)
    show φ (g * z * y i) = φ (g * y i)
    have hzv : gv v z = 1 := hz.2.1 v (by simp)
    rw [mul_assoc, ← comm_on hc v (y i) z (hy i hi) hzv, ← mul_assoc]
    exact hL z _ hz
  refine ⟨((hV _).1 hmem).1, ((hV _).1 hmem).2, (hrt.sm (Top s c y) φ (fun y' => ?_) hS).1⟩
  unfold Top
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← hrt.mul.2, ← hrt.mul.2, comm_on hc v (y i) (jE y') (hy i hi) ((hc.jE y').2 v)]

end GeneralLinearForms.Proofs₂.LocalCutoffOperators
