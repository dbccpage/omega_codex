import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.ClassTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem mem_Ct_iff_finite_part_mem (B : Set (G k m)) (g : G k m) : g ∈ FinitePartPreimage B ↔ fin g ∈ B := Iff.rfl

theorem invariant_indicator_finitePartPreimage (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat) (M : (Ad k)ˣ) (F : G k m → ℂ) (hZ : IsInvariantUnipotentTrivialColumns 0 F) : IsInvariantUnipotentTrivialColumns 0 ((FinitePartPreimage (D M 1)).indicator F) := by
  intro y g hy
  have hy' : Uni y := ((hm _ m).z0 y).2.1.2 hy
  have e : y * g ∈ FinitePartPreimage (D M 1) ↔ g ∈ FinitePartPreimage (D M 1) := by
    rw [mem_Ct_iff_finite_part_mem, mem_Ct_iff_finite_part_mem, fin_mul hc]
    exact D_left hm M 1 _ _ (uni_fin hb hc y hy') (ginf_fin_eq_one hc y)
  by_cases hg : g ∈ FinitePartPreimage (D M 1)
  · rw [Set.indicator_of_mem (e.2 hg), Set.indicator_of_mem hg, hZ y g hy]
  · rw [Set.indicator_of_notMem (fun h => hg (e.1 h)), Set.indicator_of_notMem hg]

theorem sG (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (g : G k m) (hg : g ∈ FinitePartPreimage (D M 1)) :
    ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ := by
  obtain ⟨y, σ, hy, hy1, hσ, e⟩ := (mem_Ct_iff_finite_part_mem _ _).1 hg
  refine ⟨y, glInfiniteComponent g, σ, hy, hσ, ?_⟩
  have h := eq_fin g
  rw [e, mul_one, ← mul_assoc, arch_embedding_comm_of_infinite_part_eq_one hc _ y hy1] at h
  exact h

theorem mG (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (x : GL (Fin m) (EE k)) (σ : G k m) (hσ : Near Set.univ 0 M σ) : jE x * σ ∈ FinitePartPreimage (D M 1) := by
  rw [mem_Ct_iff_finite_part_mem, fin_mul hc, finite_part_arch_embedding hc, one_mul, fin_id hc σ (infinite_component_eq_one_of_near_zero hσ)]
  exact ⟨1, σ, uni_one, map_one _, hσ, by rw [one_mul, one_mul]⟩

end GeneralLinearForms.Proofs₂.OpenFinitePart
