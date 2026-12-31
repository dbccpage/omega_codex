import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.PreparedPair
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.AllPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionZetaNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem logNormDet_unipotent_mul₄ (hmat : ReductionTheory.St_mat) (hom : ReductionTheory.ReductionTheoryDef3) (y g : G k m) (hy : Uni y) : lnd (y * g) = lnd g := by
  have hmul := (hom k m).lnd.2.1
  have h1 : lnd (1 : G k m) = 0 := by
    have := hmul (1 : G k m) 1; rw [mul_one] at this; linarith
  have h2 : GeneralLinearGroup.det y = GeneralLinearGroup.det (1 : G k m) := by
    rw [map_one]; exact ((hmat (Ad k) m).z0 y).2.2.2.2.2.2 hy
  have h3 : lnd y = 0 := by unfold lnd at h1 ⊢; rw [h2]; exact h1
  rw [hmul, h3, zero_add]

def ZetaIntegrationDomain (k : Type) [Field k] [NumberField k] (m : ℕ) (S₀ : Finset (Pl k)) : Set (G k m) := {h | ∀ u ∉ S₀, NK u h}

theorem mul_mem_Dm_iff_of_zs (hm : ReductionTheory.St_mat) (S₀ : Finset (Pl k)) (y g : G k m) (hy : IsUnipotentTrivialColumns₂ 0 y) : y * g ∈ ZetaIntegrationDomain k m S₀ ↔ g ∈ ZetaIntegrationDomain k m S₀ := by
  simp only [ZetaIntegrationDomain, Set.mem_setOf_eq, GeneralLinearForms.Proofs₂.EulerProductAllPlaces.unipotentCompact_mul_left_iff hm _ y g hy]

theorem mem_domain_of_near (S₀ : Finset (Pl k)) (ε : ℝ) (M : (Ad k)ˣ) (y : G k m) (h : Near Set.univ ε M y) : y ∈ ZetaIntegrationDomain k m S₀ := by
  intro u _
  refine ⟨1, fun a b _ => by simp [Matrix.one_apply], ?_⟩
  rw [one_mul]; exact (h.2.2 u).1

variable [AdeleTopologyProperties k]

theorem isClosed_Dm (h1 : ReductionTheory.St_eu1) (S₀ : Finset (Pl k)) : IsClosed (ZetaIntegrationDomain k m S₀) := by
  have : ZetaIntegrationDomain k m S₀ = ⋂ w, ⋂ (_ : w ∉ S₀), {h | NK w h} := by ext; simp [ZetaIntegrationDomain]
  rw [this]
  refine isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  obtain ⟨ϖ, hϖ⟩ := exUnif w
  exact (GeneralLinearForms.Proofs₂.EulerProductAllPlaces.isClopen_unipotentCompact h1 w ϖ hϖ).1

theorem integ (hmat : ReductionTheory.St_mat) (hom : ReductionTheory.ReductionTheoryDef3) (hmod : ReductionTheory.St_mod) (h1 : ReductionTheory.St_eu1) (S₀ : Finset (Pl k)) (F : G k m → ℂ)
    (hF : Continuous F) (hZ : IsInvariantUnipotentTrivialColumns 0 F)
    (hs : ∀ h, (∀ u ∉ S₀, NK u h) → F h ≠ 0 → ∃ y, Uni y ∧ y * h ∈ (BoundedEntriesSet₂ 2 : Set (G k m))) (σ : ℝ) :
    Integrable (fun x => F x * exp (σ * lnd x)) ((qm k m 0).restrict (ZetaIntegrationDomain k m S₀)) := by
  have hl : Continuous (lnd : G k m → ℝ) := (hom k m).lnd.1
  have hc : Continuous (fun x : G k m => F x * exp (σ * lnd x)) := by fun_prop
  obtain ⟨C, hC⟩ := ((hom k m).cpt 2).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨hE, hfin⟩ := (hmod k m).2 2
  set E : Set (G k m) := {g | ∃ y, Uni y ∧ y * g ∈ BoundedEntriesSet₂ 2} with hEd
  have hi : Integrable (E.indicator fun _ => C) ((qm k m 0).restrict (ZetaIntegrationDomain k m S₀)) := by
    rw [integrable_indicator_iff hE]
    refine integrableOn_const (C := C) (ne_of_lt (lt_of_le_of_lt ?_ hfin))
    exact Measure.restrict_apply_le _ _
  refine hi.mono' hc.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (isClosed_Dm h1 S₀).measurableSet fun h hh => ?_
  by_cases h0 : F h = 0
  · rw [h0, zero_mul, norm_zero]
    refine Set.indicator_nonneg (fun x hx => ?_) h
    obtain ⟨y, _, hy⟩ := hx
    exact (norm_nonneg _).trans (hC _ hy)
  · obtain ⟨y, hy, hyo⟩ := hs h hh h0
    have hE' : h ∈ E := ⟨y, hy, hyo⟩
    rw [Set.indicator_of_mem hE']
    have := hC _ hyo
    rwa [hZ y h (((hmat (Ad k) m).z0 y).2.1.1 hy), logNormDet_unipotent_mul₄ hmat hom y h hy] at this

end GeneralLinearForms.Proofs₂.TestFunctionZetaNonvanishing
