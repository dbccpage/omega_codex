import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.MatrixEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalAdeles
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem ringEquiv_real_unique {R : Type} [Ring R] (e e' : R ≃+* ℝ) : e = e' := by
  ext x
  have h : (e'.toRingHom.comp e.symm.toRingHom : ℝ →+* ℝ) = RingHom.id ℝ := Subsingleton.elim _ _
  have h2 : e' (e.symm (e x)) = e x := RingHom.congr_fun h (e x)
  rw [e.symm_apply_apply] at h2
  exact h2.symm

theorem eq_zero_of_real_component_eq_zero (τ : ℚ →+* ℂ) (x : EE ℚ)
    (h : x.1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ = 0) : x = 0 := by
  refine Prod.ext ?_ ?_
  · funext w
    have : w = ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := Subtype.ext (Subsingleton.elim _ _)
    rw [this]; exact h
  · funext w
    exact absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)

theorem gr_one_iff (n : ℕ) (τ : ℚ →+* ℂ) (κ : G ℚ n) : gr τ κ = 1 ↔ glInfiniteComponent κ = 1 := by
  constructor
  · intro h
    apply Units.ext; apply Matrix.ext; intro a b
    have h1 : (gr τ κ).val a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by rw [h]; rfl
    have h2 : (pinf (κ.val a b) - (1 : Matrix (Fin n) (Fin n) (EE ℚ)) a b) = 0 := by
      apply eq_zero_of_real_component_eq_zero τ
      have h3 : (gr τ κ).val a b = (pinf (κ.val a b)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := rfl
      rw [h3] at h1
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.one_apply_eq] at h1 ⊢
        simp [h1]
      · simp only [Matrix.one_apply_ne hab] at h1 ⊢
        simp [h1]
    exact sub_eq_zero.1 h2
  · intro h
    ext a b
    have h1 : pinf (κ.val a b) = (1 : Matrix (Fin n) (Fin n) (EE ℚ)) a b := by
      have : (glInfiniteComponent κ).val a b = (1 : Matrix (Fin n) (Fin n) (EE ℚ)) a b := by rw [h]; rfl
      exact this
    have h3 : (gr τ κ).val a b = (pinf (κ.val a b)).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := rfl
    rw [h3, h1]
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]

theorem gr_rat (n : ℕ) (τ : ℚ →+* ℂ) (γ : GL (Fin n) ℚ) :
    gr τ (rat γ) = GeneralLinearGroup.map (algebraMap ℚ ℝ) γ := by
  ext a b
  have h : ((grA τ).comp (algebraMap ℚ (Ad ℚ)) : ℚ →+* ℝ) = algebraMap ℚ ℝ := Subsingleton.elim _ _
  exact congrArg (fun f : ℚ →+* ℝ => f (γ.val a b)) h

theorem main : ConverseTheoremPreliminaries.St_base → GodementJacquet.RealPlaceAdelicEmbedding → GodementJacquet.St_dec → ClassicalMaassForms.St_q0 := by
  intro _ glR dec n τ e
  obtain ⟨e0, ι, h, hGl⟩ := glR ℚ τ
  obtain rfl : e0 = e := ringEquiv_real_unique _ _
  have hj : (emb ι : GL (Fin n) ℝ →* G ℚ n) = infinitePlaceEmbedding _ e0 := (h n).1
  have hpr := hGl.pr.2 n
  rw [hj] at hpr
  have hgr : ∀ x : GL (Fin n) ℝ, gr τ (infinitePlaceEmbedding _ e0 x) = x := fun x => (hpr x).1
  have hcm : ∀ (κ : G ℚ n) x, gr τ κ = 1 → Commute κ (infinitePlaceEmbedding _ e0 x) := fun κ x hκ => (hpr x).2.2.2 κ hκ
  refine ⟨fun x => ⟨hgr x, fun v => (hpr x).2.1 v (by simp)⟩,
    GeneralLinearForms.Proofs₂.AdelicGroupComponents.cont_map _ hGl.pr.1, ?_, gr_one_iff n τ, hcm, gr_rat n τ, ?_⟩
  · intro g hg
    obtain ⟨e', he'⟩ := dec ℚ n
    have h1 := he' g hg
    have hu : (Finset.univ : Finset (ℚ →+* ℂ)) = {τ} := by
      ext σ; simp [Subsingleton.elim σ τ]
    rw [hu, Finset.toList_singleton] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    rw [ringEquiv_real_unique (e' τ) e0] at h1
    exact h1
  · intro g x
    set κ : G ℚ n := (infinitePlaceEmbedding _ e0 (gr τ g))⁻¹ * g with hκ
    have hκ1 : gr τ κ = 1 := by rw [hκ, map_mul, map_inv, hgr, inv_mul_cancel]
    have hg : g = infinitePlaceEmbedding _ e0 (gr τ g) * κ := by rw [hκ, mul_inv_cancel_left]
    have hc := (hcm κ x hκ1).eq
    rw [map_mul, map_mul, map_inv]
    conv_lhs => rw [hg]
    rw [_root_.mul_inv_rev, mul_assoc (infinitePlaceEmbedding _ e0 (gr τ g)) κ, hc]
    group

end GeneralLinearForms.Proofs₂.RationalAdeles
