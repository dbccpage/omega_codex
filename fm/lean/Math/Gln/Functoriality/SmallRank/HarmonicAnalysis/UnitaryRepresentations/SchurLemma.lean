import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] (σ : URep H)
def rL (g : H) : σ.E →L[ℂ] σ.E := (σ.ρ g).toContinuousLinearEquiv
theorem rho_adj (g : H) (x y : σ.E) : inner ℂ (σ.ρ g x) y = inner ℂ x (σ.ρ g⁻¹ y) := by
  rw [← (σ.ρ g).inner_map_map x, map_inv]; simp
theorem schur_sa (A : σ.E →L[ℂ] σ.E) (hA : IsSelfAdjoint A) (h : ∀ g x, A (σ.ρ g x) = σ.ρ g (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  have := σ.nontriv
  have cm : ∀ (f : ℝ → ℝ) g x, cfc f A (σ.ρ g x) = σ.ρ g (cfc f A x) := fun f g x =>
    DFunLike.congr_fun (Commute.cfc_real (a := A) (b := rL σ g) (ContinuousLinearMap.ext (h g)) f).eq x
  obtain ⟨a, ha⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  have : spectrum ℝ A ⊆ {a} := fun b hb => by
    by_contra hab
    have hab : b ≠ a := hab
    let m := (a + b) / 2
    let f : ℝ → ℝ := fun t => max ((t - m) * (a - b)) 0
    let f' : ℝ → ℝ := fun t => max ((t - m) * (b - a)) 0
    have nz : ∀ (f : ℝ → ℝ) a, Continuous f → a ∈ spectrum ℝ A → f a ≠ 0 → cfc f A ≠ 0 := fun f a hf ha h0 e => by
      have := cfc_map_spectrum f A hA hf.continuousOn
      rw [e, spectrum.zero_eq] at this
      exact h0 (this.symm ▸ mem_image_of_mem f ha : f a ∈ ({0} : Set ℝ))
    have sq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hab.symm)
    have z : cfc f A * cfc f' A = 0 := by
      rw [← cfc_mul f f' A (by fun_prop) (by fun_prop), ← cfc_zero ℝ A]
      refine cfc_congr fun t _ => ?_
      rcases le_total ((t - m) * (a - b)) 0 with k | k
      · simp [f, k]
      · have : (t - m) * (b - a) ≤ 0 := by linarith
        simp [f', this]
    rcases σ.irr (LinearMap.ker (cfc f A).toLinearMap) (cfc f A).isClosed_ker (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      exact (cm f g x).trans (by rw [show cfc f A x = 0 from hx, map_zero])) with k | k
    · refine nz f' b (by fun_prop) hb (lt_max_of_lt_left (by simp only [m]; nlinarith)).ne' ?_
      ext x
      exact (Submodule.eq_bot_iff _).1 k _ (DFunLike.congr_fun z x)
    · refine nz f a (by fun_prop) ha (lt_max_of_lt_left (by simp only [m]; nlinarith)).ne' ?_
      ext x
      exact (k ▸ Submodule.mem_top : x ∈ LinearMap.ker (cfc f A).toLinearMap)
  exact ⟨a, fun x => by
    rw [CFC.eq_algebraMap_of_spectrum_subset_singleton A a this hA, Algebra.algebraMap_eq_smul_one]; simp⟩
theorem schur_op (A : σ.E →L[ℂ] σ.E) (h : ∀ g x, A (σ.ρ g x) = σ.ρ g (A x)) : ∃ c : ℂ, ∀ x, A x = c • x := by
  have h' : ∀ g x, star A (σ.ρ g x) = σ.ρ g (star A x) := fun g x => ext_inner_left ℂ fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ← inv_inv g, ← rho_adj,
      ← rho_adj, ContinuousLinearMap.adjoint_inner_right, h]
  obtain ⟨a, ha⟩ := schur_sa σ (A + star A) (IsSelfAdjoint.add_star_self A) fun g x => by simp [h, h']
  obtain ⟨b, hb⟩ := schur_sa σ (Complex.I • (A - star A)) (by
    simp [IsSelfAdjoint, ← smul_neg]) fun g x => by simp [h, h']
  refine ⟨(a - Complex.I * b) / 2, fun x => ?_⟩
  have h1 := ha x
  have h2 := congrArg (Complex.I • ·) (hb x)
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    smul_smul, Complex.I_mul_I] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℂ) • h1 - (1 / 2 : ℂ) • h2
variable [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
def RightRegularL2 (g : H) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (· * g) (measurePreserving_mul_right μ g)
theorem rightRegularL2_ae_eq (g : H) (F : Lp ℂ 2 μ) : RightRegularL2 μ g F =ᵐ[μ] fun x => F (x * g) :=
  Lp.coeFn_compMeasurePreserving _ _
theorem rightRegularL2_matrixCoeff (g : H) (x w : σ.E) {F : Lp ℂ 2 μ} (h : F =ᵐ[μ] σ.co x w) : RightRegularL2 μ g F =ᵐ[μ] σ.co (σ.ρ g x) w :=
  (rightRegularL2_ae_eq μ g F).trans (((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp h).trans
    (ae_of_all _ fun y => by simp [URep.co]))
theorem inner_rightRegularL2_left (g : H) (F F' : Lp ℂ 2 μ) : inner ℂ (RightRegularL2 μ g F) F' = inner ℂ F (RightRegularL2 μ g⁻¹ F') := by
  rw [← (RightRegularL2 μ g).inner_map_map F]
  congr 1
  refine Lp.ext ((rightRegularL2_ae_eq μ g _).trans (((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (rightRegularL2_ae_eq μ g⁻¹ F')).trans (ae_of_all _ fun y => by simp))).symm
theorem exists_T (w : σ.E) (h : ∃ x, x ≠ 0 ∧ MemLp (σ.co x w) 2 μ) :
    ∃ T : σ.E →L[ℂ] Lp ℂ 2 μ, ∀ x, T x =ᵐ[μ] σ.co x w := by
  let Γ : Submodule ℂ (WithLp 2 (σ.E × Lp ℂ 2 μ)) :=
    { carrier := {p | p.snd =ᵐ[μ] σ.co p.fst w}
      zero_mem' := (Lp.coeFn_zero _ _ _).trans (ae_of_all _ fun y => by simp [URep.co])
      add_mem' := fun {a b} ha hb => (Lp.coeFn_add _ _).trans ((EventuallyEq.add (show a.snd =ᵐ[μ] σ.co a.fst w from ha)
        (show b.snd =ᵐ[μ] σ.co b.fst w from hb)).trans
        (ae_of_all _ fun y => by simp [URep.co]))
      smul_mem' := fun c a ha => (Lp.coeFn_smul _ _).trans ((EventuallyEq.const_smul
        (show a.snd =ᵐ[μ] σ.co a.fst w from ha) c).trans
        (ae_of_all _ fun y => by simp [URep.co])) }
  have cl : IsClosed (Γ : Set (WithLp 2 (σ.E × Lp ℂ 2 μ))) := by
    refine IsSeqClosed.isClosed fun p q hp hq => ?_
    have h1 := ((WithLp.continuous_fst 2 _ _).tendsto q).comp hq
    have h2 := ((WithLp.continuous_snd 2 _ _).tendsto q).comp hq
    obtain ⟨ns, a, b⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
    filter_upwards [b, ae_all_iff.2 fun i => hp (ns i)] with y y1 y2
    refine tendsto_nhds_unique y1 (Tendsto.congr (fun i => (y2 i).symm) ?_)
    exact tendsto_const_nhds.inner (((σ.ρ y).continuous.tendsto _).comp (h1.comp a.tendsto_atTop))
  have : CompleteSpace Γ := cl.completeSpace_coe
  let P := Γ.starProjection
  let j : σ.E →L[ℂ] WithLp 2 (σ.E × Lp ℂ 2 μ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ _)
  let U : H → WithLp 2 (σ.E × Lp ℂ 2 μ) → WithLp 2 (σ.E × Lp ℂ 2 μ) := fun g p =>
    WithLp.toLp 2 (σ.ρ g p.fst, RightRegularL2 μ g p.snd)
  have UΓ : ∀ g, ∀ p ∈ Γ, U g p ∈ Γ := fun g p hp => rightRegularL2_matrixCoeff σ μ g _ w hp
  have PU : ∀ g x, P (j (σ.ρ g x)) = U g (P (j x)) := fun g x =>
    Γ.eq_starProjection_of_mem_of_inner_eq_zero (UΓ g _ (Γ.starProjection_apply_mem _)) fun q hq => by
      have := Γ.starProjection_inner_eq_zero (j x) _ (UΓ g⁻¹ q hq)
      rw [← this, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change _ = inner ℂ _ (σ.ρ g⁻¹ q.fst) + inner ℂ _ (RightRegularL2 μ g⁻¹ q.snd)
      rw [← rho_adj, ← inner_rightRegularL2_left]
      simp [U, j, P, inner_sub_left]
  obtain ⟨c, hc⟩ := schur_op σ ((WithLp.fstL 2 ℂ _ _).comp (P.comp j)) fun g x => congrArg WithLp.fst (PU g x)
  have hc : ∀ x, (P (j x)).fst = c • x := hc
  have c0 : c ≠ 0 := fun z => by
    obtain ⟨x, x0, hx⟩ := h
    have m : WithLp.toLp 2 (x, hx.toLp) ∈ Γ := hx.coeFn_toLp
    have h1 := Γ.starProjection_inner_eq_zero (j x) _ (Γ.starProjection_apply_mem (j x))
    have h2 : inner ℂ (j x) (P (j x)) = 0 := by
      rw [WithLp.prod_inner_apply]
      change inner ℂ x (P (j x)).fst + inner ℂ 0 _ = 0
      simp [hc, z]
    rw [inner_sub_left, h2, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
    have h3 := Γ.starProjection_inner_eq_zero (j x) _ m
    rw [h1, sub_zero, WithLp.prod_inner_apply] at h3
    change inner ℂ x x + inner ℂ 0 _ = 0 at h3
    exact x0 (by simpa using h3)
  refine ⟨c⁻¹ • (WithLp.sndL 2 ℂ _ _).comp (P.comp j), fun x => ?_⟩
  have := Γ.smul_mem c⁻¹ (Γ.starProjection_apply_mem (j x))
  have e : (c⁻¹ • P (j x)).fst = x := by rw [WithLp.smul_fst, hc, inv_smul_smul₀ c0]
  have t : (c⁻¹ • P (j x)).snd =ᵐ[μ] σ.co (c⁻¹ • P (j x)).fst w := this
  rw [e] at t
  exact t
end WhittakerFunctionals
