import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.Decay
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaCocycle.Stokes
noncomputable section
open Matrix Filter Topology MeasureTheory NumberField
open scoped ComplexOrder
namespace ArtinSoluble.L.Op
open C.Rec Loc
open Z.K (cob herm Frac gauss gaussAt push)
variable {k J I Γ : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J] [Nonempty J]
  {σ : k →+* ℂ} {ϕ : (J → k) → ℂ}

omit [Nonempty J] in
theorem Th.countable : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ)
attribute [local instance] Th.countable

theorem Th.det_eq_zero {U : J → Submodule k (J → k)} {H : J → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) (h : iInf U ≠ ⊥) (l) :
    (of fun i => H i *ᵥ star l).det = 0 := by
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine exists_mulVec_eq_zero_iff.1 ⟨σ ∘ v, fun h => v0 (funext fun j => by simpa using congrFun h j), funext fun i => ?_⟩
  obtain ⟨A, h1, h2⟩ := exists_root (hH i).pos
  have : A (σ ∘ v) = 0 := by simpa [h2] using ((hH i).ker (σ ∘ v)).2 (Submodule.subset_span ⟨v, iInf_le U i hv, rfl⟩)
  exact (dotProduct_comm _ _).trans ((h1 (σ ∘ v) l).trans (by simp [this]))

theorem Th.frac_apply (P R : MvPolynomial J ℂ) (l u) : frac σ ϕ P R (σ ∘ l) u = ϕ l * P.eval u * R.eval (star (σ ∘ l)) := by
  rw [frac, σ.injective.comp_left.extend_apply]

theorem Th.pol_frac (H : J → Matrix J J ℂ) (P R : MvPolynomial J ℂ) :
    Pol fun t z => P.eval (Th.vec H t z) * (R.eval (star z) * (of fun i => H i *ᵥ star z).det) :=
  (Pol.eval (Pol.u H) P).mul ((Pol.eval Pol.bar R).mul (.det H))

theorem Th.gaussAt_frac (H : J → Matrix J J ℂ) (P R : MvPolynomial J ℂ) (t) : gaussAt H (frac σ ϕ P R) t =
    ∑' l, term (σ ∘ ·) ϕ (fun t z => P.eval (Th.vec H t z) * (R.eval (star z) * (of fun i => H i *ᵥ star z).det)) H t l := by
  rw [gaussAt, ← σ.injective.comp_left.tsum_eq (Function.support_subset_iff'.2 fun x hx => by simp [frac, Function.extend_apply' _ _ _ hx])]
  exact tsum_congr fun l => by simp only [frac_apply, term, Th.vec, herm]; ring

theorem gauss_push (γ : GL J ℂ) {H H' : J → Matrix J J ℂ} (h : ∀ i z w, herm (H' i) (γ.val *ᵥ z) (γ.val *ᵥ w) = herm (H i) z w)
    (α : Frac J) : gauss H' (push γ α) = gauss H α := by
  have e : ∀ i w, (H' i *ᵥ star (γ.val *ᵥ w)) ᵥ* γ.val = H i *ᵥ star w := fun i w => dotProduct_eq _ _ fun z => by
    rw [← dotProduct_mulVec, dotProduct_comm, dotProduct_comm _ z]; exact h i z w
  refine congrArg (integral _) (funext fun t => ?_)
  rw [gaussAt, ← (mulVec_injective_of_isUnit γ.isUnit).tsum_eq fun x _ => mulVec_surjective_iff_isUnit.2 γ.isUnit x]
  refine tsum_congr fun l => ?_
  rw [show (of fun i => H i *ᵥ star l) = (of fun i => H' i *ᵥ star (γ.val *ᵥ l)) * γ.val from funext fun i => (e i l).symm, det_mul]
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, Th.herm_sum, h, sum_mulVec, smul_mulVec, sum_vecMul, smul_vecMul, e, mulVec_mulVec, γ.inv_mul, one_mulVec]
  ring

theorem gauss_scale (H : J → Matrix J J ℂ) {c : J → ℝ} (hc : ∀ i, 0 < c i) (α : Frac J) :
    gauss (fun i => (c i : ℂ) • H i) α = gauss H α := by
  let f := (toLin' (diagonal c)).toContinuousLinearMap
  have hf : ∀ t i, f t i = c i * t i := mulVec_diagonal c
  have := integral_image_eq_integral_abs_det_fderiv_smul volume Th.measurableSet_orth (fun _ _ => f.hasFDerivWithinAt)
    (fun a _ b _ h => funext fun i => mul_left_cancel₀ (hc i).ne' (by rw [← hf, h, hf])) (gaussAt H α)
  rw [show f '' {t | ∀ i, 0 < t i} = {t | ∀ i, 0 < t i} from Set.Subset.antisymm (Set.forall_mem_image.2 fun t h i => hf t i ▸ mul_pos (hc i) (h i))
    fun t h => ⟨t / c, fun i => div_pos (h i) (hc i), funext fun i => (hf _ i).trans (mul_div_cancel₀ _ (hc i).ne')⟩] at this
  refine (this.trans (congrArg (integral _) (funext fun t => ?_))).symm
  rw [show f.det = ∏ i, c i by simp [f], abs_of_pos (Finset.prod_pos fun i _ => hc i), Complex.real_smul, gaussAt, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have d : (of fun i => (c i : ℂ) • H i *ᵥ star l).det = _ := det_mul_column (fun i => (c i : ℂ)) (of fun i => H i *ᵥ star l)
  simp only [smul_mulVec, d, hf, fun i => mul_comm (c i) (t i), Complex.ofReal_mul, mul_smul, Complex.ofReal_prod]
  ring

theorem gauss_degenerate {U : J → Submodule k (J → k)} {H : J → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) (h : iInf U ≠ ⊥)
    (α : Frac J) : gauss H α = 0 := by simp [gauss, gaussAt, Th.det_eq_zero hH h]

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
include hk hσ

theorem theta_le [Fintype I] {U : I → Submodule k (J → k)} {H : I → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) (h : iInf U = ⊥)
    (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) (R : MvPolynomial (J ⊕ J) ℂ) (n : ℕ) : ∃ C : ℝ, ∃ ε > 0, ∀ t : I → ℝ, (∀ i, 0 < t i) →
      ‖∑' l : J → k, ϕ l * R.eval (Sum.elim (σ ∘ l) (star (σ ∘ l))) * Complex.exp (-herm (∑ i, (t i : ℂ) • H i) (σ ∘ l) (σ ∘ l))‖ ≤
        C * ‖(∑ i, (t i : ℂ) • H i).det‖ ^ n * Real.exp (-ε * ∑ i, t i) := by
  obtain ⟨C, ε, e0, h⟩ := Th.theta hk hσ hH h hϕ R n
  exact ⟨C, ε, e0, fun t ht => (h t ht).elim fun x h => h.1.tsum_eq ▸ h.2⟩

theorem Th.decays [Fintype I] {U : I → Submodule k (J → k)} {H : I → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i)) (h : iInf U = ⊥)
    (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) : Decays (σ ∘ ·) ϕ H := fun R => by
  have := theta hk hσ hH h hϕ R 0
  simp only [pow_zero, mul_one] at this; exact this

theorem integrableOn_gaussAt {U : J → Submodule k (J → k)} {H : J → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i))
    (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) (P R : MvPolynomial J ℂ) : IntegrableOn (gaussAt H (frac σ ϕ P R)) {t | ∀ i, 0 < t i} := by
  by_cases h : iInf U = ⊥
  · rw [IntegrableOn, Th.orth_eq, funext (Th.gaussAt_frac H P R)]
    exact (Th.decays hk hσ hH h hϕ).integrable (Th.pol_frac H P R)
  · unfold gaussAt; simp [Th.det_eq_zero hH h]

theorem gauss_sum [Fintype I] {U : J → Submodule k (J → k)} {H : J → Matrix J J ℂ} (hH : ∀ i, IsForm σ (U i) (H i))
    {ϕ : I → (J → k) → ℂ} (hϕ : ∀ a, IsThetaAdmissible 1 (Set.range U) (ϕ a)) (c : I → ℂ) (P R : I → MvPolynomial J ℂ) :
    gauss H (∑ a, c a • frac σ (ϕ a) (P a) (R a)) = ∑ a, c a * gauss H (frac σ (ϕ a) (P a) (R a)) := by
  by_cases h : iInf U = ⊥; swap
  · simp [gauss_degenerate hH h]
  simp only [gauss, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrableOn_gaussAt hk hσ hH (hϕ a) _ _).const_mul _]
  refine setIntegral_congr_fun Th.measurableSet_orth fun t ht => HasSum.tsum_eq (.congr_fun (hasSum_sum fun a _ => (Summable.hasSum ?_).mul_left (c a)) fun l => ?_)
  · refine (σ.injective.comp_left.summable_iff fun x hx => by simp [frac, Function.extend_apply' _ _ _ hx]).1
      (((Th.decays hk hσ hH h (hϕ a)).summable (Th.pol_frac H (P a) (R a)) ht).congr fun l => ?_)
    simp only [Function.comp_apply, Th.frac_apply, Th.term, Th.vec, herm]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem gauss_cob {g : ℕ} (o : J ≃ Fin g) {U : Fin (g + 1) → Submodule k (J → k)} {H : Fin (g + 1) → Matrix J J ℂ}
    (hH : ∀ i, IsForm σ (U i) (H i)) (hϕ : IsThetaAdmissible 1 (Set.range U) ϕ) (P R : MvPolynomial J ℂ) :
    ∑ i : Fin (g + 1), (-1) ^ (i : ℕ) * gauss (fun j => H (i.succAbove (o j))) (frac σ ϕ P R) = 0 := by
  by_cases h : iInf U = ⊥; swap
  · exact Finset.sum_eq_zero fun i _ => by
      rw [gauss_degenerate (fun j => hH (i.succAbove (o j))) (ne_bot_of_le_ne_bot h (le_iInf_comp U _)), mul_zero]
  have d := Th.decays hk hσ hH h hϕ
  have hR := fun i : Fin (g + 1) => (Th.Pol.eval (I := Fin (g + 1)) Th.Pol.bar R).mul (.det fun j => H (i.succAbove (o j)))
  have hF := fun i => (Th.pol_der H P i).mul (hR i)
  have key : ∀ i : Fin (g + 1), gauss (fun j => H (i.succAbove (o j))) (frac σ ϕ P R) = -∫ t, ∑' l, Th.term (σ ∘ ·) ϕ (fun t z =>
      (∑ j, (H i *ᵥ star z) j * Th.der H P j t z) * (R.eval (star z) * (of fun j => H (i.succAbove (o j)) *ᵥ star z).det)) H t l ∂Th.orth _ := fun i => by
    by_cases h : ⨅ j, U (i.succAbove (o j)) = ⊥; swap
    · simp [gauss, gaussAt, Th.term, Th.det_eq_zero (fun j => hH (i.succAbove (o j))) h]
    have sub := Set.range_comp_subset_range i.succAbove U
    rw [Th.stokes i d (Th.decays hk hσ (fun j => hH (i.succAbove j)) (o.iInf_comp.symm.trans h) ⟨hϕ.tame, hϕ.origin, fun _ h => hϕ.miss _ (sub h),
      fun _ h => hϕ.kill _ (h.trans sub)⟩) (Th.form_gap hk hσ (hH i) hϕ.tame (hϕ.miss _ ⟨i, rfl⟩)) P (hR i), neg_neg, gauss, Th.orth_eq,
      ← (measurePreserving_piCongrLeft (fun _ => volume.restrict (Set.Ioi (0 : ℝ))) o).symm.integral_comp']
    refine congrArg (integral _) (funext fun t => ?_)
    simp only [Th.gaussAt_frac, Th.term, Th.vec, ← o.sum_comp]; rfl
  simp only [key, mul_neg, Finset.sum_neg_distrib, neg_eq_zero, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (d.integrable (hF i)).const_mul _]
  refine integral_eq_zero_of_ae (Th.ae_orth.mono fun t ht => (hasSum_sum fun i _ => (d.summable (hF i) ht).hasSum.mul_left _).unique (hasSum_zero.congr_fun fun l => ?_))
  simp only [Th.term, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
  generalize Complex.exp _ = E
  rw [← zero_mul (ϕ l * Th.der H P j t (σ ∘ l) * R.eval (star (σ ∘ l)) * E), ← Th.cramer o (fun i => H i *ᵥ star (σ ∘ l)) j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gauss_prod {ϕ : J → k → ℂ} (hϕ : ∀ i, IsDiv 1 (ϕ i)) (r j : J → ℕ) :
    gauss (fun i => .single i i 1) (frac σ (fun x => ∏ i, ϕ i (x i)) (∏ i, .X i ^ r i) (∏ i, .X i ^ j i)) =
      ∏ i, ek σ (ϕ i) (r i) (j i) := by
  simp only [ek, gauss, Th.orth_eq]
  rw [← integral_fintype_prod_eq_prod]
  refine congrArg (integral _) (funext fun t => ?_)
  rw [Th.gaussAt_frac, ← Th.tsum_pi]
  have e1 : ∀ z : J → ℂ, (of fun i => single i i 1 *ᵥ z) = diagonal z := fun z => by
    ext a b; simp [single_mulVec, diagonal_apply, Function.update_apply, eq_comm]
  have e2 : ∀ z i, Th.vec (fun i => single i i 1) t z i = t i * star z i := fun z i => by
    simp [Th.vec, sum_mulVec, single_mulVec, Function.update_apply]
  simp only [Th.term, e1, det_diagonal, map_prod, dotProduct, ← Finset.sum_neg_distrib, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine tsum_congr fun l => Finset.prod_congr rfl fun i _ => ?_
  simp only [map_pow, MvPolynomial.eval_X, e2, Pi.star_apply, Function.comp_apply, Complex.star_def]; ring_nf

end ArtinSoluble.L.Op
