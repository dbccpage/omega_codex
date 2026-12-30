import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.WeylOperators
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open MvPowerSeries ProP.Comparison Analytic
open scoped Matrix

variable {I J σ τ K : Type} [Fintype J] [Fintype σ] [NormedField K]

structure AreIntegrals (E : Matrix J J K) (V : Matrix I J K) (s : Option σ → MvPowerSeries J K)
    (x : J → MvPowerSeries σ K) : Prop where
  mem : ∀ a, s a ∈ holomorphic E V
  ne_zero : constantCoeff (s none) ≠ 0
  zero : ∀ j, constantCoeff (x j) = 0
  parameter : ∀ a, subst x (s (some a)) = X a * subst x (s none)
  critical : ∀ j, subst x (weyl E j (s none)) = 0
  isBounded : ∀ j a, IsBounded (pderiv a (x j))
  span : ∃ C, ∀ (ξ : J → MvPowerSeries σ K) m, 0 ≤ m → (∀ a, BoundedBy m (∑ j, ξ j * pderiv a (x j))) →
    (∀ b, BoundedBy m (act V ξ b)) → ∀ j, BoundedBy (C * m) (ξ j)

def HasWeylDerivativeBound (E : Matrix J J K) (φ : MvPowerSeries J K →ₗ[K] MvPowerSeries σ K) (C m : ℝ)
    (f : MvPowerSeries J K) : Prop :=
  ∀ l : List J, BoundedBy (m * C ^ l.length) (φ ((l.map (weyl E)).prod f))

variable {E : Matrix J J K} {V : Matrix I J K} {s : Option σ → MvPowerSeries J K}
  {x : J → MvPowerSeries σ K} {f : MvPowerSeries J K}

omit [Fintype σ] in
theorem boundedBy_act_weyl [IsUltrametricDist K] (hf : f ∈ holomorphic E V) {c m : ℝ} (hcm : 0 ≤ c * m)
    {b : I} (hc : ∀ j, ‖(V * (E - Eᵀ)ᵀ) b j‖ ≤ c) (l : List J)
    (φ : MvPowerSeries J K →ₗ[K] MvPowerSeries σ K)
    (h : ∀ k : List J, k.length ≤ l.length → BoundedBy m (φ ((k.map (weyl E)).prod f))) :
    BoundedBy (c * m) (φ (act V (weyl E · ((l.map (weyl E)).prod f)) b)) := by
  induction l generalizing φ with
  | nil => simpa [mem_holomorphic.1 hf b] using boundedBy_zero hcm
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, act_weyl_weyl, map_add, map_smul]
    exact (ih (φ ∘ₗ weyl E j) fun k hk => h (j :: k) (Nat.succ_le_succ hk)).add
      (boundedBy_smul (hc j) (h l (Nat.le_succ _)))

namespace AreIntegrals
variable (h : AreIntegrals E V s x)
include h

omit [Fintype σ] in
theorem hasSubst : HasSubst x := hasSubst_of_constantCoeff_zero h.zero

def expand : MvPowerSeries J K →ₗ[K] MvPowerSeries σ K :=
  (substAlgHom h.hasSubst).toLinearMap ∘ₗ LinearMap.mulRight K (s none)⁻¹

omit [Fintype σ] in
theorem expand_apply (f : MvPowerSeries J K) : h.expand f = subst x (f * (s none)⁻¹) := by
  rw [← coe_substAlgHom h.hasSubst]
  rfl

omit [Fintype σ] in
theorem expand_none : h.expand (s none) = 1 := by
  rw [expand_apply, MvPowerSeries.mul_inv_cancel _ h.ne_zero, ← coe_substAlgHom h.hasSubst, map_one]

omit [Fintype σ] in
theorem expand_some (a : σ) : h.expand (s (some a)) = X a := by
  rw [expand_apply, subst_mul h.hasSubst, h.parameter, mul_assoc, ← subst_mul h.hasSubst,
    ← h.expand_apply, expand_none, mul_one]

omit [Fintype σ] in
theorem constantCoeff_some (a : σ) : constantCoeff (s (some a)) = 0 := by
  simp [← constantCoeff_subst h.zero (s (some a)), h.parameter]

omit [Fintype σ] in
theorem pderiv_expand (f : MvPowerSeries J K) (a : σ) :
    pderiv a (h.expand f) = ∑ j, h.expand (weyl E j f) * pderiv a (x j) := by
  rw [expand_apply, pderiv_subst h.zero]
  simp [expand_apply, pderiv_div E h.ne_zero, subst_sub h.hasSubst, subst_mul h.hasSubst, h.critical]

omit [Fintype σ] in
theorem exists_hasWeylDerivativeBound [IsUltrametricDist K] [Finite I] : ∃ C ≥ 1, ∀ f ∈ holomorphic E V, ∀ m,
    BoundedBy m (h.expand f) → HasWeylDerivativeBound E h.expand C m f := by
  obtain ⟨C, span⟩ := h.span
  obtain ⟨c, hc⟩ := Finite.exists_le fun v : I × J => ‖(V * (E - Eᵀ)ᵀ) v.1 v.2‖
  obtain ⟨D, one, hD⟩ := exists_ge_ge 1 (C * max 1 c)
  refine ⟨D, one, fun f hf m hm l => ?_⟩
  have m0 := nonneg_of_boundedBy hm
  induction l using WellFounded.induction (measure List.length).wf with | _ l ih
  cases l with
  | nil => simpa
  | cons j l =>
    have lower (k : List J) (hk : k.length ≤ l.length) :
        BoundedBy (m * D ^ l.length) (h.expand ((k.map (weyl E)).prod f)) :=
      boundedBy_mono (ih k (Nat.lt_succ_of_le hk)) (by gcongr)
    refine boundedBy_mono (span (fun j => h.expand (weyl E j ((l.map (weyl E)).prod f)))
      (max 1 c * (m * D ^ l.length)) (by positivity) (fun a => ?_) (fun b => ?_) j) ?_
    · rw [← pderiv_expand]
      exact boundedBy_mono (boundedBy_pderiv (lower l le_rfl) a)
        (le_mul_of_one_le_left (by positivity) (le_max_left ..))
    · rw [← map_act]
      exact boundedBy_act_weyl hf (by positivity) (fun j => le_max_of_le_right (hc (b, j))) l _ lower
    · rw [← mul_assoc, List.length_cons, pow_succ', mul_left_comm m]
      gcongr

omit [Fintype σ] in
theorem eq_zero [CharZero K] (flat : ∀ b, act V (pderiv · f) b = 0) (hf : subst x f = 0) : f = 0 := by
  obtain ⟨C, span⟩ := h.span
  refine eq_zero_of_constantCoeff_eq_zero_of_pderiv_stable (P := fun f => (∀ b, act V (pderiv · f) b = 0) ∧ subst x f = 0)
    (fun f hf => by rw [← constantCoeff_subst h.zero, hf.2, map_zero]) (fun f j hf => ⟨fun b => ?_, ?_⟩)
    ⟨flat, hf⟩
  · simp only [Transport.pderiv_pderiv _ j, ← pderiv_act_eq_act_pderiv, hf.1, map_zero]
  · ext d
    simpa using span (fun j => subst x (pderiv j f)) 0 le_rfl
      (fun a => by rw [← pderiv_subst h.zero, hf.2, map_zero]; exact boundedBy_zero le_rfl)
      (fun b => by
        rw [← subst_act h.hasSubst, hf.1, ← coe_substAlgHom h.hasSubst, map_zero]
        exact boundedBy_zero le_rfl) j d

theorem weyl_div [CharZero K] {y : J → MvPowerSeries τ K} (hy : HasSubst y) (j : J) :
    subst y (weyl E j (s none) * (s none)⁻¹) =
      act (E - Eᵀ) (fun k => y k - subst (fun a => subst y (s (some a) * (s none)⁻¹)) (x k)) j := by
  have zero (a) : constantCoeff (s (some a) * (s none)⁻¹) = 0 := by simp [h.constantCoeff_some]
  have sub := hasSubst_of_constantCoeff_zero zero
  have flat (f : MvPowerSeries σ K) (b) :
      act V (pderiv · (subst (fun a => s (some a) * (s none)⁻¹) f)) b = 0 := by
    simp only [pderiv_subst zero, mul_comm (subst _ _)]
    rw [← Finset.sum_fn, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [act_mul, act_pderiv_div h.ne_zero (h.mem _), mem_holomorphic.1 (h.mem _), zero_mul, zero_mul]
  suffices weyl E j (s none) * (s none)⁻¹ - (act (E - Eᵀ) X j -
      subst (fun a => s (some a) * (s none)⁻¹) (act (E - Eᵀ) x j)) = 0 by
    rw [sub_eq_zero.1 this, ← Pi.sub_def, map_sub]
    simp only [subst_sub hy, subst_act sub, subst_act hy, subst_X hy, subst_comp_subst_apply sub hy,
      Pi.sub_apply]
  refine h.eq_zero (fun b => ?_) ?_
  · simp only [map_sub]
    rw [← Pi.sub_def, ← Pi.sub_def, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, flat,
      act_pderiv_div h.ne_zero (h.mem _), act_weyl_weyl, mem_holomorphic.1 (h.mem _), map_zero, zero_add,
      smul_mul_assoc, MvPowerSeries.mul_inv_cancel _ h.ne_zero, sub_zero, sub_eq_zero, act_apply]
    simp only [pderiv_act_X, Matrix.mul_apply, Finset.sum_smul, mul_smul, Matrix.transpose_apply]
  · rw [subst_sub h.hasSubst, subst_sub h.hasSubst, subst_mul h.hasSubst, h.critical,
      subst_comp_subst_apply sub h.hasSubst, subst_act h.hasSubst]
    simp [← h.expand_apply, h.expand_some, subst_X h.hasSubst, subst_self]

end AreIntegrals
end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
