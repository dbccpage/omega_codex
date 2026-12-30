import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.DbarOperator
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Jets

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
variable {g : ℕ} {f h φ ψ : (Fin g → ℂ) → ℂ} {v : Fin g → ℂ} {k : Fin g}
abbrev IsRealSmooth (f : (Fin g → ℂ) → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f
abbrev IsRealSmoothAt (f : (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) : Prop := ContDiffAt ℝ (⊤ : ℕ∞) f v

theorem IsRealSmoothAt.d (a : IsRealSmoothAt f v) : DifferentiableAt ℝ f v := a.differentiableAt (by simp)
theorem dbar_add₃ (a : IsRealSmoothAt f v) (b : IsRealSmoothAt h v) : dbar k (f + h) v = dbar k f v + dbar k h v := by
  simp only [dbar, fderiv_add a.d b.d, ContinuousLinearMap.add_apply]; ring
theorem dbar_sub₂ (a : IsRealSmoothAt f v) (b : IsRealSmoothAt h v) : dbar k (f - h) v = dbar k f v - dbar k h v := by
  simp only [dbar, fderiv_sub a.d b.d, ContinuousLinearMap.sub_apply]; ring
theorem dbar_mul₂ (a : IsRealSmoothAt f v) (b : IsRealSmoothAt h v) : dbar k (f * h) v = f v * dbar k h v + h v * dbar k f v := by
  simp only [dbar, fderiv_mul a.d b.d, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
theorem dbar_smul₂ (c : ℂ) (a : IsRealSmoothAt f v) : dbar k (c • f) v = c * dbar k f v := by
  simp only [dbar, fderiv_const_smul a.d, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
theorem dbar_sum₂ {J : Type} [Fintype J] {F : J → (Fin g → ℂ) → ℂ} (a : ∀ j, IsRealSmoothAt (F j) v) : dbar k (∑ j, F j) v = ∑ j, dbar k (F j) v := by
  simp only [dbar, fderiv_sum fun j _ => (a j).d, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
theorem dbar_congr₂ (e : f =ᶠ[𝓝 v] h) : dbar k f v = dbar k h v := by simp only [dbar, e.fderiv_eq]
theorem dbar_eq_zero_of_differentiableAt₃ (a : DifferentiableAt ℂ f v) : dbar k f v = 0 := by
  have : (Pi.single k I : Fin g → ℂ) = I • Pi.single k 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [dbar, (a.hasFDerivAt.restrictScalars ℝ).fderiv, ContinuousLinearMap.coe_restrictScalars', this, map_smul, smul_eq_mul]
  linear_combination (fderiv ℂ f v (Pi.single k 1) / 2) * I_mul_I
theorem lin_of (L : (Fin g → ℂ) →L[ℝ] ℂ) (a : ∀ k, (L (Pi.single k 1) + I * L (Pi.single k I)) / 2 = 0) (u) :
    L u = ∑ k, L (Pi.single k 1) * u k := by
  conv_lhs => rw [re_im u]
  simp only [map_sum, map_add, map_smul, real_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination (L (Pi.single k 1)) * re_add_im (u k) - 2 * I * (u k).im * a k + (u k).im * L (Pi.single k I) * I_mul_I
theorem hol_of (a : IsRealSmoothAt f v) (b : ∀ k, dbar k f v = 0) : DifferentiableAt ℂ f v :=
  (differentiableAt_iff_restrictScalars ℝ a.d).2 ⟨∑ k, fderiv ℝ f v (Pi.single k 1) • ContinuousLinearMap.proj k,
    ContinuousLinearMap.ext fun u => by rw [lin_of _ b u]; simp⟩
theorem IsRealSmoothAt.fd (a : IsRealSmoothAt f v) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) v := a.fderiv_right (by simp)
theorem IsRealSmoothAt.db (a : IsRealSmoothAt f v) (k) : IsRealSmoothAt (dbar k f) v :=
  ((a.fd.clm_apply contDiffAt_const).add (contDiffAt_const.mul (a.fd.clm_apply contDiffAt_const))).div_const 2
theorem IsRealSmooth.db (a : IsRealSmooth f) (k) : IsRealSmooth (dbar k f) := contDiff_iff_contDiffAt.2 fun _ => IsRealSmoothAt.db a.contDiffAt k
theorem dbar_comm (a : IsRealSmoothAt f v) (k l) : dbar k (dbar l f) v = dbar l (dbar k f) v := by
  have d := fun w => (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp v (a.fd.differentiableAt (by simp)).hasFDerivAt
  have e : ∀ l u, fderiv ℝ (dbar l f) v u = (fderiv ℝ (fderiv ℝ f) v u (Pi.single l 1) + I * fderiv ℝ (fderiv ℝ f) v u (Pi.single l I)) / 2 :=
    fun l u => by
      have : HasFDerivAt (dbar l f) _ v := ((d (Pi.single l 1)).add ((d (Pi.single l I)).const_mul I)).mul_const 2⁻¹
      rw [this.fderiv]; simp; ring
  have s := a.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  rw [dbar, dbar, e, e, e, e, s (Pi.single k 1), s (Pi.single k 1), s (Pi.single k I), s (Pi.single k I)]
  ring
theorem smooth_of_analyticEverywhere (a : AnalyticEverywhere f) : IsRealSmooth f := contDiff_iff_contDiffAt.2 fun v => (a v).contDiffAt.restrict_scalars ℝ

variable {ι : Type} [Fintype ι] {P : Matrix (Fin g) (Fin (g + g)) ℂ} {θ : ι → (Fin g → ℂ) → ℂ} {i j : ι}
structure ThetaSystemData (P : Matrix (Fin g) (Fin (g + g)) ℂ) (θ : ι → (Fin g → ℂ) → ℂ) : Prop where
  an : ∀ i, AnalyticEverywhere (θ i)
  ne : ∀ i, ∃ v, θ i v ≠ 0
  nz : ∀ v, ∃ i, θ i v ≠ 0
  onto : ∀ v, ∃ x, P *ᵥ rc x = v
  fac : ∀ m v, ∃ a ≠ (0 : ℂ), ∀ i, θ i (v + P *ᵥ zc m) = a * θ i v
def U (θ : ι → (Fin g → ℂ) → ℂ) : Set (Fin g → ℂ) := {v | ∀ i, θ i v ≠ 0}
def LatticePeriodicityCondition (P : Matrix (Fin g) (Fin (g + g)) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop := IsRealSmooth f ∧ ∀ m v, f (v + P *ᵥ zc m) = f v
namespace ThetaSystemData
variable (T : ThetaSystemData P θ)
include T
theorem cs (i) : IsRealSmooth (θ i) := smooth_of_analyticEverywhere (T.an i)
theorem op : IsOpen (U θ) := by
  rw [U, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (T.cs i).continuous continuous_const
theorem ev (e : Set.EqOn f h (U θ)) (t : v ∈ U θ) : f =ᶠ[𝓝 v] h := e.eventuallyEq_of_mem (T.op.mem_nhds t)
theorem ext (a : Continuous f) (b : Continuous h) (e : Set.EqOn f h (U θ)) : f = h := by
  refine Continuous.ext_on ?_ a b e
  rw [U, Set.setOf_forall]
  refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun (T.cs i).continuous continuous_const) fun i v => ?_
  rw [mem_closure_iff_frequently]
  by_contra H
  obtain ⟨w, hw⟩ := T.ne i
  exact hw (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => T.an i z) isPreconnected_univ (Set.mem_univ v)
    ((not_frequently.1 H).mono fun _ => not_not.1) (Set.mem_univ w))
theorem sh (t : v ∈ U θ) (m) : v + P *ᵥ zc m ∈ U θ := fun i => by
  obtain ⟨a, a0, h⟩ := T.fac m v
  exact h i ▸ mul_ne_zero a0 (t i)
def Pl (i j : ι) : Subalgebra ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {φ | (∃ (e : ℕ) (G : _), IsRealSmooth G ∧ ∀ v ∈ U θ, (θ i v * θ j v) ^ e * φ v = G v) ∧ ∀ m, ∀ v ∈ U θ, φ (v + P *ᵥ zc m) = φ v}
  mul_mem' := fun ⟨⟨e, G, a, b⟩, c⟩ ⟨⟨e', G', a', b'⟩, c'⟩ => ⟨⟨e + e', _, a.mul a', fun v t => by
    rw [← b v t, ← b' v t, Pi.mul_apply]; ring⟩, fun m v t => by rw [Pi.mul_apply, c m v t, c' m v t]; rfl⟩
  add_mem' := fun ⟨⟨e, G, a, b⟩, c⟩ ⟨⟨e', G', a', b'⟩, c'⟩ => ⟨⟨e + e', _, (a.mul (((T.cs i).mul (T.cs j)).pow e')).add
    (a'.mul (((T.cs i).mul (T.cs j)).pow e)), fun v t => by rw [← b v t, ← b' v t, Pi.add_apply]; ring⟩,
    fun m v t => by rw [Pi.add_apply, c m v t, c' m v t]; rfl⟩
  algebraMap_mem' c := ⟨⟨0, _, contDiff_const (c := c), fun v _ => by simp⟩, fun _ _ _ => rfl⟩
variable {T}
theorem of_q (a : LatticePeriodicityCondition P f) : f ∈ T.Pl i j := ⟨⟨0, f, a.1, by simp⟩, fun m v _ => a.2 m v⟩
theorem congr (a : φ ∈ T.Pl i j) (e : Set.EqOn ψ φ (U θ)) : ψ ∈ T.Pl i j := by
  obtain ⟨⟨n, G, b, c⟩, d⟩ := a
  exact ⟨⟨n, G, b, fun v t => by rw [e t, c v t]⟩, fun m v t => by rw [e t, e (T.sh t m), d m v t]⟩
theorem up (a : φ ∈ T.Pl i j) : ∃ e, ∀ e' ≥ e, ∃ G, IsRealSmooth G ∧ ∀ v ∈ U θ, (θ i v * θ j v) ^ e' * φ v = G v := by
  obtain ⟨e, G, b, c⟩ := a.1
  refine ⟨e, fun e' l => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_, b.mul (((T.cs i).mul (T.cs j)).pow n), fun v t => by rw [← c v t]; ring⟩
theorem left (a : φ ∈ T.Pl i i) (j) : φ ∈ T.Pl i j ∧ φ ∈ T.Pl j i := by
  obtain ⟨⟨e, G, b, c⟩, d⟩ := a
  exact ⟨⟨⟨2 * e, _, b.mul ((T.cs j).pow (2 * e)), fun v t => by rw [← c v t]; ring⟩, d⟩,
    ⟨⟨2 * e, _, b.mul ((T.cs j).pow (2 * e)), fun v t => by rw [← c v t]; ring⟩, d⟩⟩
theorem ca (a : φ ∈ T.Pl i j) (t : v ∈ U θ) : IsRealSmoothAt φ v := by
  obtain ⟨e, G, b, c⟩ := a.1
  refine (b.contDiffAt.mul ((((T.cs i).mul (T.cs j)).pow e).contDiffAt.inv (pow_ne_zero _ (mul_ne_zero (t i) (t j))))).congr_of_eventuallyEq
    (T.ev (fun w s => ?_) t)
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (mul_ne_zero (s i) (s j)))).2 ((mul_comm _ _).trans (c w s))
theorem theta_pow_mul_dbar_eq (a : φ ∈ T.Pl i j) {e : ℕ} {G} (c : ∀ v ∈ U θ, (θ i v * θ j v) ^ e * φ v = G v) (t : v ∈ U θ) :
    (θ i v * θ j v) ^ e * dbar k φ v = dbar k G v := by
  have := dbar_mul₂ (k := k) (((T.cs i).mul (T.cs j)).pow e).contDiffAt (ca a t)
  rw [dbar_eq_zero_of_differentiableAt₃ (((T.an i v).fun_mul (T.an j v)).fun_pow e).differentiableAt, mul_zero, add_zero] at this
  exact this.symm.trans (dbar_congr₂ (T.ev c t))
theorem db (a : φ ∈ T.Pl i j) (k) : dbar k φ ∈ T.Pl i j := by
  obtain ⟨e, G, b, c⟩ := a.1
  refine ⟨⟨e, _, b.db k, fun v t => theta_pow_mul_dbar_eq a c t⟩, fun m v t => ?_⟩
  rw [← dbar_congr₂ (T.ev (a.2 m) t), dbar, dbar, fderiv_comp_add_right]
end ThetaSystemData

end MumfordTateTateForms.LG.LevelRing.J
