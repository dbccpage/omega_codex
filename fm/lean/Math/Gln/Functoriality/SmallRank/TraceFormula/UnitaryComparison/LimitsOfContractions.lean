import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
section

open scoped Topology Classical ComplexConjugate InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Spec
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def kerS {ι : Type} (S : ι → E →L[ℂ] E) : Submodule ℂ E := ⨅ i, (S i).ker
theorem mem_kerS {ι : Type} {S : ι → E →L[ℂ] E} {v} : v ∈ kerS S ↔ ∀ i, S i v = 0 := by
  simp [kerS, Submodule.mem_iInf]
theorem kerS_closed {ι : Type} (S : ι → E →L[ℂ] E) : IsClosed (kerS S : Set E) := by
  rw [kerS, Submodule.coe_iInf]; exact isClosed_iInter fun i => (S i).isClosed_ker
instance {ι : Type} (S : ι → E →L[ℂ] E) : (kerS S).HasOrthogonalProjection :=
  have := (kerS_closed S).completeSpace_coe; inferInstance
def pj {ι : Type} (S : ι → E →L[ℂ] E) : E →L[ℂ] E := (kerS S).starProjection
section
variable {ι : Type} {S : ι → E →L[ℂ] E}
theorem apply_kernelProjection (v i) : S i (pj S v) = 0 := mem_kerS.1 ((kerS S).starProjection_apply_mem v) i
theorem kernelProjection_eq_self {v} (h : ∀ i, S i v = 0) : pj S v = v := Submodule.starProjection_eq_self_iff.2 (mem_kerS.2 h)
theorem proj_mul_proj₂ : pj S * pj S = pj S := ContinuousLinearMap.ext fun v => kernelProjection_eq_self (apply_kernelProjection v)
theorem star_proj₂ : star (pj S) = pj S := (isSelfAdjoint_starProjection _).star_eq
theorem norm_proj_le_one : ‖pj S‖ ≤ 1 := Submodule.starProjection_norm_le _
theorem commute_kernelProjection {B : E →L[ℂ] E} (h : ∀ v, (∀ i, S i v = 0) → ∀ i, S i (B v) = 0)
    (h' : ∀ v, (∀ i, S i v = 0) → ∀ i, S i (star B v) = 0) : Commute B (pj S) := by
  refine ContinuousLinearMap.ext fun y => (LocalHarmonicAnalysis.proj_comm _ B (fun x hx => mem_kerS.2 (h x (mem_kerS.1 hx)))
    (fun x hx => (Submodule.mem_orthogonal _ _).2 fun u hu => ?_) y).symm
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact (Submodule.mem_orthogonal _ _).1 hx _ (mem_kerS.2 (h' u (mem_kerS.1 hu)))
theorem commute_proj_of_commute_star {B : E →L[ℂ] E} (h : ∀ i, Commute B (S i)) (h' : ∀ i, Commute (star B) (S i)) :
    Commute B (pj S) :=
  have k : ∀ B : E →L[ℂ] E, (∀ i, Commute B (S i)) → ∀ v, (∀ i, S i v = 0) → ∀ i, S i (B v) = 0 :=
    fun B h v hv i => by
      rw [← ContinuousLinearMap.mul_apply, ← (h i).eq, ContinuousLinearMap.mul_apply, hv, map_zero]
  commute_kernelProjection (k _ h) (k _ h')
end

theorem pow_lim {B : E →L[ℂ] E} (hs : star B = B) (h : ∀ x, ‖B x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re) :
    (∀ r : ℕ, ‖(1 - B) ^ r‖ ≤ 1) ∧ ∀ v, Tendsto (fun r : ℕ => ((1 - B) ^ r) v) atTop (𝓝 (pj (fun _ : Unit => B) v)) := by
  have k : ∀ x, ‖(1 - B) x‖ ^ 2 + ‖B x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have := norm_sub_sq (𝕜 := ℂ) x (B x)
    have := h x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, RCLike.re_to_complex] at *
    linarith
  have n1 : ‖1 - B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact abs_le_of_sq_le_sq' (by nlinarith [k x, sq_nonneg ‖B x‖]) (norm_nonneg _) |>.2
  have nr : ∀ r : ℕ, ‖(1 - B) ^ r‖ ≤ 1 := fun r => by
    induction r with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ r ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg _) n1)
  refine ⟨nr, fun v => ?_⟩
  have t : ∀ u, Tendsto (fun r : ℕ => ((1 - B) ^ r) (B u)) atTop (𝓝 0) := fun u => by
    have s : ∀ m, ∑ r ∈ Finset.range m, ‖B (((1 - B) ^ r) u)‖ ^ 2 + ‖((1 - B) ^ m) u‖ ^ 2 ≤ ‖u‖ ^ 2 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have := k (((1 - B) ^ m) u)
        rw [Finset.sum_range_succ, pow_succ' (1 - B), ContinuousLinearMap.mul_apply]; linarith
    have := (summable_of_sum_range_le (fun r => sq_nonneg _) fun m =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (s m)).tendsto_atTop_zero
    have c : ∀ r : ℕ, ((1 - B) ^ r) (B u) = B (((1 - B) ^ r) u) := fun r =>
      congrArg (· u) (((Commute.one_left B).sub_left (Commute.refl B)).pow_left r).eq
    simp only [c]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using this.sqrt
  have cl : ∀ w ∈ B.range.topologicalClosure, Tendsto (fun r : ℕ => ((1 - B) ^ r) w) atTop (𝓝 0) := fun w hw => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨_, ⟨u, rfl⟩, e⟩ := Metric.mem_closure_iff.1 hw (ε / 2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 (t u) (ε / 2) (by positivity)] with r hr
    have := ((1 - B) ^ r).le_of_opNorm_le (nr r) (w - B u)
    have e' : ‖w - B u‖ < ε / 2 := by rwa [dist_eq_norm] at e
    rw [dist_zero_right] at hr ⊢
    rw [map_sub] at this
    linarith [norm_le_norm_sub_add (((1 - B) ^ r) w) (((1 - B) ^ r) (B u))]
  set p := pj (fun _ : Unit => B) v
  have hp : B p = 0 := apply_kernelProjection (S := fun _ : Unit => B) v ()
  have f : ∀ r : ℕ, ((1 - B) ^ r) p = p := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, ContinuousLinearMap.mul_apply]; simpa [hp] using ih
  have m : v - p ∈ B.range.topologicalClosure := by
    have := B.orthogonal_ker
    rw [← ContinuousLinearMap.star_eq_adjoint, hs] at this
    rw [← this, ← show kerS (fun _ : Unit => B) = B.ker by simp [kerS]]
    exact Submodule.sub_starProjection_mem_orthogonal v
  simpa only [map_sub, f, sub_add_cancel, zero_add] using (cl _ m).add_const p

theorem tendsto_proj_fin (S : ℕ → E →L[ℂ] E) (v : E) :
    Tendsto (fun m => pj (fun i : Fin m => S i) v) atTop (𝓝 (pj S v)) := by
  let U : ℕ → Submodule ℂ E := fun m => (kerS fun i : Fin m => S i)ᗮ
  have mono : Monotone U := fun a b h => Submodule.orthogonal_le fun x hx =>
    mem_kerS.2 fun i => mem_kerS.1 hx (i.castLE h)
  have e : (⨆ m, U m).topologicalClosure = (kerS S)ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
    congr 1; ext x
    simp only [U, Submodule.orthogonal_orthogonal, Submodule.mem_iInf, mem_kerS]
    exact ⟨fun h i => h (i + 1) (Fin.last i), fun h _ i => h i⟩
  have := Submodule.starProjection_tendsto_closure_iSup U mono v
  simp only [e, U, Submodule.starProjection_orthogonal_val] at this
  simpa [pj] using this.const_sub v

def weightedAdjointSquareSum (c : ℕ → ℝ) (S : ℕ → E →L[ℂ] E) (m : ℕ) : E →L[ℂ] E := ∑ i ∈ Finset.range m, (c i : ℂ) • (star (S i) * S i)
theorem tendsto_one_sub_bsum_pow_proj {c b : ℕ → ℝ} {S : ℕ → E →L[ℂ] E} (c0 : ∀ i, 0 < c i) (hb : ∀ i, ‖S i‖ ≤ b i) (m : ℕ)
    (h : ∑ i ∈ Finset.range m, c i * b i ^ 2 ≤ 1) : (∀ r : ℕ, ‖(1 - weightedAdjointSquareSum c S m) ^ r‖ ≤ 1) ∧
    ∀ v, Tendsto (fun r : ℕ => ((1 - weightedAdjointSquareSum c S m) ^ r) v) atTop (𝓝 (pj (fun i : Fin m => S i) v)) := by
  have q : ∀ x, (⟪x, weightedAdjointSquareSum c S m x⟫_ℂ).re = ∑ i ∈ Finset.range m, c i * ‖S i x‖ ^ 2 := fun x => by
    simp [weightedAdjointSquareSum, inner_sum, inner_smul_right, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← Complex.ofReal_pow]
  have e : kerS (fun _ : Unit => weightedAdjointSquareSum c S m) = kerS fun i : Fin m => S i := by
    ext x
    simp only [mem_kerS, forall_const]
    refine ⟨fun hx i => ?_, fun hx => ?_⟩
    · have := q x
      rw [hx, inner_zero_right, Complex.zero_re, eq_comm,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ => by have := c0 i; positivity] at this
      simpa [(c0 i).ne'] using this i (Finset.mem_range.2 i.2)
    · simp only [weightedAdjointSquareSum, ContinuousLinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i hi => by simp [hx ⟨i, Finset.mem_range.1 hi⟩]
  have := pow_lim (B := weightedAdjointSquareSum c S m) (by simp [weightedAdjointSquareSum, star_sum]) fun x => by
    have h1 : ‖weightedAdjointSquareSum c S m x‖ ≤ ∑ i ∈ Finset.range m, (√(c i) * b i) * (√(c i) * ‖S i x‖) := by
      simp only [weightedAdjointSquareSum, ContinuousLinearMap.sum_apply]
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (c0 i).le, ContinuousLinearMap.smul_apply, norm_smul,
        Complex.norm_of_nonneg (c0 i).le]
      exact mul_le_mul_of_nonneg_left ((star (S i)).le_of_opNorm_le (by rw [norm_star]; exact hb i) _) (c0 i).le
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun i => √(c i) * b i) fun i => √(c i) * ‖S i x‖
    simp only [mul_pow, Real.sq_sqrt (c0 _).le] at h2
    rw [q]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans (mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ => by have := c0 i; positivity) h))
  simpa only [pj, e] using this
end UnitaryTraceComparison.Spec
end
end
section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace UnitaryTraceComparison.FiniteTraceFormula
open Spec LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def Aop (t t' : ℕ → Module.End ℂ V) (ξ : ℕ → ℂ) (m : ℕ) : Module.End ℂ V :=
  1 - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖ξ i‖) ^ 2)⁻¹ • ((t' i - conj (ξ i) • 1) * (t i - ξ i • 1))
theorem fin_abs {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (ι : V →ₗ[ℂ] W)
    (inj : Function.Injective ι) (t t' : ℕ → Module.End ℂ V) (ξ : ℕ → ℂ)
    (adj : ∀ i x y, ⟪ι (t' i x), ι y⟫_ℂ = ⟪ι x, ι (t i y)⟫_ℂ) (nrm : ∀ i x, ‖ι (t i x)‖ ≤ ‖ι x‖)
    (e : Module.End ℂ V) {N : ℂ} (hN : N ≠ 0) (ee : e * e = e)
    (he : ∀ v, (∀ i, t i v = ξ i • v) → ∀ i, t i (e v) = ξ i • e v) :
    (∃ s : ℕ → ℂ, (∀ m, Tendsto (fun r => trace ℂ V (Aop t t' ξ m ^ r * N • e)) atTop (𝓝 (s m))) ∧
      Tendsto s atTop (𝓝 0)) ↔ ¬ ∃ v ≠ 0, e v = v ∧ ∀ i, t i v = ξ i • v := by
  letI : NormedAddCommGroup V := NormedAddCommGroup.induced V W ι inj
  letI : InnerProductSpace ℂ V := InnerProductSpace.induced ι
  have : FiniteDimensional ℂ V := Module.Finite.of_injective ι inj
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  let S : ℕ → V →L[ℂ] V := fun i => toContinuousLinearMap (t i - ξ i • 1)
  have Sa : ∀ i v, S i v = t i v - ξ i • v := fun _ _ => rfl
  have Ss : ∀ i v, star (S i) v = t' i v - conj (ξ i) • v := fun i v => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, Sa, inner_sub_right,
      inner_sub_left, inner_smul_left, inner_smul_right, Complex.conj_conj]
    exact congrArg (· - _) (adj i v y).symm
  let c : ℕ → ℝ := fun i => (2 ^ (i + 1) * (1 + ‖ξ i‖) ^ 2)⁻¹
  have A1 : ∀ m v, Aop t t' ξ m v = (1 - weightedAdjointSquareSum c S m) v := fun m v => by
    simp [Aop, weightedAdjointSquareSum, Ss, Sa, c, LinearMap.sum_apply]
  have Ar : ∀ m r v, (Aop t t' ξ m ^ r) v = ((1 - weightedAdjointSquareSum c S m) ^ r) v := fun m r => by
    induction r with
    | zero => exact fun _ => rfl
    | succ r ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, A1]; rfl
  have lim : ∀ m v, Tendsto (fun r : ℕ => ((1 - weightedAdjointSquareSum c S m) ^ r) v) atTop (𝓝 (pj (fun i : Fin m => S i) v)) :=
    fun m => (tendsto_one_sub_bsum_pow_proj (b := fun i => 1 + ‖ξ i‖) (fun i => by positivity) (fun i =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
        rw [Sa, add_mul, one_mul, ← norm_smul]
        exact (norm_sub_le _ _).trans (add_le_add_left (nrm i x) _)) m (by
      have : ∀ i, c i * (1 + ‖ξ i‖) ^ 2 = (1 / 2) / 2 ^ i := fun i => by
        have : 1 + ‖ξ i‖ ≠ 0 := by positivity
        simp only [c]; field_simp; ring
      simp only [this]
      exact (hasSum_geometric_two' 1).summable.sum_le_tsum _ (fun i _ => by positivity) |>.trans
        (tsum_geometric_two' 1).le)).2
  let b := stdOrthonormalBasis ℂ V
  have tr : ∀ {F : ℕ → Module.End ℂ V} {F' : Module.End ℂ V}, (∀ v, Tendsto (fun r => F r v) atTop (𝓝 (F' v))) →
      Tendsto (fun r => trace ℂ V (F r)) atTop (𝓝 (trace ℂ V F')) := fun h => by
    simp only [trace_eq_sum_inner _ b]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner (h _)
  let P : Module.End ℂ V := (pj S).toLinearMap
  have l1 : ∀ m, Tendsto (fun r => trace ℂ V (Aop t t' ξ m ^ r * N • e)) atTop
      (𝓝 (trace ℂ V ((pj fun i : Fin m => S i).toLinearMap * N • e))) := fun m => tr fun v => by
    simp only [Module.End.mul_apply, Ar]; exact lim m _
  have l2 : Tendsto (fun m => trace ℂ V ((pj fun i : Fin m => S i).toLinearMap * N • e)) atTop
      (𝓝 (trace ℂ V (P * N • e))) := tr fun v => tendsto_proj_fin S _
  have Pk : ∀ v i, t i (P v) = ξ i • P v := fun v i => sub_eq_zero.1 (apply_kernelProjection (S := S) v i)
  have Pf : ∀ v, (∀ i, t i v = ξ i • v) → P v = v := fun v h => kernelProjection_eq_self (S := S) fun i => sub_eq_zero.2 (h i)
  have PeP : P * (e * P) = e * P := LinearMap.ext fun v => Pf _ (he _ (Pk v))
  have PP : P * P = P := LinearMap.ext fun v => Pf _ (Pk v)
  have id : IsIdempotentElem (e * P) := by
    rw [IsIdempotentElem, mul_assoc, PeP, ← mul_assoc, ee]
  have t0 : trace ℂ V (P * N • e) = 0 ↔ e * P = 0 := by
    rw [mul_smul_comm, map_smul, trace_mul_comm, smul_eq_zero, or_iff_right hN]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    rw [(IsIdempotentElem.isProj_range _ id).trace, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at h
    exact range_eq_bot.1 h
  constructor
  · rintro ⟨s, h1, h2⟩ ⟨v, v0, a, b⟩
    obtain rfl : s = _ := funext fun m => tendsto_nhds_unique (h1 m) (l1 m)
    have := LinearMap.congr_fun (t0.1 (tendsto_nhds_unique l2 h2)) v
    rw [Module.End.mul_apply, Pf v b, a] at this
    exact v0 this
  · intro h
    refine ⟨_, l1, (t0.2 (LinearMap.ext fun v => ?_)) ▸ l2⟩
    by_contra h0
    exact h ⟨e (P v), h0, LinearMap.congr_fun ee _, he _ (Pk v)⟩
end UnitaryTraceComparison.FiniteTraceFormula
end
end
