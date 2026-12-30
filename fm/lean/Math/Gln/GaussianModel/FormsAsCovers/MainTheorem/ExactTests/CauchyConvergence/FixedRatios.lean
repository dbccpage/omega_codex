import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SmallConstantBounds

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology Finset FormsAsCovers.Infinity FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.Norm (Setup)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
open MvPolynomial (X)
variable {P : Type} [Divisors P] (F : Setup (whole P)) {v u Z : P → ℝ} {κ : TheoryConstantsCost} {a r : ℝ}

def frozenValuePairs (v : P → ℝ) : Submodule ℝ (Tests.Poly P × (Ultrafilter P → Tests.Poly P)) := .span ℝ {x | ∃ u ∈ (whole P).Div, ∃ Q ∈ F.polys,
  ((∃ C, ∀ p, |u p| ≤ C * v p) ∧ ∀ p, v p < F.z p → u p = 0) ∧ x = (X u * Q, fun U => limUnder U.1 (u / v) • Q)}

omit [Divisors P] in
theorem tendsto_ratio {C} (pv : 0 ≤ v) (le : ∀ p, |u p| ≤ C * v p) (U : Ultrafilter P) : Tendsto (u / v) U (𝓝 (limUnder U.1 (u / v))) :=
  tendsto_nhds_limUnder <| ((isCompact_closedBall (0 : ℝ) |C|).ultrafilter_le_nhds' (U.map (u / v)) (univ_mem' (f := U.1) fun p => mem_closedBall_zero_iff.2 <| by
    rw [Pi.div_apply, norm_div, Real.norm_of_nonneg (pv p)]
    exact div_le_of_le_mul₀ (pv p) (abs_nonneg C) ((le p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pv p))))).imp fun _ => And.right

variable {F} in
theorem slants_of_frozenValuePairs {x} (mem : x ∈ frozenValuePairs F v) (dv : v ∈ (whole P).Div) (dZ : Z ∈ (whole P).Div) (pv : 0 ≤ v) (le : v ≤ Z) (pr : 0 ≤ r) (low : ∀ p, v p ≤ r * F.z p) (pa : 0 < a)
    (h : ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < v p) → ‖F.cls (F.near F.z U) (x.2 U)‖ ≤ a) : ∀ᶠ T in F.theories, Fit κ T → Slope.IsBoundedBySlope T Z x.1 (3 * a) := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 mem
  choose u du Q mQ good eq using fun k => (g k).2
  choose C size using fun k => (good k).1
  simp only [eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, ← mul_smul_comm, smul_comm (c _)] at h ⊢
  have e k : v * (u k / v) = u k := funext fun p => mul_div_cancel_of_imp' fun z => by simpa [z] using size k p
  have : CountableInterFilter F.theories := inferInstanceAs (CountableInterFilter (_ ⊓ _))
  refine eventually_inf_principal (s := {T | Fit κ T}).1 ?_
  refine (Slope.slants_of_weak (𝓣 := F.theories ⊓ 𝓟 {T | Fit κ T}) (f := (u · / v)) (Q := fun k => c k • Q k) (inf_le_left.trans inf_le_left) (mem_inf_of_right (mem_principal_self _)) pa dv dZ pv le pr low
    (by simpa only [e]) (fun k => let ⟨A, b⟩ := bounded_of_mem (F.polys.smul_mem (mQ k) (c k)); ⟨A, b.2, (b.3.filter_mono inf_le_left).mono fun _ h _ _ t _ m => (h thick_top t).le m⟩)
    fun U on => ?_).mono (by simp only [e, imp_self, implies_true])
  have dz := F.dom.div
  have weak (t : Fin n → ℝ) (k : ‖F.cls (F.near F.z U) (∑ k, t k • c k • Q k)‖ ≤ a) : Steady.Weak a (F.theories ⊓ 𝓟 {T | Fit κ T}) U F.z F.z (∑ k, t k • c k • Q k) := fun ε p => by
    obtain ⟨S, ⟨E, d, le, sub⟩, bound⟩ := Setup.exists_of_norm (sum_mem fun k _ => F.polys.smul_mem (F.polys.smul_mem (mQ k) _) _) (lt_add_of_le_of_pos k p)
    exact ⟨E, d, le, ((bound.2 _ (Space.inf_div dz d) fun p q => ⟨min_le_left .., sub p (lt_min_iff.1 q).1 (lt_min_iff.1 q).1 (lt_min_iff.1 q).2⟩).filter_mono inf_le_left).mono
      fun T h c χ t => h c χ (t.mono fun _ on => Objects.LiesOn.mono on fun _ _ => min_le_left ..)⟩
  obtain off | far := U.em fun p => 2 * v p ≤ F.z p
  · exact ⟨0, weak _ (by simp [pa.le]), fun ε p => ⟨(2 : ℝ) • (F.z - v), by divisor, off.mono fun _ _ => by dsimp; linarith, fun y _ q k => by simp [(good k).2 y (by simpa using q), p.le]⟩⟩
  refine ⟨_, weak _ (h U on), fun ε p => ?_⟩
  obtain ⟨E, d, le, sub⟩ := eventually_all.2 fun k => letI w := u k - limUnder U.1 (u k / v) • v
    True.near_of (F := F) (U := U) (E := (4 / ε) • (ε • v - w ⊔ -w)) (by divisor) <| by
      filter_upwards [on, far, tendsto_ratio pv (size k) U (Metric.closedBall_mem_nhds _ (half_pos p))] with y pos far (near : |u k y / v y - _| ≤ _)
      rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm (v y)] at near
      show _ ≤ 4 / ε * (ε * v y - |u k y - _ * v y|)
      grw [near, (not_le.1 far).le]; apply le_of_eq; field_simp; ring
  refine ⟨E, d, le, fun y z q k => ?_⟩
  have near : |u k y - _ * v y| < ε * v y := sub_pos.1 (pos_of_mul_pos_right (sub y z z q k) (by positivity))
  have pos := pos_of_mul_pos_right ((abs_nonneg _).trans_lt near) p.le
  rw [Pi.div_apply, div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm (v y)]; exact near.le

end FormsAsCovers.Summit.Exact
