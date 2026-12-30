import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.BoundedInStrips

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace ZetaIntegralContinuation
variable {α : Place E → Fin r → ℂ} {T : Finset (Place E)}
  {β : Place E → Multiset ℂ} {g : Place E → ℂ → ℂ} {a : ℕ → Place E → ℂ} {φ : RealMat r r E → ℂ} {ξ : ℕ → Mat r r E}

theorem le_fold (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (c : Place E → ℂ) (ξ : Mat r r E) (s : ℂ) {m : Place E → ℝ}
    (hm : ∀ v f A, InClass α f → IsUniformlyBoundedBy f A → IsUniformlyBoundedBy (yl (β v) (truncatedLocalMatrixCharacter v ξ) (c v * placeNormNegPow v s) f) (m v * A)) {f : GA r E → ℂ} {A : ℝ} (hf : IsFormInClass α T f) (hA : IsUniformlyBoundedBy f A) :
    ∀ l : List (Place E), (∀ v ∈ l, v ∈ T) → IsUniformlyBoundedBy (fold β c ξ s l f) ((l.map m).prod * A)
  | [], _ => by simpa [fold] using hA
  | v :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact hm v _ _ (cl_fold hc hl c ξ s hf l fun w hw => h w (by simp [hw])).1 (le_fold hc hl c ξ s hm hf hA l fun w hw => h w (by simp [hw]))

theorem le_iteratedOperator (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (hφ : Bump φ) (s : ℂ) {t : ℝ} (ht : 0 ≤ t) {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i)
    (h : ∀ i < n, ∀ f A, IsFormInClass α T f → IsUniformlyBoundedBy f A → ∀ x, t * ‖partialZetaOperator β a φ ξ T i s f x‖ ≤ M i * A) (x : GA r E) (i : ℕ) :
    i ≤ n → ∀ f A, IsFormInClass α T f → IsUniformlyBoundedBy f A → t ^ i * ‖iteratedOperator β a φ ξ T s i f x‖ ≤ (∏ j ∈ Finset.range i, M j) * A := by
  induction i with
  | zero => intro _ f A _ hA; simpa [iteratedOperator] using hA x
  | succ i ih =>
    intro hi f A hf hA
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
    rcases ht.eq_or_lt with rfl | ht'
    · rw [pow_succ, mul_zero, zero_mul]
      exact mul_nonneg (Finset.prod_nonneg fun j _ => hM j) hA0
    · have := ih (by omega) _ (M i * A / t) (isFormInClass_partialZetaOperator (a := a) (ξ := ξ) hc hl hφ i s hf) fun y => by
        rw [le_div_iff₀' ht']; exact h i hi f A hf hA y
      rw [Finset.prod_range_succ, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left this ht).trans_eq ?_
      field_simp

theorem ops_eq (hc : St_class E) (hl : ∀ v, IsLocal v α (β v) (g v)) (hφ : Bump φ) (s w : ℂ) {e : ℕ → ℂ}
    (h : ∀ i < n, ∀ f, IsFormInClass α T f → act (ker (a i) φ w (ξ i)) f = e i • partialZetaOperator β a φ ξ T i s f) (i : ℕ) :
    i ≤ n → ∀ f, IsFormInClass α T f → ops a φ w ξ i f = (∏ j ∈ Finset.range i, e j) • iteratedOperator β a φ ξ T s i f := by
  induction i with
  | zero => intro _ f _; simp [ops, iteratedOperator]
  | succ i ih =>
    intro hi f hf
    rw [ops, h i hi f hf, ops_smul, ih (by omega) _ (isFormInClass_partialZetaOperator hc hl hφ i s hf), Finset.prod_range_succ, smul_smul, mul_comm]
    rfl

theorem ht_eq (hh : St_ht E) {ξ : Mat r r E} (h : ∀ v ∉ T, ∀ i j, ‖ev v (ξ i j)‖ ≤ 1) : ht ξ = htInf ξ * ∏ v ∈ T, htAt (ξ.map (ev v)) := by
  rw [ht, finprod_eq_prod_of_mulSupport_subset (s := T)]
  intro v hv
  by_contra h'
  exact hv ((hh.fin r ξ v).2.2 (h v h'))

theorem one_le_ht (hh : St_ht E) (ξ : Mat r r E) : 1 ≤ ht ξ := by
  have hS := eventually_int ξ
  rw [eventually_cofinite] at hS
  rw [ht_eq (T := hS.toFinset) hh fun v hv => by by_contra h; exact hv (hS.mem_toFinset.2 h)]
  exact one_le_mul_of_one_le_of_one_le (hh.inf r ξ).1 (Finset.one_le_prod₀ fun v _ => (hh.fin r ξ v).1)

theorem one_le_heights_of_height (hh : St_ht E) (ξ : ℕ → Mat r r E) (n : ℕ) : 1 ≤ hts ξ n := Finset.one_le_prod₀ fun i _ => one_le_ht hh _

theorem norm_placeNormNegPow (v : Place E) (s : ℂ) : ‖placeNormNegPow v s‖ = (pnorm v : ℝ) ^ (-s.re) := by
  rw [placeNormNegPow, Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans (one_lt_pnorm v))]; rfl

theorem exists_T (S : Finset (Place E)) (ξ : ℕ → Mat r r E) (n : ℕ) : ∃ T : Finset (Place E), T.Nonempty ∧
    ∀ v ∉ T, v ∉ S ∧ SelfDual (localAdditiveCharacter₂ 1 v) ∧ ∀ i < n, ∀ j l, ‖ev v (ξ i j l)‖ ≤ 1 := by
  have h : ∀ᶠ v in cofinite, v ∉ S ∧ SelfDual (localAdditiveCharacter₂ (1 : E) v) ∧ ∀ i ∈ Finset.range n, ∀ j l, ‖ev v (ξ i j l)‖ ≤ 1 :=
    S.eventually_cofinite_notMem.and ((eventually_selfDual one_ne_zero).and ((eventually_all_finset _).2 fun i _ => eventually_int _))
  rw [eventually_cofinite] at h
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (RingOfIntegers E)
  let v₀ : Place E := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField E)⟩
  refine ⟨insert v₀ h.toFinset, Finset.insert_nonempty _ _, fun v hv => ?_⟩
  by_contra h'
  exact hv (Finset.mem_insert_of_mem (h.mem_toFinset.2 (by simpa only [Set.mem_setOf_eq, Finset.mem_range] using h')))
end ZetaIntegralContinuation

open ZetaIntegralContinuation in
theorem s_cont (hht : St_ht E) (hh : St_haar E) (hc : St_class E) (hfin : St_fin E) (heu : St_euler E) (hinf : St_inf E) : St_cont E := by
  intro a ha n hn θ hθ r hr 𝒜 hyp φ hφ
  obtain ⟨B, hB⟩ := hinf r hr
  obtain ⟨σ, hσ⟩ := heu r hr
  refine ⟨max B ((r + 1) / 2), ?_⟩
  filter_upwards [hyp, hB φ θ hφ, eventually_ge_atTop (r + 3)] with k ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ hk
  obtain ⟨c, C₃, hc1, hc3, h₃⟩ := hfin r hr (θ * k)
  have hC₃ : 0 ≤ C₃ := zero_le_one.trans (by simpa using hc3 ∅)
  refine ⟨|C₁| * (|C₂| * C₃) ^ n, fun ξ α hα f x hf hf1 => ?_⟩
  have hQ := one_le_heights_of_height hht ξ n
  by_cases hf0 : f = 0
  · refine ⟨0, ⟨differentiable_const _, fun A => ⟨0, 0, fun s _ => by simp⟩⟩, ⟨0, fun s _ => ?_⟩, fun s _ => ?_⟩
    · have := ops_smul (a := a) (φ := φ) (ξ := ξ) (s + (r - 1) / 2) 0 n f
      rw [zero_smul, zero_smul] at this
      beta_reduce; rw [hf0, this]; rfl
    · rw [Pi.zero_apply, norm_zero]; positivity
  obtain ⟨β, g, hl, Λ, L, hΛ, hL, ⟨σ', hσ'⟩, hgr⟩ := h₁ α hα f hf hf0
  obtain ⟨S, hS⟩ := hf.1
  obtain ⟨T, hT0, hT⟩ := exists_T S ξ n
  have hcl : IsFormInClass α T f := ⟨hf, hS.1, fun p hp => hS.2 p (hT p hp).1⟩
  have ht := tame_iteratedOperator (a := a) (ξ := ξ) hh hc hl hφ n (fun _ => f) (fun _ => hcl) ⟨fun _ => differentiable_const _, fun _ => ⟨1, fun _ _ => hf1⟩⟩
  refine ⟨fun s => Λ s * iteratedOperator β a φ ξ T s n f x, ⟨hΛ.1.mul (ht.1 x), fun A => ?_⟩, ⟨max σ σ', fun s hs => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨C, ρ, hC⟩ := hΛ.2 A
    obtain ⟨D, hD⟩ := ht.2 A
    refine ⟨C * D, ρ, fun s hs => ?_⟩
    rw [norm_mul, mul_right_comm]
    exact mul_le_mul (hC s hs) (hD s hs x) (norm_nonneg _) ((norm_nonneg _).trans (hC s hs))
  · show Λ s * _ = _
    rw [hσ' s ((le_max_right _ _).trans_lt hs), ops_eq (n := n) (e := fun i => eulerTw (a i) β s) hc hl hφ s _ ?_ n le_rfl f hcl]
    · rfl
    intro i hi f hf
    refine Eq.trans ?_ (hσ α β g T f (archMatrixCharacterTwist φ (ξ i)) (fun v => truncatedLocalMatrixCharacter v (ξ i)) (a i) s (fun v => ⟨hl v, step_truncatedLocalMatrixCharacter _ _, ha i v⟩) hf.1 hf.2
      (bump_archMatrixCharacter hφ _) (fun v hv => truncatedLocalMatrixCharacter_zero ((hT v hv).2.2 i hi)) (.inr fun v y hy => ?_) ((le_max_left _ _).trans_lt hs))
    · congr 1
      funext y
      rw [ker, ker_eq]
    · by_contra h'
      exact hy (if_neg h')
  · obtain ⟨s', hs', hΛs⟩ := hgr s hs
    have hk' : (r : ℝ) + 3 ≤ k := by exact_mod_cast hk
    have hu : -s'.re ∈ Set.Icc ((r : ℝ) + 2) (θ * k) := ⟨by linarith [hs'.2.1], by linarith [hs'.1]⟩
    set z := θ * k + max B ((r + 1) / 2) with hz
    have key := le_iteratedOperator (a := a) (ξ := ξ) (T := T) (n := n) hc hl hφ s (norm_nonneg (L s')) (M := fun i => |C₂| * C₃ * Arcs.ht (ξ i) ^ z)
      (fun i => by have := one_le_ht hht (ξ i); positivity) ?_ x n le_rfl f 1 hcl hf1
    · rw [mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Real.finset_prod_rpow _ _ fun i _ => zero_le_one.trans (one_le_ht hht _)] at key
      show ‖Λ s * _‖ ≤ _
      rw [norm_mul, mul_assoc]
      refine (mul_le_mul_of_nonneg_right (hΛs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left key (abs_nonneg _)
    intro i hi f A hf hA y
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 1)
    have hX : ∀ v, ‖a i v * placeNormNegPow v s‖ ≤ ‖placeNormNegPow v s'‖ := fun v => by
      rw [norm_mul, norm_placeNormNegPow, norm_placeNormNegPow]
      have h1 : (1 : ℝ) ≤ pnorm v := by exact_mod_cast (one_lt_pnorm v).le
      exact (mul_le_of_le_one_left (by positivity) (ha i v)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs'.2.1]))
    have h4 := le_fold hc hl (a i) (ξ i) s (fun v f A hf hA => (h₃ v α (β v) (g v) s' (hl v) hu).2 (ξ i) _ f A (hX v) hf hA) hf hA T.toList (by simp)
    have hcf := cl_fold hc hl (a i) (ξ i) s hf T.toList (by simp)
    have h5 := h₂ α β g L T _ _ (ξ i) s s' hl hL hcf.1 hcf.2 h4 hT0 (fun v hv => (hT v hv).2.1) hs hs' y
    rw [Finset.prod_map_toList, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_prod,
      Real.finset_prod_rpow _ _ fun v _ => zero_le_one.trans (hht.fin r _ v).1] at h5
    have hG : 0 < ∏ v ∈ T, ‖g v (placeNormNegPow v s')‖ := Finset.prod_pos fun v _ => norm_pos_iff.2 (h₃ v α (β v) (g v) s' (hl v) hu).1
    have hP : 1 ≤ ∏ v ∈ T, htAt ((ξ i).map (ev v)) := Finset.one_le_prod₀ fun v _ => (hht.fin r _ v).1
    have hI := (hht.inf r (ξ i)).1
    have hc0 : 0 ≤ ∏ v ∈ T, c v := Finset.prod_nonneg fun v _ => zero_le_one.trans (hc1 v)
    refine le_of_mul_le_mul_left ?_ hG
    rw [ht_eq (T := T) hht fun v hv => (hT v hv).2.2 i hi, Real.mul_rpow (by linarith) (by linarith)]
    refine (le_of_eq (by rw [partialZetaOperator]; ring)).trans (h5.trans ?_)
    have e1 := Real.rpow_le_rpow_of_exponent_le hI (show B - s'.re ≤ z by linarith [le_max_left B ((r + 1) / 2), hu.2])
    have e2 := Real.rpow_le_rpow_of_exponent_le hP (show (r + 1) / 2 - s'.re ≤ z by linarith [le_max_right B ((r + 1) / 2), hu.2])
    calc _ ≤ |C₂| * htInf (ξ i) ^ z * (C₃ * (∏ v ∈ T, ‖g v (placeNormNegPow v s')‖) * (∏ v ∈ T, htAt ((ξ i).map (ev v))) ^ z * A) := by
          gcongr
          · exact le_abs_self _
          · exact hc3 T
      _ = _ := by ring

end GeneralLinearForms.Arcs
