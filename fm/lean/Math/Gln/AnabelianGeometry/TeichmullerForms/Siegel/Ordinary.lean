import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Family
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Ordinary.ThetaSeries
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Relations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

namespace Ordinary

section complex
variable {ψ : ℚ_[p] → ℂ} {τ : Matrix n n ℂ}

theorem iterate_ascend_eq (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t))
    (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) (i : ℕ) :
    (ascend ψ)^[i] (κ • standardTheta ψ τ) =
      (κ * (p ^ Fintype.card n) ^ i) • standardTheta ψ (((p : ℂ) ^ 2) ^ i • τ) := by
  have (c : ℂ) (θ : (n ⊕ n → ℚ_[p]) → ℂ) (y) : ascend ψ (c • θ) y = c * ascend ψ θ y := by
    simp only [ascend, withChar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  induction i with
  | zero => simp
  | succ i ih =>
    ext y
    rw [Function.iterate_succ_apply', ih, this, ascend_standardTheta hψ (pow_smul_mem hτ (NeZero.ne p) i),
      smul_smul, ← pow_succ', Pi.smul_apply, smul_eq_mul]
    ring

theorem iterate_descend_zero (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t))
    (hτ : τ ∈ upperHalfSpace n) (κ : ℂ) (k : ℕ) :
    (descend ψ)^[k] (κ • standardTheta ψ τ) 0 = κ * thetaZero ((((p : ℂ) ^ k) ^ 2)⁻¹ • τ) := by
  have (θ : (n ⊕ n → ℚ_[p]) → ℂ) : descend ψ (κ • θ) = κ • descend ψ θ := by
    ext y
    simp only [descend, withChar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hp := NeZero.pos p
  induction k generalizing τ with
  | zero =>
    obtain ⟨ν, hν⟩ := hψ
    simp [standardTheta, thetaZero, hν, fract_eq (x := (0 : ℚ_[p])) (zero_mem _) (by simp)]
  | succ k ih =>
    have hτ' := real_smul_mem hτ (c := (p ^ 2)⁻¹) (by positivity)
    rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast] at hτ'
    rw [Function.iterate_succ_apply, this, descend_standardTheta hψ hτ, ih hτ', smul_smul]
    congr 3
    ring

end complex

variable {K : Type} [Field K] {ι : K →+* ℂ} {ψ : ℚ_[p] → K} {ϑ : (n ⊕ n → ℚ_[p]) → K}
  {v : AbsoluteValue K ℝ}

theorem exists_bound (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (hv : IsNonarchimedean v) : ∃ N, ∀ y, v (ϑ y) ≤ N := by
  have := ι.charZero
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  by_cases! h0 : ∀ z, ϑ z = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨z, hz⟩ := h0
  have hc : IsLocallyConstant ϑ := by
    obtain ⟨τ, u, -, -, κ, hκ⟩ := h
    refine .desc _ ι ?_ ι.injective
    rw [funext hκ]
    exact ((isLocallyConstant_theta τ).comp_continuous
      (continuous_const.matrix_mulVec continuous_id)).comp (κ * ·)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖z‖ (Nat.one_lt_cast.2 hp)
  obtain ⟨m, hm⟩ := (isCompact_closedBall 0 (p ^ (j + 2 * 1))).bddAbove_image (hc.comp v).continuous.continuousOn
  refine ⟨max 1 (m ^ p ^ (2 * 1) / v (ϑ z) / v p ^ (2 * 1 * Fintype.card n)), fun y =>
    le_max_iff.2 ((le_total _ _).imp_right fun hy => ?_)⟩
  refine (le_self_pow₀ hy (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (n := 2 * 1) (by simp) hp))).trans ?_
  rw [le_div_iff₀' (pow_pos (v.pos (NeZero.ne _)) _), le_div_iff₀ (v.pos hz)]
  exact h.pow_mul_le v hv (j := j) (fun w hw => hm ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩) y
    (hj.le.trans (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.le) j.le_succ))

theorem iterate_descend_le (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, (ι ∘ ψ) t = stdChar p ((ν : ℤ_[p]) * t))
    {r N : ℝ} (hr : 0 ≤ r) (hN : ∀ y, v (ϑ y) ≤ N)
    (h : ∀ l a b, ∃ y, v (withChar ψ ((descend ψ)^[3] ((descend ψ)^[l] ϑ)) a b) ≤ r * v ((descend ψ)^[l] ϑ y))
    (k : ℕ) : ∀ y, v ((descend ψ)^[3 * k] ϑ y) ≤ r ^ k * N := by
  obtain ⟨ν, hν⟩ := hψ
  have root (t) : IsOfFinOrder ((ι ∘ ψ) t) := by
    rw [hν]
    exact (Complex.isPrimitiveRoot_exp_rat _).isOfFinOrder (Rat.den_ne_zero _)
  have one (t) : v (ψ t) = 1 := (v.toMonoidHom.isOfFinOrder <|
    (ι.injective.isOfFinOrder_iff (f := ι.toMonoidHom)).1 (root t)).eq_one (v.nonneg _)
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    intro y
    obtain ⟨z, hz⟩ := h (3 * k) (-(y ∘ .inr)) (y ∘ .inl)
    rw [withChar, map_mul, one, one_mul, neg_neg, Sum.elim_comp_inl_inr, ← Function.iterate_add_apply,
      add_comm] at hz
    rw [pow_succ', mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (ih z) hr)

theorem exists_eq_heckeAverage (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, (ι ∘ ψ) t = stdChar p ((ν : ℤ_[p]) * t))
    (hv : IsNonarchimedean v) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) {κ : ℂ} (h : ι ∘ ϑ = κ • standardTheta (ι ∘ ψ) τ) (w k : ℕ) {N : ℝ}
    (hN : ∀ u, IsSimilitude 1 u → v ((descend ψ)^[k] (ϑ ∘ act u) 0) ≤ N) :
    ∃ a, ι a = κ ^ w * heckeAverage w ((p ^ k) ^ 2) τ ∧
      v a ≤ N ^ w / ((v p ^ k) ^ 2) ^ (Fintype.card n * Fintype.card n) := by
  choose u hu he using exists_standardTheta_add (n := n) hψ
  have key (M) : ι ((descend ψ)^[k] (ϑ ∘ act (u M)) 0) =
      κ * thetaZero ((((p : ℂ) ^ k) ^ 2)⁻¹ • (τ + (M + Mᵀ).map (↑))) := by
    rw [← iterate_descend_zero hψ (add_mem_upperHalfSpace hτ M), ← he, ← Pi.smul_comp, ← h]
    exact congrFun (comp_iterate_descend ι ψ _ k) 0
  refine ⟨(∑ m : n → n → Fin ((p ^ k) ^ 2), (descend ψ)^[k] (ϑ ∘ act (u (of fun i j => (m i j : ℕ)))) 0 ^ w) /
    ((p ^ k) ^ 2) ^ (Fintype.card n * Fintype.card n), ?_, ?_⟩
  · simp only [map_div₀, map_sum, map_pow, key, mul_pow, ← Finset.mul_sum, heckeAverage, map_natCast,
      Nat.cast_pow, mul_div_assoc]
  · simp only [map_div₀, map_pow]
    gcongr
    refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun m _ => ?_)
    rw [map_pow]
    exact pow_le_pow_left₀ (v.nonneg _) (hN _ (hu _)) w

theorem exists_sum_ne_one (ι : K →+* ℂ) {a : ℕ → ℕ → K} (ha : ∀ i, Tendsto (fun k => v (a i k)) atTop (𝓝 0))
    (s : Finset ℕ) (c : ℕ → ℂ) : ∃ k, ∑ i ∈ s, ι (a i k) * c i ≠ 1 := by
  let _ := ι.toAlgebra
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := ℂ))
  obtain ⟨k, hk⟩ := ((tendsto_finsetSum s fun i _ => (ha i).mul_const (v (f (c i)))).eventually_lt_const
    (u := 1) (by simp)).exists
  refine ⟨k, fun (h : ∑ i ∈ s, a i k • c i = 1) => hk.not_ge ?_⟩
  rw [← v.map_one, ← hf, ← h, map_sum]
  simpa using v.sum_le s fun i => f (a i k • c i)

end Ordinary

open Ordinary in
theorem IsThetaNull.exists_anticanonical_translate {K : Type} [Field K] {ι : K →+* ℂ} {ψ : ℚ_[p] → K}
    {ϑ : (n ⊕ n → ℚ_[p]) → K} (h : IsThetaNull (ι ∘ ψ) (ι ∘ ϑ)) (h0 : ϑ ≠ 0) (v : AbsoluteValue K ℝ)
    (hv : IsNonarchimedean v) {r : ℝ} (hr : r < 1) :
    ∃ (u u' : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (i l : ℕ) (a b : n → ℚ_[p]), IsSimilitude 1 u ∧ IsSimilitude 1 u' ∧
      letI ϑ' := (descend ψ)^[l] ((ascend ψ)^[i] (ϑ ∘ act u) ∘ act u')
      letI s := withChar ψ ((descend ψ)^[3] ϑ') a b
      s ≠ 0 ∧ ∀ y, r * v (ϑ' y) ≤ v s := by
  by_contra! H
  have := ι.charZero
  have hψ := h.choose_spec.choose_spec.marking.imp fun _ => And.right
  have hvp : 0 < v p := v.pos (NeZero.ne _)
  obtain ⟨ρ, hρ0, hρ, hρ1⟩ : ∃ ρ, 0 ≤ ρ ∧ r ≤ ρ ∧ ρ < 1 := ⟨max 0 r, by simp [hr]⟩
  obtain ⟨τ, hτ, κ, u, hu, he⟩ := h.exists_comp_act_eq
  have hκ : κ ≠ 0 := fun hκ => h0 <| funext fun y => by
    obtain ⟨z, rfl⟩ : ∃ z, act u z = y := mulVec_surjective_iff_isUnit.2 (hu.map PadicInt.Coe.ringHom).isUnit y
    simpa [hκ] using he z
  obtain ⟨w, hw⟩ := exists_pow_lt_of_lt_one (pow_pos hvp (6 * (Fintype.card n * Fintype.card n))) hρ1
  choose N hN using fun i => Ordinary.exists_bound (ι := ι) (ψ := ψ) (ϑ := (ascend ψ)^[i] (ϑ ∘ act u)) (by
    rw [comp_iterate_ascend]
    exact Set.MapsTo.iterate (s := {θ | IsThetaNull (ι ∘ ψ) θ}) (fun _ => IsThetaNull.ascend) i (h.comp_act hu)) hv
  have small (i k u') (hu' : IsSimilitude 1 u') :
      v ((descend ψ)^[3 * k] ((ascend ψ)^[i] (ϑ ∘ act u) ∘ act u') 0) ≤ ρ ^ k * N i := by
    refine Ordinary.iterate_descend_le (ϑ := _ ∘ act u') hψ hρ0 (fun y => hN i _) (fun l a b => ?_) k 0
    obtain hs | ⟨y, hy⟩ := or_iff_not_imp_left.2 (H u u' i l a b hu hu')
    · exact ⟨0, by rw [hs, map_zero]; positivity⟩
    · exact ⟨y, hy.le.trans (by gcongr)⟩
  have form (i) := iterate_ascend_eq hψ hτ κ i
  simp only [← show ι ∘ ϑ ∘ act u = κ • standardTheta (ι ∘ ψ) τ from funext he, ← comp_iterate_ascend] at form
  choose a ha hva using fun i k =>
    exists_eq_heckeAverage hψ hv (pow_smul_mem hτ (NeZero.ne p) i) (form i) w _ (small i k)
  have null (i) : Tendsto (fun k => v (a i k)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 hw)).mul_const (N i ^ w)
    rw [zero_mul] at this
    exact squeeze_zero (fun _ => v.nonneg _) (fun k => (hva i k).trans_eq (by ring)) this
  obtain ⟨s, c, hc⟩ := exists_sum_heckeAverage_eq_one w hτ (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_sum_ne_one ι null s fun i => c i / (κ * (p ^ Fintype.card n) ^ i) ^ w
  refine hk (.trans (Finset.sum_congr rfl fun i _ => ?_) (hc (3 * k)))
  have : (p : ℂ) ≠ 0 := NeZero.ne _
  rw [ha]
  field_simp

end MainClauses.AnabelianReciprocity.Forms.Siegel
