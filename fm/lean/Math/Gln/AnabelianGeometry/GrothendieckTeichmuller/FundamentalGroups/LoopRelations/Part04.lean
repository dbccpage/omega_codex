import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

def loopAuxiliaryValue (φ ω : ℂ → ℂ) (δ0 t κ : ℂ) : ℂ := ω t + (κ - 1) * (φ t + (t - δ0) * ω t) / (t - δ0)
def loopAuxiliaryCondition (φ ω : ℂ → ℂ) (z δ0 : ℂ) (Δ : Finset ℂ) (ε : ℝ) (t κ : ℂ) : Prop :=
  loopAuxiliaryValue φ ω δ0 t κ ≠ 0 ∧ ‖(t - z) * loopAuxiliaryValue φ ω δ0 t κ‖ < ε ∧ ∀ δ ∈ Δ, φ t + (t - δ) * loopAuxiliaryValue φ ω δ0 t κ ≠ 0

theorem eventually_ne_zero_and_loopAuxiliaryCondition (φ ω : ℂ → ℂ) (hφ : Continuous φ) (hω : Continuous ω) (z δ0 : ℂ) (Δ : Finset ℂ)
    (ε : ℝ) (hε : 0 < ε) (h0 : z - δ0 ≠ 0) (h1 : φ z ≠ 0) (h2 : ω z ≠ 0)
    (h3 : φ z + (z - δ0) * ω z ≠ 0) (h4 : ∀ δ ∈ Δ, δ ≠ δ0 ∧ z - δ ≠ 0 ∧ φ z + (z - δ) * ω z ≠ 0) :
    ∃ (L : ℂ) (l : Path 0 L), ∀ᶠ t in 𝓝 z, φ t + (t - δ0) * ω t ≠ 0 ∧ ∀ κ,
      (κ ∈ Complex.exp '' range l ∨ ‖κ‖ ≤ ‖Complex.exp L‖) → loopAuxiliaryCondition φ ω z δ0 Δ ε t κ := by
  have op : ∀ κ, loopAuxiliaryCondition φ ω z δ0 Δ ε z κ → ∀ᶠ w : ℂ × ℂ in 𝓝 (z, κ), loopAuxiliaryCondition φ ω z δ0 Δ ε w.1 w.2 := by
    intro κ h
    have c : ContinuousAt (fun w : ℂ × ℂ => loopAuxiliaryValue φ ω δ0 w.1 w.2) (z, κ) := by
      unfold loopAuxiliaryValue; fun_prop (disch := exact h0)
    refine (c.eventually_ne h.1).and (Eventually.and ?_ ((eventually_all_finset _).2 fun δ hδ => ?_))
    · exact ContinuousAt.eventually_lt (f := fun w : ℂ × ℂ => ‖(w.1 - z) * loopAuxiliaryValue φ ω δ0 w.1 w.2‖)
        (by fun_prop) continuousAt_const h.2.1
    · exact ContinuousAt.eventually_ne (g := fun w : ℂ × ℂ => φ w.1 + (w.1 - δ) * loopAuxiliaryValue φ ω δ0 w.1 w.2)
        (by fun_prop) (h.2.2 δ hδ)
  have inj : Function.Injective (loopAuxiliaryValue φ ω δ0 z) := fun a b e => by
    simpa [loopAuxiliaryValue, h0, h3] using e
  have fin : {κ | ¬ loopAuxiliaryCondition φ ω z δ0 Δ ε z κ}.Finite := by
    refine (((Δ.finite_toSet.image fun δ => -φ z / (z - δ)).insert 0).preimage inj.injOn).subset ?_
    intro κ hκ
    by_contra hn
    refine hκ ⟨fun e => hn (Or.inl e), by simpa using hε, fun δ hδ e => hn (Or.inr ⟨δ, hδ, ?_⟩)⟩
    have := (h4 δ hδ).2.1
    field_simp
    linear_combination -e
  have g0 : loopAuxiliaryCondition φ ω z δ0 Δ ε z 0 := by
    have e : loopAuxiliaryValue φ ω δ0 z 0 = -φ z / (z - δ0) := by unfold loopAuxiliaryValue; field_simp; ring
    refine ⟨by rw [e]; simp [h0, h1], by simpa using hε, fun δ hδ k => (h4 δ hδ).1 ?_⟩
    rw [e] at k
    field_simp at k
    have : φ z * (δ - δ0) = 0 := by linear_combination k
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h1)
  have g1 : loopAuxiliaryCondition φ ω z δ0 Δ ε z 1 := by
    have e : loopAuxiliaryValue φ ω δ0 z 1 = ω z := by simp [loopAuxiliaryValue]
    exact ⟨by rwa [e], by simpa using hε, fun δ hδ => by rw [e]; exact (h4 δ hδ).2.2⟩
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((Continuous.prodMk_right z).continuousAt.eventually (op 0 g0))
  have nr : ‖Complex.exp (Real.log r)‖ = r := by rw [Complex.norm_exp_ofReal, Real.exp_log hr]
  have pc := (Complex.countable_preimage_exp.2 fin.countable).isPathConnected_compl_of_one_lt_rank
    (by simp)
  obtain ⟨l, hl⟩ := pc.joinedIn 0 (by simpa using g1) (Real.log r)
    (by simpa using hb (x := Complex.exp (Real.log r)) (by simp only [mem_closedBall_zero_iff, nr, le_refl]))
  refine ⟨_, l, Eventually.and (ContinuousAt.eventually_ne (g := fun t => φ t + (t - δ0) * ω t)
    (by fun_prop) h3) ?_⟩
  have cK : IsCompact (Complex.exp '' range l ∪ Metric.closedBall 0 r) :=
    ((isCompact_range l.continuous).image Complex.continuous_exp).union (isCompact_closedBall _ _)
  refine (cK.eventually_forall_of_forall_eventually (P := loopAuxiliaryCondition φ ω z δ0 Δ ε) fun κ hκ => op κ ?_).mono
    fun t ht κ hκ => ht κ (hκ.imp_right fun k => by rwa [mem_closedBall_zero_iff, ← nr])
  rcases hκ with ⟨_, ⟨s, rfl⟩, rfl⟩ | k
  · simpa using hl s
  · exact hb k

theorem exists_eval_eq_sub_mul_and_eval_eq_derivative (p : ℂ[X]) (z : ℂ) (h : p.eval z = 0) : ∃ q : ℂ[X],
    (∀ t, p.eval t = (t - z) * q.eval t) ∧ q.eval z = p.derivative.eval z := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h
  exact ⟨q, by simp, by simp⟩

theorem eval2_ne_zero_of_natDegree_le_of_root {K : Type} [Field K] (ι : K →+* ℂ) {d : ℕ} {f : K[X]} (rt : SmallPolynomialsSplit) (h1 : 0 < d)
    (h3 : Irreducible f) (h4 : f.natDegree = d + 1)
    (h5 : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) {z : ℂ}
    (hz : f.eval₂ ι z = 0) (p : K[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ d) : p.eval₂ ι z ≠ 0 := fun e => by
  obtain ⟨x, -, rfl⟩ := (rt K ι d h5 p hp hd).2 z e
  rw [eval₂_hom, map_eq_zero] at hz
  have : f.natDegree = 1 := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root h3 hz)
  omega

theorem exists_factor_functions_ne_zero_at_root {K : Type} [Field K] (ι : K →+* ℂ) {d : ℕ} {f : K[X]} (rt : SmallPolynomialsSplit) (h1 : 0 < d)
    (h3 : Irreducible f) (h4 : f.natDegree = d + 1)
    (h5 : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) {z : ℂ}
    (hz : f.eval₂ ι z = 0) : ∃ φ ω : ℂ → ℂ, Continuous φ ∧ Continuous ω ∧
      (∀ t, f.eval₂ ι t = (t - z) * φ t ∧ z ^ d - t ^ d = (t - z) * ω t) ∧ φ z ≠ 0 ∧ ω z ≠ 0 ∧
      ∀ (δ : K) (h : K[X]), h.natDegree ≤ d → (X - C δ) * X ^ d - h = f →
        φ z + (z - ι δ) * ω z ≠ 0 := by
  have : CharZero K := ι.charZero
  have nz := eval2_ne_zero_of_natDegree_le_of_root ι rt h1 h3 h4 h5 hz
  obtain ⟨q, hq, hq'⟩ := exists_eval_eq_sub_mul_and_eval_eq_derivative (f.map ι) z (by rwa [eval_map])
  obtain ⟨w, hw, hw'⟩ := exists_eval_eq_sub_mul_and_eval_eq_derivative (C (z ^ d) - X ^ d) z (by simp)
  rw [derivative_map, eval_map] at hq'
  have hw2 : w.eval z = -(d * z ^ (d - 1)) := by
    rw [hw', derivative_sub, derivative_C]; simp [derivative_X_pow]
  have z0 : z ≠ 0 := by simpa using nz X X_ne_zero (by rw [natDegree_X]; omega)
  refine ⟨_, _, q.continuous, w.continuous, fun t => ⟨by rw [← hq, eval_map], by rw [← hw]; simp⟩,
    ?_, ?_, fun δ h hd e => ?_⟩
  · rw [hq']
    refine nz _ (fun e => ?_) ((natDegree_derivative_le _).trans (by omega))
    have := derivative_eq_zero.1 e
    omega
  · rw [hw2]; simp [z0, h1.ne']
  · have hl : h.derivative.natDegree < (X ^ d : K[X]).natDegree := by
      have := natDegree_derivative_le h
      rw [natDegree_X_pow]; omega
    have hn := natDegree_sub_eq_left_of_natDegree_lt hl
    rw [natDegree_X_pow] at hn
    have := nz (X ^ d - h.derivative) (fun k => by rw [k] at hn; simp at hn; omega) hn.le
    rw [hq', hw2, ← e]
    intro k
    apply this
    simp [derivative_X_pow, eval₂_pow] at k ⊢
    linear_combination k

end PadicSections.GrothendieckTeichmullerTheory.X
