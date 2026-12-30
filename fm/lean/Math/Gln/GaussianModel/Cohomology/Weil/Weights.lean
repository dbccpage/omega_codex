import Gln.GaussianModel.Cohomology.Weil.LefschetzStrings

namespace GaussianCohomology.Weil

open Module

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] {ω Φ : End ℝ V} {m : ℤ} {n d e : ℕ} {x y : V} {α : ℂ} {q r : ℝ}
  {B : LinearMap.BilinForm ℝ V}

noncomputable def quad (Φ : End ℝ V) (α : ℂ) : End ℝ V := Φ * Φ - (2 * α.re) • Φ + ‖α‖ ^ 2 • 1

theorem quad_apply (x : V) : quad Φ α x = Φ (Φ x) - (2 * α.re) • Φ x + ‖α‖ ^ 2 • x := rfl

def Eigen (Φ : End ℝ V) (α : ℂ) : Prop := ∃ x ≠ 0, quad Φ α x = 0

def EigenAt (ω Φ : End ℝ V) (m : ℤ) (α : ℂ) : Prop := ∃ x ∈ fil ω m, x ∉ fil ω (m + 1) ∧ quad Φ α x ∈ fil ω (m + 1)

theorem quad_mem {S : Submodule ℝ V} (h : ∀ x ∈ S, Φ x ∈ S) (α : ℂ) : ∀ x ∈ S, quad Φ α x ∈ S :=
  fun x hx => add_mem (sub_mem (h _ (h x hx)) (S.smul_mem _ (h x hx))) (S.smul_mem _ hx)

theorem quad_map {Φ' : End ℝ V'} {f : V →ₗ[ℝ] V'} (h : ∀ x, Φ' (f x) = q • f (Φ x)) (α : ℂ) (x : V) :
    quad Φ' (q * α) (f x) = q ^ 2 • f (quad Φ α x) := by
  simp [quad_apply, h, mul_pow]; module

theorem EigenAt.even (h : EigenAt ω Φ m α) (H : Hodge B ω d) : Even (d + m) :=
  let ⟨_, h, n, _⟩ := h; Int.not_odd_iff_even.1 fun o => n (H.parity o ▸ h)

theorem EigenAt.abs_le (h : EigenAt ω Φ m α) (nil : ω ^ (d + 1) = 0) : -d ≤ m ∧ m ≤ d := by
  obtain ⟨x, h, n, -⟩ := h
  constructor <;> by_contra! l
  · simp [fil_eq_top nil (m := m + 1) (by omega)] at n
  · simp_all [fil_eq_bot nil l]

structure IsSimilitudeModNilpotent (B : LinearMap.BilinForm ℝ V) (ω Φ : End ℝ V) (q r : ℝ) : Prop where
  q_pos : 0 < q
  r_pos : 0 < r
  map_omega (x : V) : Φ (ω x) = q • ω (Φ x)
  form : ∃ ν : End ℝ V, IsNilpotent ν ∧ Commute ν ω ∧ ∀ x y, B (Φ x) (Φ y) = r * B x y + B x (ν y)

namespace IsSimilitudeModNilpotent

variable (D : IsSimilitudeModNilpotent B ω Φ q r)
include D

theorem map_fil (m : ℤ) : ∀ x ∈ fil ω m, Φ x ∈ fil ω m := fun _ => map_mem_fil D.q_pos.ne' D.map_omega

theorem map_ker (h : (ω ^ n) x = 0) : (ω ^ n) (Φ x) = 0 := by simpa [map_pow_apply D.map_omega, D.q_pos.ne'] using congr(Φ $h)

theorem eigenAt_neg (h : EigenAt ω Φ n ((q ^ n : ℝ) * α)) : EigenAt ω Φ (-n) α := by
  obtain ⟨y, hy, ny, e⟩ := h
  obtain ⟨x, hx, rfl⟩ := lefschetz_surjective hy
  rw [quad_map (map_pow_apply D.map_omega n), Submodule.smul_mem_iff _ (by simp [D.q_pos.ne'])] at e
  exact ⟨x, hx, fun h => ny (pow_mem_of_mem h n (by omega)), lefschetz_injective e⟩

variable (H : Hodge B ω d)
include H

theorem similar (hx : (ω ^ (n + 1)) x = 0) (hy : (ω ^ (n + 1)) y = 0) : B (Φ x) ((ω ^ n) (Φ y)) = r / q ^ n * B x ((ω ^ n) y) := by
  obtain ⟨ν, ⟨N, nil⟩, c, h⟩ := D.form
  have adj (x y : V) : B (ν x) y = B x (ν y) := by linear_combination h x y - h y x + r * H.symm x y - H.symm (Φ x) (Φ y) + H.symm (ν x) y
  have ker (i : ℕ) : (ω ^ (n + 1)) ((ν ^ i) x) = 0 := by rw [← End.mul_apply, ← c.pow_pow, End.mul_apply, hx, map_zero]
  have key (i : ℕ) (e : (ν ^ (i + 1)) x ∈ fil ω (-n + 1)) : ν x ∈ fil ω (-n + 1) := by
    induction i with
    | zero => simpa using e
    | succ i ih =>
      refine ih ((H.definite (ker _)).1 ((H.orthogonal e (pow_mem_fil (m := n) (ker i) n (by omega)) (by omega)).symm.trans ?_).symm)
      rw [pow_succ' ν (i + 1), End.mul_apply, adj, ← End.mul_apply ν, c.pow_right, pow_succ' ν i]; rfl
  have := h x ((ω ^ n) y)
  rw [← adj, H.orthogonal (key N (by simp [pow_succ, nil])) (pow_mem_fil (m := n) hy n (by omega)) (by omega), map_pow_apply D.map_omega] at this
  rw [div_mul_eq_mul_div, eq_div_iff (pow_pos D.q_pos n).ne']
  simpa [mul_comm] using this

theorem first_members (ne : ‖α‖ ^ 2 ≠ r / q ^ n) (h₀ : (ω ^ (n + 1)) x = 0) (h : quad Φ α x ∈ fil ω (-n + 1)) : x ∈ fil ω (-n + 1) := by
  have h₁ := D.map_ker h₀
  have o {y : V} (hy : (ω ^ (n + 1)) y = 0) := H.orthogonal h (pow_mem_fil (m := n) hy n (by omega)) (by omega)
  have s (y : V) : B y ((ω ^ n) x) = B x ((ω ^ n) y) := by rw [H.symm, adjoint_pow H.adjoint]
  have e₀ := o h₀
  have e₁ := o h₁
  have e₂ := o (D.map_ker h₁)
  simp only [quad_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.similar H h₁ h₁, D.similar H h₀ h₀, D.similar H h₁ h₀, D.similar H h₀ h₁, s (Φ _)] at e₀ e₁ e₂
  have pos : 0 < r / q ^ n := div_pos D.r_pos (pow_pos D.q_pos n)
  have N : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  generalize r / q ^ n = c at *
  have ne' := sub_ne_zero.2 ne.symm
  have e₃ : (c + ‖α‖ ^ 2) * B x ((ω ^ n) x) = 2 * α.re * B x ((ω ^ n) (Φ x)) :=
    mul_left_cancel₀ ne' (by linear_combination e₂ - ‖α‖ ^ 2 * e₀)
  refine (H.definite h₀).1 (mul_left_cancel₀ (a := (c - ‖α‖ ^ 2) ^ 2 + 4 * c * α.im ^ 2) (by positivity) ?_)
  linear_combination (c + ‖α‖ ^ 2) * e₃ + 2 * α.re * e₁ - 4 * c * B x ((ω ^ n) x) * N

theorem norm_eq (h : EigenAt ω Φ m α) : ‖α‖ ^ 2 = r * q ^ m := by
  by_contra ne
  have := H.finite
  have q0 := D.q_pos.ne'
  let W := fil ω (m + 1)
  let T := W.mapQ W (quad Φ α) (quad_mem (D.map_fil _) α)
  have iff {S : Submodule ℝ V} (h : ∀ x ∈ S, Φ x ∈ S) : (∀ x ∈ S, quad Φ α x ∈ W → x ∈ W) ↔ S.map W.mkQ ≤ (S.map W.mkQ).map T := by
    refine .trans ?_ (LinearMap.injOn_iff_surjOn (f := T) (p := S.map W.mkQ) (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, quad_mem h α x hx, rfl⟩))
    rw [← LinearMap.disjoint_ker_iff_injOn, LinearMap.disjoint_ker]
    simp [T]
  obtain ⟨v, hv, nv, e⟩ := h
  refine nv ((iff (D.map_fil m)).2 (Submodule.map_le_iff_le_comap.2 (fil_le fun a b x l hx => ?_)) v hv e)
  obtain l | rfl := l.lt_or_eq
  · simp [(Submodule.Quotient.mk_eq_zero W).2 (pow_mem_fil hx a (by omega)), -Submodule.mem_map]
  have le : (LinearMap.ker (ω ^ (a + b + 1))).map (ω ^ a) ≤ fil ω (a - b) := Submodule.map_le_iff_le_comap.2 fun x h => pow_mem_fil h a (by omega)
  refine Submodule.map_mono (Submodule.map_mono le) ((iff ?_).1 ?_ ⟨_, ⟨x, hx, rfl⟩, rfl⟩) <;> rintro _ ⟨x, hx, rfl⟩
  · rw [map_pow_apply D.map_omega]
    exact Submodule.smul_mem _ _ ⟨_, D.map_ker hx, rfl⟩
  obtain ⟨β, rfl⟩ := mul_left_surjective₀ (show ((q ^ a : ℝ) : ℂ) ≠ 0 by simp [q0]) α
  rw [quad_map (map_pow_apply D.map_omega a), Submodule.smul_mem_iff _ (by simp [q0])]
  refine fun h => pow_mem_of_mem (D.first_members H (α := β) (fun e => ne ?_) hx (lefschetz_injective ?_)) a (by omega)
  · rw [norm_mul, mul_pow, e, Complex.norm_real, Real.norm_eq_abs, sq_abs, zpow_sub₀ q0, zpow_natCast, zpow_natCast, pow_add q]
    field_simp
  · simpa only [pow_pow, add_comm b] using pow_mem_of_mem (l := (a + b : ℕ) + 1) h b (by omega)

theorem eigen_iff : Eigen Φ α ↔ ∃ m, EigenAt ω Φ m α := by
  have := H.finite
  constructor
  · rintro ⟨x, x0, e⟩
    obtain ⟨m, h, g⟩ := Int.exists_greatest_of_bdd (P := fun m => x ∈ fil ω m)
      ⟨d, fun m h => not_lt.1 fun l => x0 (by simpa [fil_eq_bot H.nilpotent l] using h)⟩ ⟨-d, by simp [fil_eq_top H.nilpotent]⟩
    exact ⟨m, x, h, fun h => by linarith [g _ h], by simp [e]⟩
  · rintro ⟨m, x, -, nx, e⟩
    by_contra h
    have i : Function.Injective (quad Φ α) := (injective_iff_map_eq_zero _).2 fun x e => by_contra fun n => h ⟨x, n, e⟩
    obtain ⟨y, hy, e⟩ := (LinearMap.injOn_iff_surjOn (quad_mem (D.map_fil _) α)).1 i.injOn e
    exact nx (i e ▸ hy)

theorem le_norm (q1 : 1 ≤ q) (x0 : x ≠ 0) (e : quad Φ α x = 0) (h : ω x = 0) : r ≤ ‖α‖ ^ 2 := by
  replace h : x ∈ fil ω 0 := mem_fil (n := 1) h (by omega)
  obtain ⟨m, hm, g⟩ := Int.exists_greatest_of_bdd (P := fun m => x ∈ fil ω m)
    ⟨d, fun m h => not_lt.1 fun l => x0 (by simpa [fil_eq_bot H.nilpotent l] using h)⟩ ⟨0, h⟩
  rw [D.norm_eq H ⟨x, hm, fun h => by linarith [g _ h], by simp [e]⟩]
  exact le_mul_of_one_le_right D.r_pos.le (one_le_zpow₀ q1 (g 0 h))

theorem exists_eigen (q1 : 1 < q) {Φ' : End ℝ V'} (f : V →ₗ[ℝ] V') (c : ∀ x, Φ' (f x) = f (Φ x)) (ker : ∀ x, f x = 0 → ω x = 0) (h : Eigen Φ α) :
    ‖α‖ ^ 2 = r ∨ ∃ (n : ℕ) (β : ℂ), Eigen Φ' β ∧ α = (q ^ n : ℝ) * β := by
  have low {m α} (l : m < 0) (h : EigenAt ω Φ m α) : Eigen Φ' α := by
    obtain ⟨x, x0, e⟩ := (D.eigen_iff H).2 ⟨m, h⟩
    refine ⟨f x, fun z => (D.le_norm H q1.le x0 e (ker x z)).not_gt ?_, by
      simpa [e, f.map_zero] using quad_map (q := 1) (f := f) (Φ' := Φ') (Φ := Φ) (by simpa using c) α x⟩
    exact D.norm_eq H h ▸ mul_lt_of_lt_one_right D.r_pos (zpow_lt_one_of_neg₀ q1 l)
  obtain ⟨m, h⟩ := (D.eigen_iff H).1 h
  obtain l | rfl | l := lt_trichotomy m 0
  · exact .inr ⟨0, α, low l h, by simp⟩
  · simp [D.norm_eq H h]
  lift m to ℕ using l.le
  obtain ⟨β, rfl⟩ := mul_left_surjective₀ (show ((q ^ m : ℝ) : ℂ) ≠ 0 by simp [D.q_pos.ne']) α
  exact .inr ⟨m, β, low (by omega) (D.eigenAt_neg h), rfl⟩

theorem exists_weight (hr : r = q ^ e) (nil : ω ^ (e + 1) = 0) (h : Eigen Φ α) : ∃ j < 2 * e + 1, Even (d + e + j) ∧ ‖α‖ ^ 2 = q ^ j := by
  obtain ⟨m, h⟩ := (D.eigen_iff H).1 h
  have := h.abs_le nil
  obtain ⟨_, _⟩ := h.even H
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + m by omega)
  exact ⟨j, by omega, Nat.even_iff.2 (by omega), by rw [D.norm_eq H h, hr, ← zpow_natCast q j, ← hj, zpow_add₀ D.q_pos.ne', zpow_natCast]⟩

end IsSimilitudeModNilpotent

end GaussianCohomology.Weil
