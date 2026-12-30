import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Pi.Interval

namespace Grand.Label
open Set Bornology

theorem exists_nets {P X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {g : P → X} {S : Set P}
    (hS : IsBounded (g '' S)) (Λ : ℝ) : ∃ (Γ : Type) (_ : Fintype Γ), ∀ δ > 0, ∃ A : Γ → Finset P, (∀ γ, ∀ a ∈ A γ, a ∈ S) ∧
      (∀ γ, ∀ a ∈ A γ, ∀ b ∈ A γ, a ≠ b → Λ * δ ≤ dist (g a) (g b)) ∧ ∀ p ∈ S, ∃ γ, ∃ a ∈ A γ, dist (g p) (g a) ≤ δ := by
  classical
  let e := (Module.finBasis ℝ X).equivFunL
  obtain ⟨k, hk, up⟩ := e.toContinuousLinearMap.bound
  obtain ⟨l, hl, down⟩ := e.symm.toContinuousLinearMap.bound
  obtain ⟨m, hm⟩ := exists_nat_ge (l * k * Λ)
  refine ⟨Fin (Module.finrank ℝ X) → ZMod (m + 1), inferInstance, fun δ hδ => ?_⟩
  let f (x : X) (i) : ℝ := l / δ * e x i
  have fs (x y i) : f x i - f y i = f (x - y) i := by simp only [f, map_sub, Pi.sub_apply, mul_sub]
  have fa (x i) : |f x i| = l / δ * ‖e x i‖ := by rw [abs_mul, abs_of_pos (div_pos hl hδ)]; rfl
  have fb (x i) : |f x i| ≤ l / δ * (k * ‖x‖) := by rw [fa]; gcongr; exact (norm_le_pi_norm _ i).trans (up x)
  let cell (p : P) (i) : ℤ := ⌊f (g p) i⌋
  obtain ⟨T, sub, bij⟩ := exists_subset_bijOn S cell
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  have fin : T.Finite := by
    refine .of_finite_image ((finite_Icc (fun _ => ⌊-(l / δ * (k * R))⌋) fun _ => ⌊l / δ * (k * R)⌋).subset ?_) bij.injOn
    rintro _ ⟨p, hp, rfl⟩
    have this (i) : |f (g p) i| ≤ l / δ * (k * R) := (fb _ i).trans (by gcongr; exact hR _ ⟨p, sub hp, rfl⟩)
    exact ⟨fun i => Int.floor_mono (abs_le.1 (this i)).1, fun i => Int.floor_mono (abs_le.1 (this i)).2⟩
  refine ⟨fun γ => fin.toFinset.filter fun p => ∀ i, cell p i = γ i, fun γ a ha => sub (by simp_all), fun γ a ha b hb ne => ?_, fun p hp => ?_⟩
  · simp only [Finset.mem_filter, Finite.mem_toFinset] at ha hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (bij.injOn.ne ha.1 hb.1 ne)
    have h₁ := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ((hb.2 i).trans (ha.2 i).symm)))
    have h₂ : (m : ℝ) + 1 ≤ |(⌊f (g a) i⌋ : ℝ) - ⌊f (g b) i⌋| := by exact_mod_cast h₁
    have h₃ : (m : ℝ) ≤ |f (g a) i - f (g b) i| := by
      rw [le_abs] at h₂ ⊢
      refine h₂.imp (fun h => ?_) fun h => ?_ <;>
        linarith [Int.floor_le (f (g a) i), Int.floor_le (f (g b) i), Int.lt_floor_add_one (f (g a) i), Int.lt_floor_add_one (f (g b) i)]
    rw [fs] at h₃
    have h₄ := hm.trans (h₃.trans (fb _ i))
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ, ← dist_eq_norm] at h₄
    exact le_of_mul_le_mul_left (by linarith) (mul_pos hl hk)
  · obtain ⟨a, ha, eq⟩ := bij.surjOn ⟨p, hp, rfl⟩
    refine ⟨fun i => cell a i, a, by simp [ha], ?_⟩
    have : ‖e (g p - g a)‖ ≤ δ / l := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun eq i).symm).le
      rwa [fs, fa, div_mul_eq_mul_div, div_le_one hδ, ← le_div_iff₀' hl] at this
    rw [dist_eq_norm, ← e.symm_apply_apply (g p - g a)]
    exact (down _).trans ((le_div_iff₀' hl).1 this)

end Grand.Label
