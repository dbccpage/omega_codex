import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.Endomorphisms

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem continuous_mulAut_pow₄ (φ : MulAut F) (hφ : Continuous φ) (n : ℕ) : Continuous (φ ^ n : MulAut F) := by
  induction n with
  | zero =>
    show Continuous fun x => (φ ^ 0 : MulAut F) x
    simp only [pow_zero, MulAut.one_apply]
    exact continuous_id
  | succ n ih =>
    show Continuous fun x => (φ ^ (n + 1) : MulAut F) x
    simp only [pow_succ, MulAut.mul_apply]
    exact ih.comp hφ

theorem keeps_mulAut_pow₂ (T : MulAut F) (V : Subgroup F) (h : Keeps T V) (n : ℕ) :
    Keeps (T ^ n : MulAut F) V := by
  induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [pow_succ, MulAut.mul_apply, ih, h]

theorem triv_mulAut_pow (T : MulAut F) (N : Subgroup F) (h : Triv T N) (n : ℕ) :
    Triv (T ^ n : MulAut F) N := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have h' := N.mul_mem (ih x) (h ((T ^ n : MulAut F) x))
    rw [pow_succ', MulAut.mul_apply]
    simpa [mul_assoc] using h'

theorem triv_pow_prime_pow_add (φ : MulAut F) (N : Subgroup F) (j k : ℕ)
    (h : Triv (φ ^ p ^ j : MulAut F) N) : Triv (φ ^ p ^ (j + k) : MulAut F) N := by
  rw [pow_add, pow_mul]
  exact triv_mulAut_pow _ N h _

theorem funLeft_mulAut_pow (T : MulAut F) (n : ℕ) :
    (LinearMap.funLeft ℤ_[p] ℤ_[p] (T ^ n : MulAut F) : Module.End ℤ_[p] (F → ℤ_[p])) =
      (LinearMap.funLeft ℤ_[p] ℤ_[p] T : Module.End ℤ_[p] (F → ℤ_[p])) ^ n := by
  induction n with
  | zero =>
    refine LinearMap.ext fun lam => funext fun x => ?_
    simp only [pow_zero]
    rfl
  | succ n ih =>
    refine LinearMap.ext fun lam => funext fun x => ?_
    rw [pow_succ' T n, pow_succ (LinearMap.funLeft ℤ_[p] ℤ_[p] T : Module.End ℤ_[p] (F → ℤ_[p])) n,
      Module.End.mul_apply, ← ih]
    rfl

theorem weightEnd_isHom_add (V : Subgroup F) (l l' : F → ℤ_[p]) (h : IsHom p V l) (h' : IsHom p V l') :
    IsHom p V (l + l') :=
  ⟨h.1.add h'.1, fun x hx y hy => by
    simp only [Pi.add_apply, h.2 x hx y hy, h'.2 x hx y hy]; ring⟩

theorem weightEnd_isHom_smul (V : Subgroup F) (a : ℤ_[p]) (l : F → ℤ_[p]) (h : IsHom p V l) :
    IsHom p V (a • l) :=
  ⟨continuousOn_const.mul h.1, fun x hx y hy => by
    simp only [Pi.smul_apply, smul_eq_mul, h.2 x hx y hy]; ring⟩

theorem isHom_funLeft (T : MulAut F) (hT : Continuous T) (V : Subgroup F) (hV : Keeps T V)
    (l : F → ℤ_[p]) (h : IsHom p V l) :
    IsHom p V (LinearMap.funLeft ℤ_[p] ℤ_[p] T l) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · exact h.1.comp hT.continuousOn (fun x hx => (hV x).2 hx)
  · show l (T (x * y)) = l (T x) + l (T y)
    rw [map_mul]
    exact h.2 _ ((hV x).2 hx) _ ((hV y).2 hy)

theorem weightEnd_isHom_aeval (T : MulAut F) (hT : Continuous T) (V : Subgroup F) (hV : Keeps T V)
    (R : ℤ_[p][X]) : ∀ l : F → ℤ_[p], IsHom p V l →
      IsHom p V ((aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] T :
        Module.End ℤ_[p] (F → ℤ_[p]))) R l) := by
  refine Polynomial.induction_on R ?_ ?_ ?_
  · intro a l h
    rw [aeval_C, Module.algebraMap_end_apply]
    exact weightEnd_isHom_smul p V a l h
  · intro f g hf hg l h
    rw [map_add, LinearMap.add_apply]
    exact weightEnd_isHom_add p V _ _ (hf l h) (hg l h)
  · intro n a ih l h
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]
    exact ih _ (isHom_funLeft p T hT V hV l h)

end Group

theorem isExp_map_zero (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) : E 0 = 1 := by
  have h0 : E 0 ≠ 0 := by
    intro h
    have hu := hE.2.2.1 0
    simp only [U2, Set.mem_ofPred_eq, h, zero_sub, norm_neg, norm_one] at hu
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := zpow_lt_one_of_neg₀ hp (show (-2 : ℤ) < 0 by norm_num)
    linarith
  have h := hE.2.1 0 0
  rw [add_zero] at h
  exact (mul_left_cancel₀ h0 (h.symm.trans (mul_one (E 0)).symm))

theorem isExp_map_natCast_mul (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (n : ℕ) (t : ℤ_[p]) :
    E (n * t) = E t ^ n := by
  induction n with
  | zero => simp [isExp_map_zero p E hE]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hE.2.1, ih, pow_succ]

theorem kills_level_succ {F : Type} [Group F] [TopologicalSpace F] (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (V : Subgroup F) (j : ℕ)
    (W : Finset ℤ_[p]) (hK : Kills p φ E V j W) : Kills p φ E V (j + 1) W := by
  obtain ⟨hKe, hK⟩ := hK
  have hTp : (φ ^ p ^ (j + 1) : MulAut F) = (φ ^ p ^ j) ^ p := by rw [pow_succ, pow_mul]
  have hTc : Continuous (φ ^ p ^ j : MulAut F) := continuous_mulAut_pow₄ φ hφ _
  refine ⟨by rw [hTp]; exact keeps_mulAut_pow₂ _ V hKe p, ?_⟩
  intro lam hlam x hx
  rw [hTp, funLeft_mulAut_pow]
  have hdvd : (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ j * w)))) ∣
      (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (j + 1) * w)))).comp (X ^ p) := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun w _ => ?_
    have hEw : E ((p : ℤ_[p]) ^ (j + 1) * w) = E ((p : ℤ_[p]) ^ j * w) ^ p := by
      rw [← isExp_map_natCast_mul p E hE p]; congr 1; ring
    rw [sub_comp, X_comp, C_comp, hEw, C_pow]
    exact sub_dvd_pow_sub_pow X (C _) p
  obtain ⟨R, hR⟩ := hdvd
  have hc : aeval ((LinearMap.funLeft ℤ_[p] ℤ_[p] (φ ^ p ^ j : MulAut F) :
        Module.End ℤ_[p] (F → ℤ_[p])) ^ p)
        (∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (j + 1) * w)))) =
      aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (φ ^ p ^ j : MulAut F) :
        Module.End ℤ_[p] (F → ℤ_[p]))
        ((∏ w ∈ W, (X - C (E ((p : ℤ_[p]) ^ (j + 1) * w)))).comp (X ^ p)) := by
    rw [aeval_comp, aeval_X_pow]
  rw [hc, hR, map_mul, Module.End.mul_apply]
  exact hK _ (weightEnd_isHom_aeval p _ hTc V hKe R lam hlam) x hx

theorem kills_level_add {F : Type} [Group F] [TopologicalSpace F] (φ : MulAut F)
    (hφ : Continuous φ) (E : ℤ_[p] → ℤ_[p]) (hE : IsExp p E) (V : Subgroup F) (j : ℕ)
    (W : Finset ℤ_[p]) (hK : Kills p φ E V j W) (k : ℕ) : Kills p φ E V (j + k) W := by
  induction k with
  | zero => exact hK
  | succ k ih => exact kills_level_succ p φ hφ E hE V (j + k) W ih

end
end AbsoluteGrothendieck.SecondMomentModules
