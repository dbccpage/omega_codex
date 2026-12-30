import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticeParametrisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.NonEigenvectorsOpen

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def yP {h : ℕ} (v : Lat p (Fin h)) (i0 : Fin h) (n : ℕ) : Lat p (Fin h) →ₗ[ℤ_[p]] Lat p (Fin h) where
  toFun y := fun i => y i0 * v i + (p : ℤ_[p]) ^ n * (if i = i0 then 0 else y i)
  map_add' a b := by
    funext i; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c a := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def yR {h : ℕ} (v : Lat p (Fin h)) (i0 : Fin h) (n : ℕ) (ui : ℤ_[p]) (x : Lat p (Fin h)) :
    Lat p (Fin h) :=
  fun i => if i = i0 then x i0 * ui else dv p n (x i - x i0 * ui * v i)

lemma latticeParam_yP_apply {h : ℕ} (v : Lat p (Fin h)) (i0 : Fin h) (n : ℕ) (y : Lat p (Fin h)) (i : Fin h) :
    yP v i0 n y i = y i0 * v i + (p : ℤ_[p]) ^ n * (if i = i0 then 0 else y i) := rfl

lemma y_key {h : ℕ} {v : Lat p (Fin h)} {i0 : Fin h} {n : ℕ} {ui : ℤ_[p]} (hu : ui * v i0 = 1)
    (u : ℤ_[p]) (w : Lat p (Fin h)) (i : Fin h) :
    (u • v + (p : ℤ_[p]) ^ n • w) i - (u • v + (p : ℤ_[p]) ^ n • w) i0 * ui * v i =
      (p : ℤ_[p]) ^ n * (w i - w i0 * ui * v i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(u * v i)) * hu

variable (p) in
theorem lineLatticeParametrization_holds : LineLatticeParametrization p := by
  intro h L v n hn ⟨i0, hi0⟩
  obtain ⟨U, hU⟩ := PadicInt.isUnit_iff.mpr hi0
  obtain ⟨ui, hui⟩ : ∃ ui : ℤ_[p], ui = ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := ⟨_, rfl⟩
  have hu : ui * v i0 = 1 := by rw [hui, ← hU]; exact Units.inv_mul U
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  set P := yP v i0 n with hPdef
  set R := yR v i0 n ui with hRdef
  have hRx : ∀ (u : ℤ_[p]) (w : Lat p (Fin h)) (i : Fin h), i ≠ i0 →
      R (u • v + (p : ℤ_[p]) ^ n • w) i = w i - w i0 * ui * v i := by
    intro u w i hi
    simp only [hRdef, yR, if_neg hi]
    exact dv_eq_of_eq_pow_mul p (y_key hu u w i)
  have hPmem : ∀ y, P y ∈ LineAddPowLattice p v n := fun y =>
    ⟨y i0, fun i => if i = i0 then 0 else y i, by
      funext i; simp only [hPdef, latticeParam_yP_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
  have hRP : ∀ y, R (P y) = y := by
    intro y; funext i
    by_cases hi : i = i0
    · subst hi; simp only [hRdef, yR, if_true, hPdef, latticeParam_yP_apply]
      rw [mul_zero, add_zero, mul_assoc, mul_comm (v i), hu, mul_one]
    · simp only [hRdef, yR, if_neg hi]
      apply dv_eq_of_eq_pow_mul
      simp only [hPdef, latticeParam_yP_apply, if_neg hi, if_true, mul_zero, add_zero]
      linear_combination (-(y i0 * v i)) * hu
  have hPR : ∀ x ∈ LineAddPowLattice p v n, P (R x) = x := by
    rintro x ⟨u, w, rfl⟩
    funext i
    rw [hPdef, latticeParam_yP_apply]
    by_cases hi : i = i0
    · subst hi
      simp only [hRdef, yR, if_true, mul_zero, add_zero]
      rw [mul_assoc, hu, mul_one]
    · rw [if_neg hi, hRx u w i hi]
      simp only [hRdef, yR, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (u * v i) * hu
  have hRadd : ∀ x ∈ LineAddPowLattice p v n, ∀ x' ∈ LineAddPowLattice p v n, R (x + x') = R x + R x' := by
    rintro x ⟨u, w, rfl⟩ x' ⟨u', w', rfl⟩
    have e : u • v + (p : ℤ_[p]) ^ n • w + (u' • v + (p : ℤ_[p]) ^ n • w') =
        (u + u') • v + (p : ℤ_[p]) ^ n • (w + w') := by module
    rw [e]
    funext i
    by_cases hi : i = i0
    · subst hi; simp only [hRdef, yR, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [Pi.add_apply, hRx _ _ i hi, hRx _ _ i hi, hRx _ _ i hi, Pi.add_apply, Pi.add_apply]; ring
  have hRsmul : ∀ (c : ℤ_[p]), ∀ x ∈ LineAddPowLattice p v n, R (c • x) = c • R x := by
    rintro c x ⟨u, w, rfl⟩
    have e : c • (u • v + (p : ℤ_[p]) ^ n • w) = (c * u) • v + (p : ℤ_[p]) ^ n • (c • w) := by
      module
    rw [e]
    funext i
    by_cases hi : i = i0
    · subst hi; simp only [hRdef, yR, if_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [Pi.smul_apply, hRx _ _ i hi, hRx _ _ i hi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]; ring
  have hRcont : ContinuousOn R (LineAddPowLattice p v n) := by
    apply continuousOn_pi.mpr
    intro i
    by_cases hi : i = i0
    · subst hi
      simp only [hRdef, yR, if_true]
      exact ((continuous_apply i).mul continuous_const).continuousOn
    · simp only [hRdef, yR, if_neg hi]
      refine (continuousOn_dv p n).comp (Continuous.continuousOn (by fun_prop)) ?_
      rintro x ⟨u, w, rfl⟩
      show ‖(u • v + (p : ℤ_[p]) ^ n • w) i - (u • v + (p : ℤ_[p]) ^ n • w) i0 * ui * v i‖ ≤ _
      rw [y_key hu u w i, norm_mul, PadicInt.norm_p_pow]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  obtain ⟨q, hq⟩ := op_pow p L n
  set Ln := L + (p : ℤ_[p]) • Polynomial.aeval L q with hLn
  have hM : ∀ x, (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L ^ p ^ n) x = x + (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln x) := by
    intro x; rw [hq, AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
      smul_smul, ← pow_add]
  have hiff : ∀ x, x ∈ LineAddPowLattice p v n ↔ (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L ^ p ^ n) x ∈ LineAddPowLattice p v n := by
    intro x
    rw [hM]
    constructor
    · rintro ⟨u, w, rfl⟩
      exact ⟨u, w + (p : ℤ_[p]) ^ 2 • Ln (u • v + (p : ℤ_[p]) ^ n • w), by module⟩
    · rintro ⟨u, w, hw⟩
      refine ⟨u, w - (p : ℤ_[p]) ^ 2 • Ln x, ?_⟩
      calc x = (x + (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln x)) -
            (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln x) := by abel
        _ = _ := by rw [hw]; module
  have hMP : ∀ y, (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L ^ p ^ n) (P y) ∈ LineAddPowLattice p v n :=
    fun y => (hiff _).mp (hPmem y)
  let ΦY : Module.End ℤ_[p] (Lat p (Fin h)) :=
    { toFun := fun y => R ((AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L ^ p ^ n) (P y))
      map_add' := fun a b => by
        simp only [map_add]
        exact hRadd _ (hMP a) _ (hMP b)
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply]
        exact hRsmul c _ (hMP a) }
  have hΦ : ∀ y, ΦY y = R ((AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L ^ p ^ n) (P y)) := fun y => rfl
  refine ⟨P, R, ΦY, hPmem, hRP, hPR, hRadd, hRcont, hiff, fun y => by rw [hΦ, hPR _ (hMP y)],
    fun y i => ?_⟩
  have hd : (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln (P y)) ∈ LineAddPowLattice p v n :=
    ⟨0, (p : ℤ_[p]) ^ 2 • Ln (P y), by rw [zero_smul, zero_add]⟩
  have e : ΦY y - y = R ((p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln (P y))) := by
    rw [hΦ, hM, hRadd _ (hPmem y) _ hd, hRP]; abel
  have e2 := congrFun e i
  rw [Pi.sub_apply] at e2
  rw [e2]
  have hmem : (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln (P y)) =
      (0 : ℤ_[p]) • v + (p : ℤ_[p]) ^ n • ((p : ℤ_[p]) ^ 2 • Ln (P y)) := by rw [zero_smul, zero_add]
  have h2 : ∀ a : ℤ_[p], ‖(p : ℤ_[p]) ^ 2 * a‖ ≤ (p : ℝ) ^ (-2 : ℤ) := fun a => by
    rw [norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  by_cases hi : i = i0
  · subst hi
    simp only [hRdef, yR, if_true, Pi.smul_apply, smul_eq_mul]
    have : (p : ℤ_[p]) ^ n * ((p : ℤ_[p]) ^ 2 * Ln (P y) i) * ui =
        (p : ℤ_[p]) ^ 2 * ((p : ℤ_[p]) ^ n * Ln (P y) i * ui) := by ring
    rw [this]; exact h2 _
  · rw [hmem, hRx _ _ i hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    have : (p : ℤ_[p]) ^ 2 * Ln (P y) i - (p : ℤ_[p]) ^ 2 * Ln (P y) i0 * ui * v i =
        (p : ℤ_[p]) ^ 2 * (Ln (P y) i - Ln (P y) i0 * ui * v i) := by ring
    rw [this]; exact h2 _

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
