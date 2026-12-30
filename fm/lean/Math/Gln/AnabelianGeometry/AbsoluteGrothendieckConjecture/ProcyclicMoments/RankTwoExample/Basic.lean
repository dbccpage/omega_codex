import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DiagonalMaps

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

abbrev MultiplicativePadicPlane (p : ℕ) [Fact p.Prime] := Multiplicative (AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))

def plQ : AbsoluteGrothendieck.SecondMomentDistributions.Dist p (MultiplicativePadicPlane p) := (haarDistribution : AbsoluteGrothendieck.SecondMomentDistributions.Dist p (AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)))

theorem plane_distribution_apply (f : LocallyConstant (MultiplicativePadicPlane p) ℂ_[p]) :
    plQ f = haarDistribution (p := p) (ι := Fin 2) f := rfl

theorem Pn_le_Pn_of_ge {a b : ℕ} (h : b ≤ a) : InvPrimePow₂ p a ≤ InvPrimePow₂ p b :=
  zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

theorem Pn_pos_rankTwo (n : ℕ) : 0 < InvPrimePow₂ p n := zpow_pos (by exact_mod_cast hp.out.pos) _

theorem exists_ball_subset_of_isOpen (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) :
    ∃ N : ℕ, ∀ x : MultiplicativePadicPlane p, (∀ i, ‖Multiplicative.toAdd x i‖ ≤ InvPrimePow₂ p N) → x ∈ V := by
  have hV' : IsOpen ((Multiplicative.ofAdd ⁻¹' (V : Set (MultiplicativePadicPlane p))) : Set (AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2))) := hV
  have h0 : (0 : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ∈ Multiplicative.ofAdd ⁻¹' (V : Set (MultiplicativePadicPlane p)) := by
    simp only [Set.mem_preimage, ofAdd_zero, SetLike.mem_coe]; exact V.one_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV' 0 h0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, InvPrimePow₂ p N < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt) : (p : ℝ)⁻¹ < 1)
    exact ⟨n, by rw [InvPrimePow₂, zpow_neg, zpow_natCast, ← inv_pow]; exact hn⟩
  refine ⟨N, fun x hx => ?_⟩
  have hm : Multiplicative.toAdd x ∈ Metric.ball (0 : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Pi.zero_apply, dist_zero_right]
    exact lt_of_le_of_lt (hx i) hN
  exact hball hm

theorem plane_isHom_map_one {V : Subgroup (MultiplicativePadicPlane p)} {lam : MultiplicativePadicPlane p → ℤ_[p]} (h : IsHom p V lam) :
    lam 1 = 0 := by
  have := h.2 1 V.one_mem 1 V.one_mem
  rw [one_mul] at this
  linear_combination -this

theorem plane_isHom_map_pow {V : Subgroup (MultiplicativePadicPlane p)} {lam : MultiplicativePadicPlane p → ℤ_[p]} (h : IsHom p V lam) {x : MultiplicativePadicPlane p}
    (hx : x ∈ V) (k : ℕ) : lam (x ^ k) = (k : ℤ_[p]) * lam x := by
  induction k with
  | zero => simp [plane_isHom_map_one h]
  | succ k ih =>
    rw [pow_succ, h.2 _ (V.pow_mem hx k) _ hx, ih]
    push_cast
    ring

theorem plane_isHom_map_inv {V : Subgroup (MultiplicativePadicPlane p)} {lam : MultiplicativePadicPlane p → ℤ_[p]} (h : IsHom p V lam) {x : MultiplicativePadicPlane p}
    (hx : x ∈ V) : lam x⁻¹ = -lam x := by
  have := h.2 x hx x⁻¹ (V.inv_mem hx)
  rw [mul_inv_cancel, plane_isHom_map_one h] at this
  linear_combination -this

theorem pow_NN {V : Subgroup (MultiplicativePadicPlane p)} {v : MultiplicativePadicPlane p} (hv : v ∈ V) (k : ℕ) :
    v ^ (p ^ k) ∈ NN p k V := by
  refine ⟨V.pow_mem hv _, fun lam hlam => ?_⟩
  rw [plane_isHom_map_pow hlam hv, norm_mul, Nat.cast_pow, PadicInt.norm_p_pow]
  have h1 := PadicInt.norm_le_one (lam v)
  have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℤ)) := (Pn_pos_rankTwo k).le
  nlinarith

theorem exists_eq_pow_mul_of_norm_le₂ {z : ℤ_[p]} {m : ℕ} (h : ‖z‖ ≤ InvPrimePow₂ p m) : ∃ w : ℤ_[p], z = (p : ℤ_[p]) ^ m * w := by
  have := (PadicInt.norm_le_pow_iff_mem_span_pow z m).1 h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 this
  exact ⟨w, by rw [← hw, mul_comm]⟩

theorem small_NN {V : Subgroup (MultiplicativePadicPlane p)} {N : ℕ}
    (hN : ∀ x : MultiplicativePadicPlane p, (∀ i, ‖Multiplicative.toAdd x i‖ ≤ InvPrimePow₂ p N) → x ∈ V) (k : ℕ) (x : MultiplicativePadicPlane p)
    (hx : ∀ i, ‖Multiplicative.toAdd x i‖ ≤ InvPrimePow₂ p (k + N)) : x ∈ NN p k V := by
  choose w hw using fun i => exists_eq_pow_mul_of_norm_le₂ (hx i)
  set v : MultiplicativePadicPlane p := Multiplicative.ofAdd fun i => (p : ℤ_[p]) ^ N * w i with hvdef
  have hv : v ∈ V := by
    apply hN
    intro i
    simp only [hvdef, toAdd_ofAdd, norm_mul, PadicInt.norm_p_pow]
    have h1 := PadicInt.norm_le_one (w i)
    have h2 : (0 : ℝ) ≤ (p : ℝ) ^ (-(N : ℤ)) := (Pn_pos_rankTwo N).le
    show _ ≤ (p : ℝ) ^ (-(N : ℤ))
    nlinarith
  have hxv : x = v ^ (p ^ k) := by
    apply Multiplicative.toAdd.injective
    funext i
    rw [toAdd_pow, Pi.smul_apply, hvdef, toAdd_ofAdd, nsmul_eq_mul, hw i]
    push_cast
    ring
  rw [hxv]
  exact pow_NN hv k

theorem plane_level_subgroup_mul_mem {V : Subgroup (MultiplicativePadicPlane p)} {k : ℕ} {a w : MultiplicativePadicPlane p} (ha : a ∈ NN p k V)
    (hw : w ∈ NN p k V) : a * w ∈ NN p k V := by
  refine ⟨V.mul_mem ha.1 hw.1, fun lam hlam => ?_⟩
  rw [hlam.2 _ ha.1 _ hw.1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.2 lam hlam) (hw.2 lam hlam))

theorem plane_level_subgroup_inv_mem {V : Subgroup (MultiplicativePadicPlane p)} {k : ℕ} {w : MultiplicativePadicPlane p} (hw : w ∈ NN p k V) :
    w⁻¹ ∈ NN p k V := by
  refine ⟨V.inv_mem hw.1, fun lam hlam => ?_⟩
  rw [plane_isHom_map_inv hlam hw.1, norm_neg]
  exact hw.2 lam hlam

def plφ : MulAut (MultiplicativePadicPlane p) where
  toFun x := Multiplicative.ofAdd
    ![Multiplicative.toAdd x 0, Multiplicative.toAdd x 1 + Multiplicative.toAdd x 0]
  invFun x := Multiplicative.ofAdd
    ![Multiplicative.toAdd x 0, Multiplicative.toAdd x 1 - Multiplicative.toAdd x 0]
  left_inv x := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp
  right_inv x := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [toAdd_mul] <;> ring

theorem plφ_pow (m : ℕ) (x : MultiplicativePadicPlane p) :
    Multiplicative.toAdd ((plφ ^ m) x) 0 = Multiplicative.toAdd x 0 ∧
    Multiplicative.toAdd ((plφ ^ m) x) 1 =
      Multiplicative.toAdd x 1 + (m : ℤ_[p]) * Multiplicative.toAdd x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', MulAut.mul_apply]
    have e0 : Multiplicative.toAdd (plφ ((plφ ^ m) x)) 0 = Multiplicative.toAdd ((plφ ^ m) x) 0 := by
      simp [plφ]
    have e1 : Multiplicative.toAdd (plφ ((plφ ^ m) x)) 1 =
        Multiplicative.toAdd ((plφ ^ m) x) 1 + Multiplicative.toAdd ((plφ ^ m) x) 0 := by
      simp [plφ]
    rw [e0, e1, ih.1, ih.2]
    refine ⟨rfl, ?_⟩
    push_cast
    ring

theorem plφ_pow_eq (m : ℕ) (x : MultiplicativePadicPlane p) :
    (plφ ^ m) x = x * Multiplicative.ofAdd ![0, (m : ℤ_[p]) * Multiplicative.toAdd x 0] := by
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i
  · simp [(plφ_pow m x).1]
  · simp [(plφ_pow m x).2]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
