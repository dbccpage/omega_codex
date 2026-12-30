import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.HermiteCoordinates
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Recursion

noncomputable section
namespace GeneralLinearForms.Arcs.PieriHermiteIntegrals
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open RecursiveChain
variable {v : Place E} {ψ : AddChar (Loc v) ℂ}

lemma psi_int (s : SelfDual ψ) {x : Loc v} (h : ‖x‖ ≤ 1) : ψ x = 1 := by
  simpa using (s x).2 h 1 (by simp)

lemma integral_box (s : SelfDual ψ) (δ μ : Fin n → ℤ) :
    ∫ y, (box v δ).indicator (fun y => ψ (-simple fun p : Above n =>
      ((fin v (primeIdele v) ^ μ p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ μ p.1.2 : (Loc v)ˣ) : Loc v) * y p)) y =
    if ∀ j l : Fin n, j.1 + 1 = l.1 → δ l + μ l ≤ μ j then ∏ j : Fin n, ((pnorm v : ℂ) ^ j.1) ^ δ j else 0 := by
  have h1 := one_lt_pnorm' v
  have h0 := pnorm_pos v
  set w := fun p : Above n => ((fin v (primeIdele v) ^ μ p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ μ p.1.2 : (Loc v)ˣ) : Loc v) with hw
  have nw : ∀ p, ‖w p‖ * (pnorm v : ℝ) ^ δ p.1.2 = (pnorm v : ℝ) ^ (δ p.1.2 + μ p.1.2 - μ p.1.1) := fun p => by
    simp only [w]
    rw [norm_div, norm_primeIdele_zpow, norm_primeIdele_zpow, ← zpow_sub₀ h0.ne', ← zpow_add₀ h0.ne']; congr 1; ring
  change ∫ y, (box v δ).indicator (fun y => ψ (-simple fun p => w p * y p)) y = _
  split_ifs with h
  · rw [Set.indicator_congr (g := fun _ => (1 : ℂ)), integral_indicator_const _ (closed_box δ).measurableSet, Measure.real, volume_box,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => by positivity)]
    · simp
    · intro y m
      refine psi_int s ?_
      rw [norm_neg, simple]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p hp => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (m p) (norm_nonneg _)).trans ?_
      rw [nw, zpow_le_one_iff_right₀ h1]
      have := h _ _ (Finset.mem_filter.1 hp).2
      omega
  · push Not at h
    obtain ⟨j, l, e, h⟩ := h
    set p₀ : Above n := ⟨(j, l), by show j < l; omega⟩
    set t : Loc v := ((fin v (primeIdele v) ^ (-δ l) : (Loc v)ˣ) : Loc v)
    have nt : ‖t‖ = (pnorm v : ℝ) ^ δ l := by simp only [t]; rw [norm_primeIdele_zpow, neg_neg]
    have : ¬‖w p₀ * t‖ ≤ 1 := by
      rw [norm_mul, nt, nw p₀, zpow_le_one_iff_right₀ h1]
      show ¬δ l + μ l - μ j ≤ 0
      omega
    rw [← s] at this
    push Not at this
    obtain ⟨u, hu, ne⟩ := this
    set z : Above n → Loc v := Pi.single p₀ (-(u * t))
    have nz : z ∈ box v δ := fun p => by
      by_cases e : p = p₀
      · subst e
        simp only [z, Pi.single_eq_same, norm_neg, norm_mul, nt]
        exact mul_le_of_le_one_left (by positivity) hu
      · simp only [z, Pi.single_eq_of_ne e, norm_zero]; positivity
    have mem : ∀ y, y + z ∈ box v δ ↔ y ∈ box v δ := fun y =>
      ⟨fun m p => by simpa using (GaussianFoundations.Ideles.norm_sub_le_max ((y + z) p) (z p)).trans (max_le (m p) (nz p)),
        fun m p => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (m p) (nz p))⟩
    have sz : ∀ y : Above n → Loc v, (-simple fun p => w p * (y + z) p) = u * (w p₀ * t) + -simple fun p => w p * y p := fun y => by
      simp only [simple, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single_of_mem (f := fun p => w p * z p) p₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩) fun p _ e => by
        simp only [z, Pi.single_eq_of_ne e, mul_zero]]
      simp only [z, Pi.single_eq_same]; ring
    have := integral_add_right_eq_self (μ := volume) ((box v δ).indicator fun y => ψ (-simple fun p => w p * y p)) z
    have e2 : ∀ y, (box v δ).indicator (fun y => ψ (-simple fun p => w p * y p)) (y + z) =
        ψ (u * (w p₀ * t)) * (box v δ).indicator (fun y => ψ (-simple fun p => w p * y p)) y := fun y => by
      by_cases m : y ∈ box v δ
      · rw [Set.indicator_of_mem m, Set.indicator_of_mem ((mem y).2 m), sz, AddChar.map_add_eq_mul]
      · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem ((mem y).not.2 m), mul_zero]
    simp only [e2, integral_const_mul] at this
    by_contra n0
    exact ne (mul_right_cancel₀ n0 (this.trans (one_mul _).symm))

structure IntegralSphericalWhittaker (ψ : AddChar (Loc v) ℂ) (f : GL (Fin n) (Loc v) → ℂ) : Prop where
  left (y : Above n → Loc v) (g) : f (upper y * g) = ψ (simple y) * f g
  right (g) : ∀ κ ∈ maximalCompact n v, f (g * κ) = f g
  supp (g) : f g ≠ 0 → ∃ y, ∀ j l, ‖(upper y * g : GL (Fin n) (Loc v)) j l‖ ≤ 1

def pieriIntegrand (c : ℂ) (f : GL (Fin n) (Loc v) → ℂ) (g x : GL (Fin n) (Loc v)) : ℂ :=
  if ∀ j l, ‖x j l‖ ≤ 1 then c ^ (ordAt x.1.det).toNat * f (g * x⁻¹) else 0
def step (c : ℂ) (f : GL (Fin n) (Loc v) → ℂ) (g : GL (Fin n) (Loc v)) : ℂ := intAt (pieriIntegrand c f g)

variable {f : GL (Fin n) (Loc v) → ℂ}

lemma IntegralSphericalWhittaker.of_base (h : ∀ y, ∀ κ ∈ maximalCompact n v, f (upper y * κ) = ψ (simple y))
    (h' : ∀ g, f g ≠ 0 → ∃ y, ∃ κ ∈ maximalCompact n v, g = upper y * κ) : IntegralSphericalWhittaker ψ f where
  left y g := by
    by_cases m : ∃ y, ∃ κ ∈ maximalCompact n v, g = upper y * κ
    · obtain ⟨z, κ, m, rfl⟩ := m
      rw [← mul_assoc, ← upper_unipotentMul, h _ _ m, h _ _ m, simple_unipotentMul, AddChar.map_add_eq_mul]
    · rw [not_not.1 (mt (h' g) m), mul_zero]
      by_contra e
      obtain ⟨z, κ, k, e⟩ := h' _ e
      exact m ⟨umul (uinv y) z, κ, k, by rw [upper_unipotentMul, upper_unipotentInv, mul_assoc, ← e, inv_mul_cancel_left]⟩
  right g k hk := by
    by_cases m : ∃ y, ∃ κ ∈ maximalCompact n v, g = upper y * κ
    · obtain ⟨z, κ, m, rfl⟩ := m
      rw [mul_assoc, h _ _ m, h _ _ (mul_mem m hk)]
    · rw [not_not.1 (mt (h' g) m)]
      by_contra e
      obtain ⟨z, κ, k', e⟩ := h' _ e
      exact m ⟨z, κ * k⁻¹, mul_mem k' (inv_mem hk), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩
  supp g e := by
    obtain ⟨z, κ, m, rfl⟩ := h' _ e
    exact ⟨uinv z, by rw [upper_unipotentInv, inv_mul_cancel_left]; exact (mem_max.1 m).1⟩

lemma pieriIntegrand_maximalCompact_mul (w : IntegralSphericalWhittaker ψ f) (c : ℂ) (g) : ∀ κ ∈ maximalCompact n v, ∀ x, pieriIntegrand c f g (κ * x) = pieriIntegrand c f g x := fun κ m x => by
  simp only [pieriIntegrand, int_left m]
  rw [_root_.mul_inv_rev, ← mul_assoc, w.right _ _ (inv_mem m), ord_congr (y := x.1.det)]
  rw [Units.val_mul, det_mul, norm_mul, (mem_max.1 m).2, one_mul]

lemma integrable_pieriIntegrand (hh : St_haar E) (w : IntegralSphericalWhittaker ψ f) (c : ℂ) (g) : Integrable (pieriIntegrand c f g) (muAt n v) := by
  obtain ⟨h1, -⟩ := hh.haar n v
  set R := max 1 ‖g⁻¹.1.det‖
  have Z : IsCompact (X := Matrix (Fin n) (Fin n) (Loc v)) (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine (cont_of_left (pieriIntegrand_maximalCompact_mul w c g)).integrable_of_hasCompactSupport (HasCompactSupport.intro (Bessel.isCompact_units Z) fun x hx => ?_)
  by_contra e
  obtain ⟨a, e⟩ := ite_ne_right_iff.1 e
  obtain ⟨y, b⟩ := w.supp _ (right_ne_zero_of_mul e)
  refine hx ⟨fun i _ j _ => mem_closedBall_zero_iff.2 ((a i j).trans (le_max_left _ _)), fun i _ j _ => mem_closedBall_zero_iff.2 ?_⟩
  have d : ‖x⁻¹.1.det‖ ≤ ‖g⁻¹.1.det‖ := by
    have : x⁻¹ = g⁻¹ * upper (uinv y) * (upper y * (g * x⁻¹)) := by rw [upper_unipotentInv]; group
    rw [this, Units.val_mul, Units.val_mul, det_mul, det_mul, det_coe_upper, mul_one, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (int_det b)
  have e : x⁻¹.1 = x⁻¹.1.det • x.1.adjugate := by
    have : x⁻¹.1.det * x.1.det = 1 := by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    calc x⁻¹.1 = x⁻¹.1.det • (x⁻¹.1 * (x.1 * x.1.adjugate)) := by rw [mul_adjugate, Matrix.mul_smul, smul_smul, this, one_smul, mul_one]
      _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (d.trans (le_max_right _ _))
  rw [adjugate_apply]
  refine int_det fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact a k l

lemma IntegralSphericalWhittaker.step (hh : St_haar E) (w : IntegralSphericalWhittaker ψ f) (c : ℂ) : IntegralSphericalWhittaker ψ (step c f) where
  left y g := by
    simp only [PieriHermiteIntegrals.step, hh.int, ← integral_const_mul, pieriIntegrand, mul_assoc, w.left]
    congr 1 with x
    split_ifs <;> ring
  right g κ m := by
    obtain ⟨h1, h2, -⟩ := hh.haar n v
    simp only [PieriHermiteIntegrals.step, hh.int]
    rw [← integral_mul_right_eq_self _ κ]
    congr 1 with x
    simp only [pieriIntegrand, int_right m]
    rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right, ord_congr (y := x.1.det)]
    rw [Units.val_mul, det_mul, norm_mul, (mem_max.1 m).2, mul_one]
  supp g e := by
    rw [PieriHermiteIntegrals.step, hh.int] at e
    obtain ⟨x, e⟩ := exists_of_integral_ne e
    obtain ⟨a, e⟩ := ite_ne_right_iff.1 e
    obtain ⟨y, b⟩ := w.supp _ (right_ne_zero_of_mul e)
    have := int_mul b a
    exact ⟨y, by rwa [← Units.val_mul, mul_assoc, inv_mul_cancel_right] at this⟩

theorem hasSum_step (hh : St_haar E) (s : SelfDual ψ) (w : IntegralSphericalWhittaker ψ f) (c : ℂ) (ν : Fin n → ℤ) :
    HasSum (fun δ : Fin n → ℤ => if 0 ≤ δ ∧ ∀ j l : Fin n, j.1 + 1 = l.1 → ν l ≤ ν j - δ j then
      (∏ j : Fin n, ((pnorm v : ℂ) ^ j.1 * c) ^ (δ j).toNat) * f (tt v (ν - δ)) else 0) (step c f (tt v ν)) := by
  unfold step
  convert hasSum_hermite hh (pieriIntegrand_maximalCompact_mul w c (tt v ν)) (integrable_pieriIntegrand hh w c _) using 2 with δ
  simp only [pieriIntegrand, int_upper_tt, ord_of_norm (det_upper_tt _ δ)]
  by_cases d : 0 ≤ δ
  swap
  · simp [d]
  have e : ∀ y, (if 0 ≤ δ ∧ y ∈ box v δ then c ^ (∑ i, δ i).toNat * f (tt v ν * (upper y * tt v δ)⁻¹) else 0) =
      c ^ (∑ i, δ i).toNat * f (tt v (ν - δ)) * (box v δ).indicator (fun y => ψ (-simple fun p : Above n =>
      ((fin v (primeIdele v) ^ (ν - δ) p.1.1 : (Loc v)ˣ) : Loc v) / ((fin v (primeIdele v) ^ (ν - δ) p.1.2 : (Loc v)ˣ) : Loc v) * y p)) y := fun y => by
    by_cases m : y ∈ box v δ
    · rw [ite_eq_left ⟨d, m⟩, Set.indicator_of_mem m, ← simple_unipotentInv, mul_assoc, mul_comm (f _), ← w.left, upper_unipotentInv, _root_.mul_inv_rev, ← mul_assoc, ← tt_sub]
      congr 2
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
      rw [tt, Whittaker.torus_upper]
    · simp [m]
  simp only [e]
  rw [integral_const_mul, integral_box s]
  simp only [Pi.sub_apply, add_sub_cancel, d, true_and]
  split_ifs
  · obtain ⟨m, rfl⟩ : ∃ m : Fin n → ℕ, δ = fun i => (m i : ℤ) := ⟨fun i => (δ i).toNat, funext fun i => (Int.toNat_of_nonneg (d i)).symm⟩
    simp only [← Nat.cast_sum, Int.toNat_natCast, zpow_natCast, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  · simp

section
variable (hh : St_haar E) (s : SelfDual ψ) {c : ℕ → ℂ} {p : ℕ → GL (Fin n) (Loc v) → ℂ}
  (h : ∀ y, ∀ κ ∈ maximalCompact n v, p 0 (upper y * κ) = ψ (simple y))
  (h' : ∀ g, p 0 g ≠ 0 → ∃ y, ∃ κ ∈ maximalCompact n v, g = upper y * κ) (hp : ∀ i, p (i + 1) = step (c i) (p i))
include hh h h' hp

lemma wh (i : ℕ) : IntegralSphericalWhittaker ψ (p i) := by
  induction i with
  | zero => exact .of_base h h'
  | succ i ih => rw [hp]; exact ih.step hh _

include s
theorem shape (i : ℕ) (ν : Fin n → ℤ) (e : p i (tt v ν) ≠ 0) : 0 ≤ ν ∧ ∀ j : Fin n, i ≤ j.1 → ν j = 0 := by
  induction i generalizing ν with
  | zero =>
    obtain ⟨y, κ, m, e⟩ := h' _ e
    have : ν = 0 := uniq (y := uinv y) (by rwa [e, upper_unipotentInv, inv_mul_cancel_left])
    simp [this]
  | succ i ih =>
    have := hasSum_step hh s (wh hh h h' hp i) (c i) ν
    rw [← hp] at this
    rw [← this.tsum_eq] at e
    obtain ⟨δ, e⟩ := not_forall.1 (mt (fun z => (tsum_congr z).trans tsum_zero) e)
    obtain ⟨⟨d, a⟩, e⟩ := ite_ne_right_iff.1 e
    obtain ⟨b, z⟩ := ih _ (right_ne_zero_of_mul e)
    have n0 : 0 ≤ ν := d.trans (sub_nonneg.1 b)
    refine ⟨n0, fun l hl => le_antisymm ?_ (n0 l)⟩
    exact (a ⟨l.1 - 1, by omega⟩ l (by show l.1 - 1 + 1 = l.1; omega)).trans (z _ (by show i ≤ l.1 - 1; omega)).le

theorem value (i : ℕ) (hi : i ≤ n) (k : ℕ) :
    p i (tt v fun j => if j.1 < i then k else 0) = (∏ j ∈ Finset.range i, (pnorm v : ℂ) ^ j * c j) ^ k := by
  induction i with
  | zero =>
    have := h 0 1 (one_mem _)
    rw [upper_zero, simple_zero, mul_one, ← tt_zero] at this
    simp only [Nat.not_lt_zero, ite_false, Finset.range_zero, Finset.prod_empty, one_pow]
    exact this.trans ψ.map_zero_eq_one
  | succ i ih =>
    have := hasSum_step hh s (wh hh h h' hp i) (c i) fun j => if j.1 < i + 1 then k else 0
    rw [← hp] at this
    set o : Fin n := ⟨i, hi⟩
    have eo : ∀ j : Fin n, j = o ↔ j.1 = i := fun j => Fin.ext_iff
    rw [← this.tsum_eq, tsum_eq_single (Pi.single o (k : ℤ)), ite_eq_left, Finset.prod_eq_single o, Finset.prod_range_succ, mul_pow _ _ k, ← ih (by omega), mul_comm]
    · congr 3
      · ext j
        simp only [Pi.sub_apply, Pi.single_apply, eo]
        split_ifs <;> omega
      · simp
    · intro j _ e
      simp [Pi.single_eq_of_ne e]
    · simp
    · refine ⟨fun j => ?_, fun j l e => ?_⟩ <;> simp only [Pi.single_apply, eo, Pi.zero_apply] <;> split_ifs <;> omega
    · intro δ ne
      by_contra e
      obtain ⟨⟨d, a⟩, e⟩ := ite_ne_right_iff.1 e
      obtain ⟨-, z⟩ := shape hh s h h' hp _ _ (right_ne_zero_of_mul e)
      refine ne (funext fun j => ?_)
      have dj : 0 ≤ δ j := d j
      simp only [Pi.single_apply, eo]
      by_cases l : j.1 < i
      · have := a j ⟨j.1 + 1, by omega⟩ rfl
        dsimp only at this
        split_ifs at this ⊢ <;> omega
      · have := z j (by omega)
        simp only [Pi.sub_apply] at this
        split_ifs at this ⊢ <;> omega
end

lemma hecke_eq (k i : ℕ) : (heckeMatrix (fin v (primeIdele v) ^ k) i : GL (Fin n) (Loc v)) = tt v fun j => if j.1 < i then k else 0 := by
  refine Units.ext ?_
  rw [SteinbergForms.Analysis.Standard.val_heckeMatrix, tt, RamanujanBound.Lat.torus_val]
  congr 1 with j
  split_ifs <;> simp

end GeneralLinearForms.Arcs.PieriHermiteIntegrals

theorem GeneralLinearForms.Arcs.s_pieri {E : Type} [Field E] [NumberField E] (hh : GeneralLinearForms.Arcs.St_haar E) : GeneralLinearForms.Arcs.St_pieri E :=
  fun _ _ _ _ s h h' hp => ⟨fun i => (PieriHermiteIntegrals.wh hh h h' (fun i => funext (hp i)) i).supp,
    fun i hi k => by rw [PieriHermiteIntegrals.hecke_eq]; exact PieriHermiteIntegrals.value hh s h h' (fun i => funext (hp i)) i hi k⟩
