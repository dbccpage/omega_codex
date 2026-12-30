import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitObjects
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedVector
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem ext_le {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) : (∀ a : y.K, ‖a‖ ≤ 1 → ‖e.f a‖ ≤ 1) ∧
    ∀ a : y.K, ‖a‖ < 1 → ‖e.f a‖ < 1 := by
  constructor
  · intro a ha
    obtain ⟨C, hC⟩ := ((SymplecticTransfer.isCompact_int y.v).image e.cont).isBounded.exists_norm_le
    by_contra l
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (not_le.1 l)
    have := hC (e.f (a ^ j)) ⟨a ^ j, (by
      show ‖a ^ j‖ ≤ 1
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha), rfl⟩
    rw [map_pow, norm_pow] at this
    exact absurd this (not_le.2 hj)
  · intro a ha
    have t := ((e.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha))
    rw [map_zero] at t
    obtain ⟨j, hj⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 t).eventually (gt_mem_nhds zero_lt_one)).exists
    simp only [Function.comp_apply, map_pow, norm_pow] at hj
    by_contra l
    exact absurd hj (not_lt.2 (one_le_pow₀ (not_lt.1 l)))

theorem ext_surj {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) (h : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  intro z
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : x.K) one_ne_zero).1 h z
  exact ⟨c, by rwa [Algebra.smul_def, mul_one] at hc⟩

theorem unit_two_d {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y x) (h : e.deg = 1) (D : Ms x) (Dy : Ms y) (c : x.K)
    (hψ : ∀ a, Dy.ψ a = D.ψ (c * e.f a)) (hx : IsUnramifiedAddChar D.ψ) (hy : IsUnramifiedAddChar Dy.ψ) : ‖c‖ = 1 := by
  obtain ⟨hle, hlt⟩ := ext_le e
  have hrev : ∀ a : y.K, ‖e.f a‖ ≤ 1 → ‖a‖ ≤ 1 := by
    intro a ha
    by_contra l
    have l' := not_le.1 l
    have a0 : 0 < ‖e.f a‖ := norm_pos_iff.2 ((map_ne_zero_iff _ e.f.injective).2 (fun e' => by simp [e'] at l'; linarith))
    have := hlt a⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ l')
    rw [map_inv₀, norm_inv, inv_lt_one₀ a0] at this
    exact absurd ha (not_le.2 this)
  apply le_antisymm
  · by_contra l
    have l' := not_le.1 l
    have c0 : c ≠ 0 := fun e' => by simp [e'] at l'; linarith
    obtain ⟨k, hk⟩ := exists_norm_eq_zpow₂ c0
    have hk1 : 1 ≤ k := by
      by_contra hk1
      exact l (hk ▸ zpow_le_one_of_nonpos₀ (q1 x).le (by omega))
    obtain ⟨a0, ha0, hn⟩ := hx.2
    obtain ⟨a, ha⟩ := ext_surj e h (a0 / c)
    refine hn ?_
    have : ‖a‖ ≤ 1 := hrev a (by
      rw [ha, norm_div, div_le_one (norm_pos_iff.2 c0), hk]
      exact ha0.trans (by simpa using zpow_le_zpow_right₀ (q1 x).le hk1))
    have := hy.1 a this
    rwa [hψ, ha, mul_div_cancel₀ _ c0] at this
  · by_contra l
    obtain ⟨a, ha, hn⟩ := hy.2
    refine hn ?_
    rw [hψ]
    refine hx.1 _ ?_
    have c1 : ‖c‖ ≤ (x.q : ℝ)⁻¹ := by
      by_cases c0 : c = 0
      · simp [c0]
      · obtain ⟨k, hk⟩ := exists_norm_eq_zpow₂ c0
        have : k < 0 := by
          by_contra hk0
          exact l (hk ▸ one_le_zpow₀ (q1 x).le (by omega))
        rw [hk, ← _root_.zpow_neg_one]
        exact zpow_le_zpow_right₀ (q1 x).le (by omega)
    have p1 : ‖Dy.ϖ.val * a‖ ≤ 1 := by
      rw [norm_mul, npi]
      calc (y.q : ℝ)⁻¹ * ‖a‖ ≤ (y.q : ℝ)⁻¹ * y.q := by gcongr
        _ = 1 := inv_mul_cancel₀ (by linarith [q1 y])
    obtain ⟨b, hb⟩ := ext_surj e h D.ϖ.val
    have b1 : ‖b‖ < 1 := by
      by_contra hb1
      have b0 : b ≠ 0 := fun e' => by simp [e'] at hb1
      have := hle b⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hb1))
      rw [map_inv₀, hb, norm_inv, npi, inv_inv] at this
      linarith [q1 x]
    have p2 : ‖b / Dy.ϖ.val‖ ≤ 1 := by
      rw [norm_div, npi, div_le_one (inv_pos.2 (by linarith [q1 y]))]
      by_cases b0 : b = 0
      · simp [b0]
      · obtain ⟨k, hk⟩ := exists_norm_eq_zpow₂ b0
        have : k < 0 := by
          by_contra hk0
          exact absurd b1 (not_lt.2 (hk ▸ one_le_zpow₀ (q1 y).le (by omega)))
        rw [hk, ← _root_.zpow_neg_one]
        exact zpow_le_zpow_right₀ (q1 y).le (by omega)
    have ne : (Dy.ϖ : y.K) ≠ 0 := Dy.ϖ.ne_zero
    have key : e.f a * D.ϖ.val = e.f (Dy.ϖ.val * a) * e.f (b / Dy.ϖ.val) := by
      rw [← hb, ← map_mul, ← map_mul]; congr 1; field_simp
    have := congrArg norm key
    rw [norm_mul, norm_mul, npi] at this
    calc ‖c * e.f a‖ = ‖c‖ * ‖e.f a‖ := norm_mul _ _
      _ ≤ (x.q : ℝ)⁻¹ * ‖e.f a‖ := by gcongr
      _ = ‖e.f (Dy.ϖ.val * a)‖ * ‖e.f (b / Dy.ϖ.val)‖ := by rw [← this, mul_comm]
      _ ≤ 1 := mul_le_one₀ (hle _ p1) (norm_nonneg _) (hle _ p2)

variable {x : LocalCorrespondence.LF} {n : ℕ}

def uM (b : QL.Tri n → x.K) : Matrix (Fin n) (Fin n) x.K := of fun i j =>
  if i = j then 1 else if h : i < j then b ⟨(i, j), h⟩ else 0

theorem unitriangularMatrix_blockTriangular (b : QL.Tri n → x.K) : (uM b).BlockTriangular id := fun i j h => by
  have h' : j < i := h
  rw [uM, of_apply, if_neg h'.ne', dif_neg h'.not_gt]

theorem det_unitriangularMatrix (b : QL.Tri n → x.K) : (uM b).det = 1 := by
  rw [det_of_isUpperTriangular (unitriangularMatrix_blockTriangular b)]; simp [uM]

variable (D : Ms x)

def ScaledUnitriangularMatrix (μ ν : Fin n → ℤ) (b : QL.Tri n → x.K) : Matrix (Fin n) (Fin n) x.K :=
  of fun i j => ((D.ϖ ^ (μ j - ν i) : x.Kˣ) : x.K) * uM b i j

theorem inv_mul_inv_unitriangular_mul_eq_inv (μ ν : Fin n → ℤ) (g₁ g₂ : x.G n) (h1 : g₁.val = diagonal (fun i => ((D.ϖ ^ μ i : x.Kˣ) : x.K)))
    (h2 : g₂.val = diagonal (fun i => ((D.ϖ ^ ν i : x.Kˣ) : x.K))) (b : QL.Tri n → x.K) :
    (g₁.val)⁻¹ * (uM b)⁻¹ * g₂.val = (ScaledUnitriangularMatrix D μ ν b)⁻¹ ∧ IsUnit (ScaledUnitriangularMatrix D μ ν b).det := by
  have i2 : (g₂.val)⁻¹ = diagonal (fun i => ((D.ϖ ^ (-ν i) : x.Kˣ) : x.K)) := by
    refine inv_eq_right_inv ?_
    rw [h2, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, Units.val_one]
  have u1 : IsUnit g₁.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g₁.isUnit
  have u2 : IsUnit g₂.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g₂.isUnit
  have e : ScaledUnitriangularMatrix D μ ν b = (g₂.val)⁻¹ * uM b * g₁.val := by
    ext i j
    rw [i2, h1, mul_diagonal, diagonal_mul, ScaledUnitriangularMatrix, of_apply, sub_eq_neg_add, _root_.zpow_add, Units.val_mul]
    ring
  constructor
  · rw [e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u2, Matrix.mul_assoc]
  · rw [e, det_mul, det_mul, det_unitriangularMatrix, mul_one]
    exact (g₂.val.isUnit_nonsing_inv_det u2).mul u1

theorem blockTriangular_Nm (μ ν : Fin n → ℤ) (b : QL.Tri n → x.K) : (ScaledUnitriangularMatrix D μ ν b).BlockTriangular id := fun i j h => by
  rw [ScaledUnitriangularMatrix, of_apply, unitriangularMatrix_blockTriangular b h, mul_zero]

theorem norm_conditions_of_KI_smul_Nm {μ ν : Fin n → ℤ} {b : QL.Tri n → x.K} {z : x.Kˣ} (h : IsIntegralUnitMatrix₂ ((z : x.K) • ScaledUnitriangularMatrix D μ ν b)) :
    (∀ i, ‖(z : x.K)‖ * (x.q : ℝ) ^ (ν i - μ i) = 1) ∧
    ∀ p : QL.Tri n, ‖(z : x.K)‖ * (x.q : ℝ) ^ (ν p.1.1 - μ p.1.2) * ‖b p‖ ≤ 1 := by
  have en : ∀ i j, ‖((z : x.K) • ScaledUnitriangularMatrix D μ ν b) i j‖ = ‖(z : x.K)‖ * (x.q : ℝ) ^ (ν i - μ j) * ‖uM b i j‖ := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, ScaledUnitriangularMatrix, of_apply, norm_mul, norm_mul, nzp, neg_sub, mul_assoc]
  constructor
  · intro i
    have d := h.2
    rw [det_smul, det_of_isUpperTriangular (blockTriangular_Nm D μ ν b), Fintype.card_fin] at d
    have d' : ∏ j, ‖((z : x.K) • ScaledUnitriangularMatrix D μ ν b) j j‖ = 1 := by
      rw [← d, norm_mul, norm_pow, norm_prod]
      simp [norm_mul, Finset.prod_mul_distrib]
    have e : ‖((z : x.K) • ScaledUnitriangularMatrix D μ ν b) i i‖ = 1 := by
      refine le_antisymm (h.1 i i) ?_
      rw [← d', ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => h.1 j j)
    rw [en] at e
    simpa [uM] using e
  · intro p
    have := h.1 p.1.1 p.1.2
    rw [en] at this
    simpa [uM, p.2.ne, p.2] using this

theorem phi_const (hn : n ≠ 0) {ω : x.Kˣ →* ℂˣ} (hω : IsUnramifiedLocalCharacter ω) {μ ν : Fin n → ℤ} {c : ℤ} (hc : ∀ i, μ i = ν i + c)
    (b : QL.Tri n → x.K) (u : IsUnit (ScaledUnitriangularMatrix D μ ν b).det) :
    sphericalIndicator ω (ScaledUnitriangularMatrix D μ ν b)⁻¹ =
      if ∀ p : QL.Tri n, ‖b p‖ ≤ (x.q : ℝ) ^ (μ p.1.2 - μ p.1.1) then (ω D.ϖ : ℂ) ^ (-c) else 0 := by
  have q0 : (x.q : ℝ) ≠ 0 := by linarith [q1 x]
  split_ifs with hb
  · have hz : IsIntegralUnitMatrix₂ (((D.ϖ ^ (-c) : x.Kˣ) : x.K) • ScaledUnitriangularMatrix D μ ν b) := by
      constructor
      · intro i j
        rw [Matrix.smul_apply, smul_eq_mul, ScaledUnitriangularMatrix, of_apply, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, norm_mul, nzp]
        rcases lt_trichotomy i j with l | e | l
        · have := hb ⟨(i, j), l⟩
          rw [uM, of_apply, if_neg l.ne, dif_pos l]
          calc _ ≤ (x.q : ℝ) ^ (-(-c + (μ j - ν i))) * (x.q : ℝ) ^ (μ j - μ i) :=
                mul_le_mul_of_nonneg_left this (zpow_nonneg (Nat.cast_nonneg _) _)
            _ = 1 := by
              rw [← zpow_add₀ q0, show -(-c + (μ j - ν i)) + (μ j - μ i) = 0 by linarith [hc i], _root_.zpow_zero]
        · subst e
          simp [uM, show -c + (μ i - ν i) = 0 by linarith [hc i]]
        · rw [unitriangularMatrix_blockTriangular b l, norm_zero, mul_zero]; exact zero_le_one
      · rw [det_smul, det_of_isUpperTriangular (blockTriangular_Nm D μ ν b), norm_mul, norm_pow, norm_prod, nzp]
        have : ∀ i, ‖ScaledUnitriangularMatrix D μ ν b i i‖ = (x.q : ℝ) ^ (-c) := fun i => by
          rw [ScaledUnitriangularMatrix, of_apply, norm_mul, nzp, show μ i - ν i = c by linarith [hc i]]; simp [uM]
        simp [this, mul_inv_cancel₀ (pow_ne_zero n (zpow_ne_zero c q0))]
    rw [(sphericalIndicator_inv hn hω u).1 _ hz, map_zpow, Units.val_zpow_eq_zpow_val]
  · refine (sphericalIndicator_inv hn hω u).2 fun z hz => hb fun p => ?_
    obtain ⟨h1, h2⟩ := norm_conditions_of_KI_smul_Nm D hz
    have a := h1 p.1.1
    have b' := h2 p
    have e : (x.q : ℝ) ^ (ν p.1.1 - μ p.1.2) = (x.q : ℝ) ^ (ν p.1.1 - μ p.1.1) * ((x.q : ℝ) ^ (μ p.1.2 - μ p.1.1))⁻¹ := by
      rw [← _root_.zpow_neg, ← zpow_add₀ q0]; congr 1; ring
    rw [e, ← mul_assoc, a, one_mul, inv_mul_le_iff₀ (zpow_pos (by linarith [q1 x]) _), mul_one] at b'
    exact b'

theorem phi_none (hn : n ≠ 0) {ω : x.Kˣ →* ℂˣ} (hω : IsUnramifiedLocalCharacter ω) {μ ν : Fin n → ℤ} (hc : ¬ ∃ c : ℤ, ∀ i, μ i = ν i + c)
    (b : QL.Tri n → x.K) (u : IsUnit (ScaledUnitriangularMatrix D μ ν b).det) : sphericalIndicator ω (ScaledUnitriangularMatrix D μ ν b)⁻¹ = 0 := by
  refine (sphericalIndicator_inv hn hω u).2 fun z hz => hc ?_
  obtain ⟨h1, -⟩ := norm_conditions_of_KI_smul_Nm D hz
  refine ⟨μ ⟨0, Nat.pos_of_ne_zero hn⟩ - ν ⟨0, Nat.pos_of_ne_zero hn⟩, fun i => ?_⟩
  have e := mul_left_cancel₀ (norm_ne_zero_iff.2 z.ne_zero) ((h1 i).trans (h1 ⟨0, Nat.pos_of_ne_zero hn⟩).symm)
  have := (zpow_right_strictMono₀ (q1 x)).injective e
  linarith

theorem tri_sum (m : ℕ) (μ : Fin (m + 1) → ℤ) :
    ∑ p : QL.Tri (m + 1), (μ p.1.2 - μ p.1.1) = ∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2) (by simp)
    (fun p => μ p.2 - μ p.1), Finset.sum_filter, Fintype.sum_prod_type]
  have e : ∀ i j : Fin (m + 1), (if i < j then μ j - μ i else 0) = (if i < j then μ j else 0) - (if i < j then μ i else 0) :=
    fun i j => by split_ifs <;> simp
  simp only [e, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_gt_eq_Iio, Finset.filter_lt_eq_Ioi,
    Finset.sum_const, Finset.sum_const, Fin.card_Iio, Fin.card_Ioi]
  simp only [nsmul_eq_mul]
  have := i.isLt
  rw [show m + 1 - 1 - i.val = m - i.val by omega, Nat.cast_sub (by omega : i.val ≤ m)]
  ring

theorem main_int (D : Ms x) (hx : IsUnramifiedAddChar D.ψ) {m : ℕ} (μ : Fin (m + 1) → ℤ) :
    ∫ b : QL.Tri (m + 1) → x.K,
      (if ∀ p, ‖b p‖ ≤ (x.q : ℝ) ^ (μ p.1.2 - μ p.1.1) then
        conj (D.ψ (∑ p : QL.Tri (m + 1), if p.1.1.val + 1 = p.1.2.val then b p else 0) : ℂ) else 0)
      ∂Measure.pi (fun _ => D.dx) =
    if Antitone μ then (x.q : ℂ) ^ (∑ i : Fin (m + 1), -(((m : ℤ) - 2 * i.val) * μ i)) else 0 := by
  have := sfin D
  let f : QL.Tri (m + 1) → x.K → ℂ := fun p a =>
    if ‖a‖ ≤ (x.q : ℝ) ^ (μ p.1.2 - μ p.1.1) then (if p.1.1.val + 1 = p.1.2.val then conj (D.ψ a : ℂ) else 1) else 0
  rw [show (fun b : QL.Tri (m + 1) → x.K => if ∀ p, ‖b p‖ ≤ (x.q : ℝ) ^ (μ p.1.2 - μ p.1.1) then
        conj (D.ψ (∑ p : QL.Tri (m + 1), if p.1.1.val + 1 = p.1.2.val then b p else 0) : ℂ) else 0) =
      fun b => ∏ p, f p (b p) by
    funext b
    split_ifs with hb
    · have hs : ∀ (g : QL.Tri (m + 1) → x.K) (t : Finset (QL.Tri (m + 1))),
          conj (D.ψ (∑ p ∈ t, g p) : ℂ) = ∏ p ∈ t, conj (D.ψ (g p) : ℂ) := fun g t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert p t hp ih => rw [Finset.sum_insert hp, Finset.prod_insert hp, AddChar.map_add_eq_mul, Circle.coe_mul, map_mul, ih]
      rw [hs]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [f, if_pos (hb p)]
      split_ifs <;> simp
    · obtain ⟨p, hp⟩ := not_forall.1 hb
      exact (Finset.prod_eq_zero (Finset.mem_univ p) (by simp [f, hp])).symm]
  rw [integral_fintype_prod_eq_prod]
  have val : ∀ p : QL.Tri (m + 1), ∫ a, f p a ∂D.dx = if p.1.1.val + 1 = p.1.2.val ∧ μ p.1.1 < μ p.1.2 then 0
      else (x.q : ℂ) ^ (μ p.1.2 - μ p.1.1) := by
    intro p
    by_cases hp : p.1.1.val + 1 = p.1.2.val
    · simp only [f, hp, if_true, true_and, char_int D hx]
      split_ifs <;> first | rfl | omega
    · simp only [f, hp, if_false, false_and, one_int D hx]
  simp only [val]
  split_ifs with ha
  · rw [← tri_sum]
    have : ∀ p : QL.Tri (m + 1), ¬ (p.1.1.val + 1 = p.1.2.val ∧ μ p.1.1 < μ p.1.2) :=
      fun p h => absurd (ha p.2.le) (not_le.2 h.2)
    simp only [this, if_false]
    have qc : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := q1 x; intro e; simp [e] at this; linarith)
    exact (Finset.induction_on (motive := fun t : Finset (QL.Tri (m + 1)) =>
      ∏ p ∈ t, (x.q : ℂ) ^ (μ p.1.2 - μ p.1.1) = (x.q : ℂ) ^ (∑ p ∈ t, (μ p.1.2 - μ p.1.1))) Finset.univ (by simp)
      fun p t hp ih => by rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, zpow_add₀ qc])
  · rw [Fin.antitone_iff_succ_le] at ha
    obtain ⟨i, hi⟩ := not_forall.1 ha
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩) ?_
    rw [if_pos]
    exact ⟨by simp, not_le.1 hi⟩

end ArtinGaloisProofs.SplitUnramifiedVector
