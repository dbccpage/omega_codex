import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {W : Subring (Ainf p)} {u : Fl p}

def BreuilKisinImageInTilt (W : Subring (Ainf p)) (u : Fl p) : Subring (Fl p) := (BreuilKisinRingClosure W u).map c0

theorem mem_breuilKisinImageInTilt_iff {y : Fl p} : y ∈ BreuilKisinImageInTilt W u ↔ ∃ Y ∈ BreuilKisinRingClosure W u, c0 Y = y := Subring.mem_map

theorem tiltNorm_le_one₄ (x : Fl p) : nF x ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (PreTilt.untilt x).2

theorem eq_zero_of_pow_fixed_of_tiltNorm_lt_one {x : Fl p} (h : ∃ n, 0 < n ∧ x ^ p ^ n = x) (hx : nF x < 1) : x = 0 := by
  obtain ⟨n, hn, e⟩ := h
  rw [← (fl1.pi0_fix x n hn e).1]; exact pi0_small fl1 hx

theorem tiltNorm_eq_one_of_pow_fixed_of_ne_zero {x : Fl p} (h : ∃ n, 0 < n ∧ x ^ p ^ n = x) (hx : x ≠ 0) : nF x = 1 :=
  le_antisymm (tiltNorm_le_one₄ x) (not_lt.1 fun h' => hx (eq_zero_of_pow_fixed_of_tiltNorm_lt_one h h'))

theorem tiltNorm_add_eq_one {a b : Fl p} (ha : nF a = 1) (hb : nF b < 1) : nF (a + b) = 1 := by
  refine le_antisymm (tiltNorm_le_one₄ _) (not_lt.1 fun h => ?_)
  have := fl1.add (a + b) (-b)
  rw [add_neg_cancel_right, fl1.neg] at this
  exact absurd (this.trans_lt (max_lt h hb)) (by rw [ha]; exact lt_irrefl 1)

variable (hW : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero u)
include hW

theorem exists_pow_fixed_zerothCoeff {w : Ainf p} (hw : w ∈ W) : ∃ n, 0 < n ∧ c0 w ^ p ^ n = c0 w :=
  ((hW.eq w).1 hw 0).1

theorem W_inv {w : Ainf p} (hw : w ∈ W) (hu : IsUnit w) : ∃ w' ∈ W, w * w' = 1 := by
  obtain ⟨w', e⟩ := hu.exists_right_inv
  refine ⟨w', (hW.eq _).2 fun i => ⟨?_, fun g hg => ?_⟩, e⟩
  · have e1 : piA p w' = w' := by
      have := congrArg (piA p) e
      rw [map_mul, map_one, hW.pi hw] at this
      calc piA p w' = (w' * w) * piA p w' := by rw [mul_comm w' w, e, one_mul]
        _ = w' * (w * piA p w') := by ring
        _ = w' := by rw [this, mul_one]
    have : w'.coeff i = pi0 p (w'.coeff i) := by
      conv_lhs => rw [← e1]
      rfl
    obtain ⟨n, hn, h⟩ := (fl1.pi0 (w'.coeff i)).2
    exact ⟨n, hn, by rw [this]; exact h⟩
  · have e1 : σA g w' = w' := by
      have := congrArg (σA g) e
      rw [map_mul, map_one, hW.σ hw hg] at this
      calc σA g w' = (w' * w) * σA g w' := by rw [mul_comm w' w, e, one_mul]
        _ = w' * (w * σA g w') := by ring
        _ = w' := by rw [this, mul_one]
    conv_rhs => rw [← e1]
    rfl

include hv

theorem exists_decomp_of_mul_mem_SS {Y wY yY wi : Ainf p} (hY : Y ∈ BreuilKisinRingClosure W u) (hwY : wY ∈ W) (hyY : yY ∈ BreuilKisinRingClosure W u)
    (eY : Y = wY + tm u * yY) (hwi : wi ∈ W) (ewi : wY * wi = 1) (x : Ainf p) (hx : x * Y ∈ BreuilKisinRingClosure W u) :
    ∃ w ∈ W, ∃ y, y * Y ∈ BreuilKisinRingClosure W u ∧ x = w + tm u * y := by
  obtain ⟨wZ, hwZ, z', hz', eZ⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hx
  refine ⟨wZ * wi, mul_mem hwZ hwi, (z' - x * yY) * wi, ?_, ?_⟩
  · have : (z' - x * yY) * wi * Y = wi * (z' * Y - x * Y * yY) := by ring
    rw [this]
    exact mul_mem (mem_closedAdjoin_of_mem hwi) (sub_mem (mul_mem hz' hY) (mul_mem hx hyY))
  · have e1 : x * wY = wZ + tm u * (z' - x * yY) := by
      have h2 : x * Y = x * wY + tm u * (x * yY) := by rw [eY]; ring
      linear_combination eZ.symm.trans h2 |>.symm
    calc x = x * (wY * wi) := by rw [ewi, mul_one]
      _ = (x * wY) * wi := by ring
      _ = _ := by rw [e1]; ring

theorem exists_inv_mem_of_tiltNorm_zerothCoeff_eq_one {Y : Ainf p} (hY : Y ∈ BreuilKisinRingClosure W u) (hu : nF (c0 Y) = 1) : ∃ Y' ∈ BreuilKisinRingClosure W u, Y * Y' = 1 := by
  obtain ⟨x0, e0⟩ := ((A_unit Y).2 ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 hu)).exists_right_inv
  obtain ⟨wY, hwY, yY, hyY, eY⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hY
  have nw : nF (c0 wY) = 1 := by
    by_contra h
    have h1 : nF (c0 wY) < 1 := lt_of_le_of_ne (tiltNorm_le_one₄ _) h
    have h2 : nF (u * c0 yY) < 1 := by rw [fl1.mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (tiltNorm_pos hv.ne).le hv.lt (tiltNorm_le_one₄ _)
    have := fl1.add (c0 wY) (u * c0 yY)
    rw [show c0 wY + u * c0 yY = c0 Y by rw [eY, map_add, map_mul, coeffZero_teichmuller]] at this
    exact absurd (this.trans_lt (max_lt h1 h2)) (by rw [hu]; exact lt_irrefl 1)
  obtain ⟨wi, hwi, ewi⟩ := W_inv hW hwY ((A_unit wY).2 ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 nw))
  have h0 : x0 * Y ∈ BreuilKisinRingClosure W u := by rw [mul_comm, e0]; exact one_mem _
  exact ⟨x0, coind' hW hv (T := {x | x * Y ∈ BreuilKisinRingClosure W u})
    (fun x hx => exists_decomp_of_mul_mem_SS hW hv hY hwY hyY eY hwi ewi x hx) h0, e0⟩

theorem mem_specialFibre_of_mul_mem {y z : Fl p} (hy : y ∈ BreuilKisinImageInTilt W u) (e : y = u * z) : z ∈ BreuilKisinImageInTilt W u := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  obtain ⟨w, hw, Y1, hY1, eY⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hY
  have e1 : c0 Y = c0 w + u * c0 Y1 := by rw [eY, map_add, map_mul, coeffZero_teichmuller]
  have w0 : c0 w = 0 := by
    refine eq_zero_of_pow_fixed_of_tiltNorm_lt_one (exists_pow_fixed_zerothCoeff hW hw) ?_
    have : c0 w = u * (z - c0 Y1) := by linear_combination e1.symm.trans e
    rw [this, fl1.mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (tiltNorm_pos hv.ne).le hv.lt (tiltNorm_le_one₄ _)
  have : z = c0 Y1 := mul_left_cancel₀ hv.ne (by rw [← e, e1, w0, zero_add])
  exact mem_breuilKisinImageInTilt_iff.2 ⟨Y1, hY1, this.symm⟩

theorem mem_specialFibre_of_pow_mul_mem {y z : Fl p} (hy : y ∈ BreuilKisinImageInTilt W u) (n : ℕ) (e : y = u ^ n * z) : z ∈ BreuilKisinImageInTilt W u := by
  induction n generalizing y with
  | zero => rw [pow_zero, one_mul] at e; exact e ▸ hy
  | succ n ih => exact ih (mem_specialFibre_of_mul_mem hW hv hy (by rw [e, pow_succ]; ring)) rfl

theorem specialFibre_exists_inv_of_not_dvd {z : Fl p} (hz : z ∈ BreuilKisinImageInTilt W u) (hn : ¬ u ∣ z) : ∃ w ∈ BreuilKisinImageInTilt W u, z * w = 1 := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hz
  obtain ⟨w, hw, Y1, hY1, eY⟩ := exists_eq_add_tm_mul_of_mem_SS hW hv hY
  have e1 : c0 Y = c0 w + u * c0 Y1 := by rw [eY, map_add, map_mul, coeffZero_teichmuller]
  have w0 : c0 w ≠ 0 := fun h => hn ⟨c0 Y1, by rw [e1, h, zero_add]⟩
  have h1 : nF (c0 Y) = 1 := by
    rw [e1]; refine tiltNorm_add_eq_one (tiltNorm_eq_one_of_pow_fixed_of_ne_zero (exists_pow_fixed_zerothCoeff hW hw) w0) ?_
    rw [fl1.mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (tiltNorm_pos hv.ne).le hv.lt (tiltNorm_le_one₄ _)
  obtain ⟨Y', hY', e⟩ := exists_inv_mem_of_tiltNorm_zerothCoeff_eq_one hW hv hY h1
  exact ⟨c0 Y', mem_breuilKisinImageInTilt_iff.2 ⟨Y', hY', rfl⟩, by rw [← map_mul, e, map_one]⟩

theorem specialFibre_exists_eq_pow_mul_not_dvd {y : Fl p} (hy : y ∈ BreuilKisinImageInTilt W u) (h0 : y ≠ 0) :
    ∃ (n : ℕ) (z : Fl p), z ∈ BreuilKisinImageInTilt W u ∧ ¬ u ∣ z ∧ y = u ^ n * z := by
  classical
  have ex : ∃ n, ¬ u ^ (n + 1) ∣ y := by
    by_contra h; push_neg at h
    exact h0 (FreenessAndGeneration.haus_v hv.lt fun n => match n with | 0 => by simp | n + 1 => h n)
  let n := Nat.find ex
  have hn : ¬ u ^ (n + 1) ∣ y := Nat.find_spec ex
  have hd : u ^ n ∣ y := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have := Nat.find_min ex (show m < n by omega)
      push_neg at this; rwa [hm]
  obtain ⟨z, hz⟩ := hd
  refine ⟨n, z, mem_specialFibre_of_pow_mul_mem hW hv hy n hz, fun ⟨c, hc⟩ => hn ⟨c, by rw [hz, hc, pow_succ]; ring⟩, hz⟩

theorem self_mem_breuilKisinImageInTilt : u ∈ BreuilKisinImageInTilt W u := mem_breuilKisinImageInTilt_iff.2 ⟨tm u, teichmuller_mem_closedAdjoin, coeffZero_teichmuller u⟩

theorem u_not_unit : ¬ IsUnit (⟨u, self_mem_breuilKisinImageInTilt hW hv⟩ : BreuilKisinImageInTilt W u) := fun h => by
  have := (integerTilt_isUnit_iff_tiltNorm_eq_one u).1 (h.map (BreuilKisinImageInTilt W u).subtype)
  exact absurd hv.lt (by rw [this]; exact lt_irrefl 1)

theorem specialFibre_exists_associated_pow {y : BreuilKisinImageInTilt W u} (h0 : y ≠ 0) : ∃ n, Associated ((⟨u, self_mem_breuilKisinImageInTilt hW hv⟩ : BreuilKisinImageInTilt W u) ^ n) y := by
  obtain ⟨n, z, hz, hn, e⟩ := specialFibre_exists_eq_pow_mul_not_dvd hW hv y.2 (fun h => h0 (Subtype.ext h))
  obtain ⟨w, hw, ew⟩ := specialFibre_exists_inv_of_not_dvd hW hv hz hn
  refine ⟨n, ⟨⟨⟨z, hz⟩, ⟨w, hw⟩, Subtype.ext ew, Subtype.ext (by rw [mul_comm]; exact ew)⟩, Subtype.ext ?_⟩⟩
  simp [e]

omit hW hv in
theorem tiltNorm_pow₄ (x : Fl p) (k : ℕ) : nF (x ^ k) = nF x ^ k := by
  induction k with
  | zero => simp [(integerTilt_isUnit_iff_tiltNorm_eq_one 1).1 isUnit_one]
  | succ k ih => rw [pow_succ, fl1.mul, ih, pow_succ]

theorem u_irr : Irreducible (⟨u, self_mem_breuilKisinImageInTilt hW hv⟩ : BreuilKisinImageInTilt W u) := by
  refine ⟨u_not_unit hW hv, fun a b e => ?_⟩
  have a0 : a ≠ 0 := by rintro rfl; exact hv.ne (congrArg Subtype.val (e.trans (zero_mul b)))
  have b0 : b ≠ 0 := by rintro rfl; exact hv.ne (congrArg Subtype.val (e.trans (mul_zero a)))
  obtain ⟨m, ⟨x, hx⟩⟩ := specialFibre_exists_associated_pow hW hv a0
  obtain ⟨n, ⟨y, hy⟩⟩ := specialFibre_exists_associated_pow hW hv b0
  have key : a * b = (⟨u, self_mem_breuilKisinImageInTilt hW hv⟩ : BreuilKisinImageInTilt W u) ^ (m + n) * ↑(x * y) := by
    rw [← hx, ← hy, Units.val_mul, pow_add]; ring
  have hu : nF (((x * y : (BreuilKisinImageInTilt W u)ˣ) : BreuilKisinImageInTilt W u) : Fl p) = 1 :=
    (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 ((Units.isUnit (x * y)).map (BreuilKisinImageInTilt W u).subtype)
  have nv := congrArg (fun t : BreuilKisinImageInTilt W u => nF (t : Fl p)) (e.trans key)
  simp only [Subring.coe_mul, Subring.coe_pow] at nv
  rw [fl1.mul, hu, mul_one] at nv
  have hmn : m + n = 1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : m + n = 0 := by omega
      rw [this, pow_zero, (integerTilt_isUnit_iff_tiltNorm_eq_one 1).1 isUnit_one] at nv
      exact absurd hv.lt (by rw [nv]; exact lt_irrefl 1)
    · have hp : 0 < nF u := tiltNorm_pos hv.ne
      have : nF (u ^ (m + n)) < nF u := by
        rw [tiltNorm_pow₄]
        exact pow_lt_self_of_lt_one₀ hp hv.lt (by omega)
      exact absurd nv (ne_of_lt this).symm
  rcases Nat.eq_zero_or_pos m with h | h
  · left; rw [← hx, h, pow_zero, one_mul]; exact Units.isUnit _
  · right; rw [← hy, show n = 0 by omega, pow_zero, one_mul]; exact Units.isUnit _

theorem specialFibre_isDiscreteValuationRing : IsDiscreteValuationRing (BreuilKisinImageInTilt W u) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, u_irr hW hv, fun h0 => specialFibre_exists_associated_pow hW hv h0⟩

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
