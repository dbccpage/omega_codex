import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.RelativeIndex
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.TorusFixedFlags
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.InducedTraceFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ}

def up (n : ℕ) : Fin n → Fin n → Prop := fun a b => a < b

theorem up_sh (n : ℕ) : IsTransitiveUpperPositions (up n) := ⟨fun _ _ h => h, fun _ _ _ h h' => lt_trans h h'⟩

theorem mem_Kc_of_le_sub_one {M : ℕ} (hM : 1 ≤ M) {g : GL (Fin n) x.K} (h : EntriesValuationLe₄ (M : ℤ) (g.val - 1)) : g ∈ PrincipalCongruenceSubgroup₈ M := by
  have h0 : EntriesValuationLe₄ 0 g.val := by simpa using (h.mono (Int.natCast_nonneg M)).add EntriesValuationLe₄.one
  have hd : Valued.v g.val.det = 1 := by
    have h1 := v_det_congr (Y := (1 : Matrix (Fin n) (Fin n) x.K)) (a := (M : ℤ))
      (fun i j => (h0 i j).trans valuationPower_zero.le) (fun i j => (EntriesValuationLe₄.one i j).trans valuationPower_zero.le) (fun i j => by simpa using h i j)
    rw [Matrix.det_one] at h1
    exact v_one_of hM h1
  have hk := K0_of (fun i j => (h0 i j).trans valuationPower_zero.le) hd
  exact ⟨(mem_K0.1 hk).1, (mem_K0.1 hk).2, h⟩

variable {ϖ : x.Kˣ}

def tt (ϖ : x.Kˣ) (m : Fin n → ℤ) : GL (Fin n) x.K := dg fun i => ϖ ^ m i

theorem v_conj (hu : RamanujanSelberg.Unif x.v ϖ) (m : Fin n → ℤ) (g : GL (Fin n) x.K) (a b : Fin n) :
    Valued.v (((tt ϖ m)⁻¹ * g * tt ϖ m).val a b) = ee (m b - m a) * Valued.v (g.val a b) := by
  have e : ((tt ϖ m)⁻¹ * g * tt ϖ m).val a b = ((ϖ ^ (-m a) : x.Kˣ) : x.K) * g.val a b * ((ϖ ^ m b : x.Kˣ) : x.K) := by
    simp [tt, diagonalUnit_inv₆, diagonalGL_val₆, Matrix.diagonal_mul, Matrix.mul_diagonal, _root_.zpow_neg]
  rw [e, map_mul, map_mul, valuation_uniformizer_zpow₃ hu, valuation_uniformizer_zpow₃ hu, mul_right_comm, valuationPower_mul]
  congr 2; omega

theorem conj_diag (m : Fin n → ℤ) (g : GL (Fin n) x.K) (a : Fin n) :
    ((tt ϖ m)⁻¹ * g * tt ϖ m).val a a = g.val a a := by
  have h : ((ϖ ^ m a : x.Kˣ) : x.K) ≠ 0 := Units.ne_zero _
  rw [Units.val_zpow_eq_zpow_val] at h
  simp [tt, diagonalUnit_inv₆, diagonalGL_val₆, Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp

theorem conj_mem_principalCongruenceSubgroup (hu : RamanujanSelberg.Unif x.v ϖ) {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} {g : GL (Fin n) x.K}
    (h : ∀ a b, a ≠ b → Valued.v (g.val a b) ≤ ee ((M : ℤ) + m a - m b))
    (hd : ∀ a, Valued.v (g.val a a - 1) ≤ ee M) : (tt ϖ m)⁻¹ * g * tt ϖ m ∈ PrincipalCongruenceSubgroup₈ M := by
  refine mem_Kc_of_le_sub_one hM fun a b => ?_
  rw [Matrix.sub_apply]
  by_cases hab : a = b
  · subst hab
    rw [conj_diag, Matrix.one_apply_eq]; exact hd a
  · rw [Matrix.one_apply_ne hab, sub_zero, v_conj hu]
    refine (mul_le_mul' le_rfl (h a b hab)).trans ?_
    rw [valuationPower_mul, valuationPower_le_iff]; omega

theorem Hs_m_le {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {m : Fin n → ℤ} (hm : StrictAnti m) :
    ShiftedLevelSubgroup (x := x) Q hQ M m ≤ ShiftedLevelSubgroup Q hQ M 0 := fun g (hg : HasShiftedLevelShape Q M m g.val) =>
  ⟨hg.1, hg.2.1, fun a b h => (hg.2.2 a b h).trans (valuationPower_le_iff.2 (by have := hm (hQ.lt a b h); simp; omega))⟩

theorem Gt_conj (hu : RamanujanSelberg.Unif x.v ϖ) {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} {g : GL (Fin n) x.K}
    (hg : g ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m) : (tt ϖ m)⁻¹ * g * tt ϖ m ∈ PrincipalCongruenceSubgroup₈ M := by
  have hg' : HasShiftedLevelShape (up n) M m g.val := hg
  refine conj_mem_principalCongruenceSubgroup hu hM (fun a b hab => ?_) fun a => ?_
  · by_cases h : a < b
    · exact hg'.2.2 a b h
    · rw [hg'.2.1 a b hab h]; simp
  · rw [hg'.1, sub_self]; simp

theorem clear_t (hu : RamanujanSelberg.Unif x.v ϖ) {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} (hm : StrictAnti m)
    {g : GL (Fin n) x.K} (hg : g ∈ PrincipalCongruenceSubgroup₈ M) :
    ∃ a ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0, (tt ϖ m)⁻¹ * (a⁻¹ * g) * tt ϖ m ∈ PrincipalCongruenceSubgroup₈ M := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ a b : Fin n, m a - m b ≤ T :=
    ⟨(Finset.univ : Finset (Fin n × Fin n)).sup fun p => (m p.1 - m p.2).toNat, fun a b => by
      have := Finset.le_sup (f := fun p : Fin n × Fin n => (m p.1 - m p.2).toNat) (Finset.mem_univ (a, b))
      simp only at this; omega⟩
  obtain ⟨a, ha, hc, hb⟩ := clear (up_sh n) hM hg T
  refine ⟨a, ha, conj_mem_principalCongruenceSubgroup hu hM (fun p q hpq => ?_) fun p => by simpa using hc.2.2 p p⟩
  by_cases h : p < q
  · refine (hb p q h).trans (valuationPower_le_iff.2 ?_)
    have := hT p q; omega
  · have h' : q < p := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hpq)
    have h1 := hc.2.2 p q
    rw [Matrix.sub_apply, Matrix.one_apply_ne hpq, sub_zero] at h1
    exact h1.trans (valuationPower_le_iff.2 (by have := hm h'; omega))

def T0 (x : LocalCorrespondence.LF) (n : ℕ) : Subgroup (Fin n → x.Kˣ) where
  carrier := {d | ∀ i, Valued.v (d i : x.K) = 1}
  one_mem' := fun i => by simp
  mul_mem' := fun {d e} hd he i => by simp [hd i, he i]
  inv_mem' := fun {d} hd i => by simp [Units.val_inv_eq_inv_val, hd i]

def T1 (x : LocalCorrespondence.LF) (n M : ℕ) (hM : 1 ≤ M) : Subgroup (Fin n → x.Kˣ) where
  carrier := {d | ∀ i, Valued.v ((d i : x.K) - 1) ≤ ee M}
  one_mem' := fun i => by simp
  mul_mem' := fun {d e} hd he i => by
    rw [show (((d * e) i : x.Kˣ) : x.K) - 1 = (d i : x.K) * ((e i : x.K) - 1) + ((d i : x.K) - 1) by simp; ring]
    refine Valuation.map_add_le _ ?_ (hd i)
    rw [map_mul, v_one_of hM (hd i), one_mul]; exact he i
  inv_mem' := fun {d} hd i => by
    rw [show ((d⁻¹ i : x.Kˣ) : x.K) - 1 = -(((d i : x.K))⁻¹ * ((d i : x.K) - 1)) by
        rw [Pi.inv_apply, Units.val_inv_eq_inv_val]; field_simp [(d i).ne_zero]; ring,
      Valuation.map_neg, map_mul, map_inv₀, v_one_of hM (hd i), inv_one, one_mul]
    exact hd i

theorem T1_le {M : ℕ} (hM : 1 ≤ M) : T1 x n M hM ≤ T0 x n := fun _ hd i => v_one_of hM (hd i)

theorem dg_mem_Kc_zero {d : Fin n → x.Kˣ} (hd : d ∈ T0 x n) : dg d ∈ PrincipalCongruenceSubgroup₈ 0 := by
  refine K0_of (fun a b => ?_) (by rw [diagonalGL_val₆, Matrix.det_diagonal, map_prod]; simp [show ∀ i, _ from hd])
  rw [diagonalGL_val₆, Matrix.diagonal_apply]; split_ifs <;> simp [show ∀ i, _ from hd]

theorem dg_mem_Kc {M : ℕ} (hM : 1 ≤ M) {d : Fin n → x.Kˣ} (hd : d ∈ T1 x n M hM) : dg d ∈ PrincipalCongruenceSubgroup₈ M := by
  refine mem_Kc_of_le_sub_one hM fun a b => ?_
  rw [diagonalGL_val₆, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rw [Matrix.one_apply_eq]; exact hd a
  · rw [Matrix.one_apply_ne h, sub_zero]; simp

theorem dg_conj_mem_Hs {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M : ℕ} {e : Fin n → ℤ} {d : Fin n → x.Kˣ}
    (hd : d ∈ T0 x n) {g : GL (Fin n) x.K} (hg : g ∈ ShiftedLevelSubgroup Q hQ M e) : dg d * g * (dg d)⁻¹ ∈ ShiftedLevelSubgroup Q hQ M e := by
  have hg' : HasShiftedLevelShape Q M e g.val := hg
  have he : ∀ a b, (dg d * g * (dg d)⁻¹).val a b = (d a : x.K) * g.val a b * (d b : x.K)⁻¹ := fun a b => by
    simp [diagonalUnit_inv₆, diagonalGL_val₆, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine ⟨fun a => ?_, fun a b hab hn => ?_, fun a b h => ?_⟩
  · rw [he, hg'.1, mul_one, mul_inv_cancel₀ (d a).ne_zero]
  · rw [he, hg'.2.1 a b hab hn, mul_zero, zero_mul]
  · rw [he, map_mul, map_mul, map_inv₀, hd a, hd b, one_mul, inv_one, mul_one]; exact hg'.2.2 a b h

variable (ϖ) in
def InDoubleCosetSupport (M : ℕ) (m : Fin n → ℤ) (g : GL (Fin n) x.K) (d : Fin n → x.Kˣ) : Prop :=
  d ∈ T0 x n ∧ ∃ q ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0, ∃ u ∈ PrincipalCongruenceSubgroup₈ M, g = dg d * q * tt ϖ m * u

theorem doubleCoset_decomposition_unique (hu : RamanujanSelberg.Unif x.v ϖ) {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} {d d' : Fin n → x.Kˣ}
    {q q' u u' : GL (Fin n) x.K} (hq : q ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0) (hq' : q' ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0)
    (hu1 : u ∈ PrincipalCongruenceSubgroup₈ M) (hu2 : u' ∈ PrincipalCongruenceSubgroup₈ M) (e : dg d * q * tt ϖ m * u = dg d' * q' * tt ϖ m * u') :
    d⁻¹ * d' ∈ T1 x n M hM ∧ (d = d' → q⁻¹ * q' ∈ ShiftedLevelSubgroup (up n) (up_sh n) M m) := by
  set X := q⁻¹ * ((dg d)⁻¹ * dg d') * q' with hX
  have h1 : (tt ϖ m)⁻¹ * X * tt ϖ m ∈ PrincipalCongruenceSubgroup₈ M := by
    have : (tt ϖ m)⁻¹ * X * tt ϖ m = u * u'⁻¹ := by
      rw [hX, show u * u'⁻¹ = (dg d * q * tt ϖ m)⁻¹ * (dg d * q * tt ϖ m * u) * u'⁻¹ by group, e]; group
    rw [this]; exact mul_mem hu1 (inv_mem hu2)
  have hB : ∀ {q : GL (Fin n) x.K}, q ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0 → q ∈ BorelSubgroup₂ ∧ ∀ a, q.val a a = 1 := fun h =>
    ⟨Hs_Bor _ h, fun a => (show HasShiftedLevelShape (up n) M 0 _ from h).1 a⟩
  have hXd : ∀ a, X.val a a = ((d⁻¹ * d') a : x.Kˣ) := fun a => by
    have hD : (dg d)⁻¹ * dg d' ∈ BorelSubgroup₂ := mul_mem (inv_mem (dg_mem_Bor d)) (dg_mem_Bor d')
    rw [hX, BorelSubgroup₂.diag_mul (mul_mem (inv_mem (hB hq).1) hD) (hB hq').1, BorelSubgroup₂.diag_mul (inv_mem (hB hq).1) hD,
      (hB hq').2, (hB (inv_mem hq)).2, mul_one, one_mul]
    simp [diagonalUnit_inv₆, diagonalGL_val₆, Matrix.diagonal_mul]
  refine ⟨fun a => ?_, fun hd => ?_⟩
  · have := h1.2.2 a a
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    rwa [conj_diag, hXd] at this
  · subst hd
    have hq2 : q⁻¹ * q' ∈ ShiftedLevelSubgroup (up n) (up_sh n) M 0 := mul_mem (inv_mem hq) hq'
    rw [show X = q⁻¹ * q' by rw [hX, inv_mul_cancel, mul_one]] at h1
    have h0 : HasShiftedLevelShape (up n) M 0 (q⁻¹ * q').val := hq2
    refine ⟨h0.1, h0.2.1, fun a b hab => ?_⟩
    have h2 := h1.2.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hab), sub_zero, v_conj hu] at h2
    have h3 := mul_le_mul' (le_refl (ee (m a - m b))) h2
    rw [← mul_assoc, valuationPower_mul, valuationPower_mul, show m a - m b + (m b - m a) = 0 by omega, valuationPower_zero, one_mul] at h3
    exact h3.trans (valuationPower_le_iff.2 (by omega))

theorem inDoubleCosetSupport_mul_mul (hu : RamanujanSelberg.Unif x.v ϖ) {M : ℕ} (hM : 1 ≤ M) {m : Fin n → ℤ} (hm : StrictAnti m)
    {g u1 u2 : GL (Fin n) x.K} {d : Fin n → x.Kˣ} (h : InDoubleCosetSupport ϖ M m g d) (h1 : u1 ∈ PrincipalCongruenceSubgroup₈ M) (h2 : u2 ∈ PrincipalCongruenceSubgroup₈ M) :
    InDoubleCosetSupport ϖ M m (u1 * g * u2) d := by
  obtain ⟨hd, q, hq, u, hu', rfl⟩ := h
  have hg : (dg d)⁻¹ * u1 * dg d * q ∈ PrincipalCongruenceSubgroup₈ M := by
    refine mul_mem ?_ (shapeSubgroup_le_principalCongruenceSubgroup _ M hq)
    simpa using conj_mem_Kc (inv_mem (dg_mem_Kc_zero hd)) h1
  obtain ⟨a, ha, hc⟩ := clear_t hu hM hm hg
  exact ⟨hd, a, ha, _, mul_mem (mul_mem hc hu') h2, by group⟩

end ArtinGaloisProofs.loctrin
