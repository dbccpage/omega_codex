import Gln.AbelianVarieties.EllipticCurves.VeluSum
import Gln.AbelianVarieties.EllipticCurves.InvariantDifferential

namespace Map
open WeierstrassCurve Polynomial
open scoped Classical
variable {k : Type*} [Field k] {W : WeierstrassCurve k}

def Abscissa (Q : W.toAffine.Point) (a b : k) : Prop :=
  if Q = 0 then a ≠ 0 ∧ b = 0 else b ≠ 0 ∧ a = xc Q * b

lemma abscissa_double {P : W.toAffine.Point} (hP : P ≠ 0) :
    Abscissa (P + P) (xc P ^ 4 - W.b₄ * xc P ^ 2 - 2 * W.b₆ * xc P - W.b₈)
      (4 * xc P ^ 3 + W.b₂ * xc P ^ 2 + 2 * W.b₄ * xc P + W.b₆) := by
  have hy := veluGy_eq_zero_iff hP
  rw [two_nsmul] at hy
  have e₁ : xc P ^ 4 - W.b₄ * xc P ^ 2 - 2 * W.b₆ * xc P - W.b₈ = veluGx P *
      (veluGx P - W.a₁ * veluGy P) - veluGy P ^ 2 * (2 * xc P + W.a₂) := by
    rw [veluGx, veluGy, b₄, b₆, b₈]
    linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * xc P) * equation hP
  have e₂ : 4 * xc P ^ 3 + W.b₂ * xc P ^ 2 + 2 * W.b₄ * xc P + W.b₆ = veluGy P ^ 2 := by
    rw [veluGy, b₂, b₄, b₆]
    linear_combination -4 * equation hP
  rw [e₁, e₂, Abscissa]
  clear e₁ e₂
  split_ifs with h
  · grind [veluGx_ne_zero_or_veluGy_ne_zero hP]
  · obtain ⟨l, -, -, h₂, h₃⟩ := chord' hP (neg_ne_zero.2 h) hP (by abel)
    rw [xCoord_neg₆] at h₂ h₃
    grind

lemma abscissa_add {P Q : W.toAffine.Point} (hP : P ≠ 0) {a b : k} (h : Abscissa Q a b) :
    ∃ c d e f, Abscissa (Q + P) c d ∧ Abscissa (Q - P) e f ∧ (a - xc P * b) ^ 2 = d * f ∧
      2 * a * xc P * (a + xc P * b) + W.b₂ * a * b * xc P + W.b₄ * b * (a + xc P * b) +
        W.b₆ * b ^ 2 = d * e + c * f ∧
      a ^ 2 * xc P ^ 2 - W.b₄ * a * b * xc P - W.b₆ * b * (a + xc P * b) - W.b₈ * b ^ 2 =
        c * e := by
  obtain rfl | hQ := eq_or_ne Q 0
  · obtain ⟨ha, rfl⟩ : a ≠ 0 ∧ b = 0 := by simpa [Abscissa] using h
    exact ⟨xc P * a, a, xc P * a, a, by simpa [Abscissa, hP], by simpa [Abscissa, hP], by ring,
      by ring, by ring⟩
  obtain ⟨hb, rfl⟩ : b ≠ 0 ∧ a = xc Q * b := by simpa [Abscissa, hQ] using h
  by_cases hx : xc Q = xc P
  · obtain rfl | rfl := eq_or_eq_neg hQ hP hx
    · exact ⟨_, _, b ^ 2, 0, abscissa_double hP, by simpa [Abscissa], by ring, by ring, by ring⟩
    · refine ⟨b ^ 2, 0, _, _, by simpa [Abscissa],
        sub_eq_add_neg (-P) P ▸ abscissa_double hQ, ?_, ?_, ?_⟩ <;> rw [xCoord_neg₆] <;> ring
  have h₁ : Q + P ≠ 0 := fun e => hx (by rw [eq_neg_of_add_eq_zero_left e, xCoord_neg₆])
  have h₂ : Q - P ≠ 0 := fun e => hx (by rw [sub_eq_zero.1 e])
  have key {P : W.toAffine.Point} (hP : P ≠ 0) (h : Q + P ≠ 0) : (xc Q - xc P) ^ 2 * xc (Q + P) =
      (xc Q - xc P) * ((xc Q - xc P) * xc P + veluGx P) + (yc Q - yc P) * veluGy P := by
    obtain ⟨l, e₁, -, -, e₂⟩ := chord' hQ (neg_ne_zero.2 h) hP (by abel)
    rw [xCoord_neg₆] at e₂
    linear_combination (xc Q - xc P) * e₂ - veluGy P * e₁
  have e₁ := key hP h₁
  have e₂ := key (neg_ne_zero.2 hP) (sub_eq_add_neg Q P ▸ h₂)
  have hd := mul_ne_zero hb (sub_ne_zero.2 hx)
  have e₃ := congr($e₁ * $e₂)
  simp only [← sub_eq_add_neg, veluGx, veluGy, xCoord_neg₆, yCoord_neg hP] at e₁ e₂ e₃
  refine ⟨_, _, _, _, (if_neg h₁).mpr ⟨hd, rfl⟩, (if_neg h₂).mpr ⟨hd, rfl⟩, by ring, ?_,
    mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.2 hx)) ?_⟩ <;> simp only [b₂, b₄, b₆, b₈]
  · linear_combination -b ^ 2 * (e₁ + e₂ + 4 * equation hP)
  · linear_combination b ^ 2 * ((xc Q - xc P) ^ 2 * (W.a₁ ^ 2 + 4 * W.a₂ + 4 * xc Q + 4 * xc P) *
      equation hP + (2 * yc P + W.a₁ * xc P + W.a₃) ^ 2 * (equation hQ - equation hP) - e₃)

lemma Abscissa.of_mul {Q R : W.toAffine.Point} {c d e f c' d' e' f' : k} (h : Abscissa Q c d)
    (hR : Abscissa R e f) (hR' : Abscissa R e' f') (h₁ : d * f = d' * f')
    (h₂ : d * e + c * f = d' * e' + c' * f') (h₃ : c * e = c' * e') : Abscissa Q c' d' := by
  unfold Abscissa at *
  split_ifs at * <;> grind

variable [W.IsElliptic] [IsAlgClosed k]

lemma isCoprime_of_abscissa {N D : k[X]} {φ : W.toAffine.Point → W.toAffine.Point}
    (h : ∀ P ≠ 0, Abscissa (φ P) (N.eval (xc P)) (D.eval (xc P))) : IsCoprime N D := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k N D).2 fun x => ?_
  obtain ⟨P, hP, rfl⟩ := exists_xCoord_eq (W := W) x
  have := h P hP
  unfold Abscissa at this
  split_ifs at this
  exacts [.inl this.1, .inr this.1]

theorem exists_mul_abscissa (m : ℕ) : ∃ N D : k[X], N.IsMonicOfDegree (m ^ 2) ∧
    (X * D).natDegree ≤ m ^ 2 ∧ (X * D).coeff (m ^ 2) = (m : k) ^ 2 ∧
    ∀ P : W.toAffine.Point, P ≠ 0 → Abscissa (m • P) (N.eval (xc P)) (D.eval (xc P)) := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp, by simp, by simp, by simp [Abscissa]⟩
  | one => exact ⟨X, 1, isMonicOfDegree_X k, by simp, by simp, by simp +contextual [Abscissa]⟩
  | more m ih' ih =>
  obtain ⟨N', D', hN', hD', hc', h'⟩ := ih'
  obtain ⟨N, D, hN, hD, hc, h⟩ := ih
  obtain ⟨u, v, huv⟩ := isCoprime_of_abscissa h'
  set A := (N - X * D) ^ 2 with hA
  set B := 2 * N * X * (N + X * D) + C W.b₂ * N * D * X + C W.b₄ * D * (N + X * D) +
    C W.b₆ * D ^ 2 with hB
  set Γ := N ^ 2 * X ^ 2 - C W.b₄ * N * D * X - C W.b₆ * D * (N + X * D) - C W.b₈ * D ^ 2 with hΓ
  have key (P : W.toAffine.Point) (hP : P ≠ 0) : ∃ c d e f, Abscissa ((m + 2) • P) c d ∧
      Abscissa (m • P) e f ∧ A.eval (xc P) = d * f ∧ B.eval (xc P) = d * e + c * f ∧
      Γ.eval (xc P) = c * e := by
    simpa [A, B, Γ, succ_nsmul] using abscissa_add hP (h P hP)
  have rel : A * N' ^ 2 - B * N' * D' + Γ * D' ^ 2 = 0 := Polynomial.funext fun x => by
    obtain ⟨P, hP, rfl⟩ := exists_xCoord_eq (W := W) x
    obtain ⟨c, d, e, f, -, h₁, h₂, h₃, h₄⟩ := key P hP
    have := h' P hP
    simp only [eval_add, eval_sub, eval_mul, eval_pow, h₂, h₃, h₄, eval_zero]
    unfold Abscissa at h₁ this
    split_ifs at h₁ this <;> grind
  obtain ⟨N'', hN''⟩ : N' ∣ Γ := (IsCoprime.pow_right (n := 2) ⟨u, v, huv⟩).dvd_of_dvd_mul_right
    ⟨B * D' - A * N', by linear_combination rel⟩
  have rel' : A * N' = D' * (B - N'' * D') := mul_left_cancel₀ hN'.monic.ne_zero (by
    linear_combination rel - D' ^ 2 * hN'')
  obtain ⟨D'', e₁, e₂⟩ : ∃ D'', A = D'' * D' ∧ B = D'' * N' + N'' * D' :=
    ⟨u * (B - N'' * D') + v * A, by linear_combination u * rel' - A * huv,
      by linear_combination -v * rel' - (B - N'' * D') * huv⟩
  have hD₀ : D.natDegree ≤ (m + 1) ^ 2 := by
    obtain rfl | h0 := eq_or_ne D 0
    · simp
    · exact ((Nat.le_succ _).trans_eq (natDegree_X_mul h0).symm).trans hD
  generalize hE : X * D = E at *
  have hn := hN.natDegree_eq
  have hm : m ^ 2 + (m + 2) ^ 2 = (m + 1) ^ 2 + (m + 1) ^ 2 + 2 := by ring
  have dΓ : Γ.IsMonicOfDegree ((m + 1) ^ 2 * 2 + 2) := by
    rw [show Γ = N ^ 2 * X ^ 2 + (-C W.b₄ * N * E - C W.b₆ * D * (N + E) - C W.b₈ * D ^ 2) by
      rw [hΓ, ← hE]; ring]
    refine ((hN.pow 2).mul (isMonicOfDegree_X_pow k 2)).add_right ?_
    compute_degree
    omega
  have dN : N''.IsMonicOfDegree ((m + 2) ^ 2) := by
    have := hN'.monic.of_mul_monic_left (hN'' ▸ dΓ.monic)
    have e := hN'.monic.natDegree_mul this
    rw [← hN'', dΓ.natDegree_eq, hN'.natDegree_eq] at e
    exact ⟨by linarith, this⟩
  obtain ⟨R, hR, e⟩ : ∃ R : k[X], R.natDegree < m ^ 2 + (m + 2) ^ 2 ∧
      N' * (X * D'') = C 2 * (N * (N + E)) * X ^ 2 - X * D' * N'' + R := by
    refine ⟨C W.b₂ * N * E * X + C W.b₄ * E * (N + E) + C W.b₆ * E * D, ?_, ?_⟩
    · compute_degree
      omega
    · rw [← hE] at hB ⊢
      rw [map_ofNat]
      linear_combination X * (hB - e₂)
  have hle : (X * D'').natDegree ≤ (m + 2) ^ 2 := by
    obtain h0 | h0 := eq_or_ne (X * D'') 0
    · simp [h0]
    have : (N' * (X * D'')).natDegree ≤ m ^ 2 + (m + 2) ^ 2 := by
      have := dN.natDegree_eq
      rw [e]
      generalize X * D' = E' at *
      compute_degree
      omega
    rw [hN'.monic.natDegree_mul' h0, hN'.natDegree_eq] at this
    omega
  refine ⟨N'', D'', dN, hle, ?_, fun P hP => ?_⟩
  · have e := congrArg (coeff · (m ^ 2 + (m + 2) ^ 2)) e
    simp only [coeff_add, coeff_sub, coeff_mul_add_eq_of_natDegree_le hN'.natDegree_eq.le hle,
      coeff_mul_add_eq_of_natDegree_le hD' dN.natDegree_eq.le, coeff_eq_zero_of_natDegree_lt hR] at e
    rw [hm, coeff_mul_X_pow,
      coeff_C_mul, coeff_mul_add_eq_of_natDegree_le hn.le
        ((natDegree_add_le ..).trans (max_le hn.le hD)), coeff_add, hc, hc',
      ((isMonicOfDegree_iff ..).1 hN).2, ((isMonicOfDegree_iff ..).1 hN').2,
      ((isMonicOfDegree_iff ..).1 dN).2] at e
    push_cast at e ⊢
    linear_combination e
  · obtain ⟨c, d, e, f, h₀, h₁, h₂, h₃, h₄⟩ := key P hP
    refine h₀.of_mul h₁ (h' P hP) ?_ ?_ ?_
    · rw [← h₂, e₁, eval_mul]
    · rw [← h₃, e₂, eval_add, eval_mul, eval_mul]
    · rw [← h₄, hN'', eval_mul, mul_comm]

lemma isRoot_iff {m : ℕ} {N D : k[X]} {Q : W.toAffine.Point} {x : k}
    (h : ∀ P : W.toAffine.Point, P ≠ 0 → Abscissa (m • P) (N.eval (xc P)) (D.eval (xc P)))
    (hQ : Q ≠ 0) : (N - C (xc Q) * D).eval x = 0 ↔ ∃ P, m • P = Q ∧ P ≠ 0 ∧ xc P = x := by
  rw [eval_sub, eval_C_mul]
  constructor
  · obtain ⟨P, hP, rfl⟩ := exists_xCoord_eq (W := W) x
    have := h P hP
    unfold Abscissa at this
    intro e
    split_ifs at this with h0
    · grind
    obtain e | e := eq_or_eq_neg h0 hQ (by grind)
    exacts [⟨P, e, hP, rfl⟩, ⟨-P, by simp [e], neg_ne_zero.2 hP, xCoord_neg₆ P⟩]
  · rintro ⟨P, rfl, hP, rfl⟩
    rw [((if_neg hQ).mp (h P hP)).2, sub_self]

omit [IsAlgClosed k] in
lemma isMonicOfDegree_sub {n : ℕ} (hn : 0 < n) {N D : k[X]} (hN : N.IsMonicOfDegree n)
    (hD : (X * D).natDegree ≤ n) (c : k) : (N - C c * D).IsMonicOfDegree n := by
  refine hN.sub ((natDegree_C_mul_le ..).trans_lt ?_)
  obtain rfl | h0 := eq_or_ne D 0
  · simpa
  · exact (natDegree_X_mul h0).symm.trans_le hD

theorem nsmul_surjective {m : ℕ} (hm : m ≠ 0) (Q : W.toAffine.Point) : ∃ P, m • P = Q := by
  obtain rfl | hQ := eq_or_ne Q 0
  · exact ⟨0, smul_zero _⟩
  obtain ⟨N, D, hN, hD, -, h⟩ := exists_mul_abscissa (W := W) m
  have hm' := pow_pos (Nat.pos_of_ne_zero hm) 2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.1
    (hm'.trans_eq (isMonicOfDegree_sub hm' hN hD (xc Q)).natDegree_eq.symm)).ne'
  exact ((isRoot_iff h hQ).1 hx).imp fun _ => And.left

section
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) [W.IsIntegral v.integer]
  {m : ℕ} (hm : v m = 1)
include hm

theorem bijective_nsmul_E₁ {Q : W.toAffine.Point} (hQ : Q ∈ E₁ W v) :
    (∃ P ∈ E₁ W v, m • P = Q) ∧ (m • Q = 0 → Q = 0) := by
  obtain rfl | h0 := eq_or_ne Q 0
  · exact ⟨⟨0, zero_mem _, smul_zero _⟩, fun _ => rfl⟩
  obtain ⟨N, D, hN, hD, hc, h⟩ := exists_mul_abscissa (W := W) m
  have m0 : (m : k) ≠ 0 := fun h => by simp [h] at hm
  have hm' : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero fun h => by simp [h] at hm) 2
  have key {Q : W.toAffine.Point} (h0 : Q ≠ 0) (H : ∀ P ∈ E₁ W v, m • P ≠ Q) :
      N - C (xc Q) * D ∈ liftsRing v.integer.subtype :=
    (IsAlgClosed.splits _).mem_lift_of_roots_mem_range (isMonicOfDegree_sub hm' hN hD _).monic _
      fun x hx => by
        obtain ⟨P, e, hP, rfl⟩ := (isRoot_iff h h0).1 (isRoot_of_mem_roots hx)
        exact ⟨⟨_, ((not_mem_E₁ v).1 fun h => H P h e).2⟩, rfl⟩
  have int (c : v.integer) : N - C c.1 * D ∈ liftsRing v.integer.subtype := by
    obtain ⟨R, hR, hx⟩ := exists_xCoord_eq (W := W) c
    exact hx ▸ key hR fun P hP e => (not_mem_E₁ v).2 ⟨hR, hx ▸ c.2⟩ (e ▸ nsmul_mem hP m)
  have hX : X ∈ liftsRing v.integer.subtype := X_mem_lifts _
  have hx := (hQ.resolve_left h0).not_ge
  refine ⟨by_contra fun H => hx ?_, fun e => (hx ?_).elim⟩
  · obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).1 ((lifts_iff_liftsRing ..).2
      (mul_mem hX (sub_mem (int 0) (key h0 (by simpa using H))))) (m ^ 2)
    have : xc Q * m ^ 2 ∈ v.integer := by
      convert a.2
      simpa [mul_left_comm X, hc] using ha.symm
    simpa [hm, Valuation.mem_integer_iff] using this
  · have u : C ((m : k) ^ 2)⁻¹ ∈ liftsRing v.integer.subtype :=
      C_mem_lifts v.integer.subtype ⟨((m : k) ^ 2)⁻¹, by simp [hm, Valuation.mem_integer_iff]⟩
    obtain ⟨q, hq, -, mq⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing ..).2
      (mul_mem u (mul_mem hX (sub_mem (int 0) (int 1))))) (monic_of_natDegree_le_of_coeff_eq_one
        (m ^ 2) (by simpa using (natDegree_C_mul_le ..).trans hD) (by simp [hc, m0]))
    refine (Valuation.integer.integers v).mem_of_integral ⟨q, mq, ?_⟩
    rw [eval₂_eq_eval_map]
    simp [show q.map (algebraMap v.integer k) = _ from hq, ((if_pos e).mp (h Q h0)).2]

theorem exists_nsmul_eq_of_mem_E₁ {Q : W.toAffine.Point} (hQ : Q ∈ E₁ W v) :
    ∃ P ∈ E₁ W v, m • P = Q := (bijective_nsmul_E₁ v hm hQ).1

theorem eq_zero_of_mem_E₁ {P : W.toAffine.Point} (hP : P ∈ E₁ W v) (h : m • P = 0) : P = 0 :=
  (bijective_nsmul_E₁ v hm hP).2 h
end

theorem card_torsion (W : WeierstrassCurve k) [W.IsElliptic] {m : ℕ} (hm : (m : k) ≠ 0) :
    Nat.card {P : W.toAffine.Point // m • P = 0} = m ^ 2 := by
  obtain ⟨N, D, hN, hD, hc, h⟩ := exists_mul_abscissa (W := W) m
  have hm' : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero fun h => hm (by simp [h])) 2
  have hw : X * derivative N * (X * D) - N * (X * derivative (X * D) - X * D) ≠ 0 := fun e => by
    have hX {p : k[X]} (hp : p.natDegree ≤ m ^ 2) : (X * derivative p).natDegree ≤ m ^ 2 ∧
        (X * derivative p).coeff (m ^ 2) = p.coeff (m ^ 2) * m ^ 2 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
      refine ⟨natDegree_mul_le.trans ?_, ?_⟩
      · have := natDegree_derivative_le p
        rw [natDegree_X]
        omega
      · rw [← Nat.cast_pow, hn, coeff_X_mul, coeff_derivative, Nat.cast_succ]
    have e := congrArg (coeff · (m ^ 2 + m ^ 2)) e
    simp only [coeff_sub, coeff_mul_add_eq_of_natDegree_le (hX hN.natDegree_eq.le).1 hD,
      coeff_mul_add_eq_of_natDegree_le hN.natDegree_eq.le
        ((natDegree_sub_le ..).trans (max_le (hX hD).1 hD)), (hX hN.natDegree_eq.le).2, (hX hD).2,
      hc, ((isMonicOfDegree_iff ..).1 hN).2, coeff_zero] at e
    exact pow_ne_zero 2 hm (by linear_combination e)
  obtain ⟨c, hc⟩ := (((finite_setOfPred_isRoot hw).image fun r => N.eval r / D.eval r).union
    (finite_setOfPred_isRoot (twoTorsionPolynomial_ne_zero (W := W)))).exists_notMem
  rw [Set.mem_union, not_or] at hc
  obtain ⟨Q, hQ, rfl⟩ := exists_xCoord_eq (W := W) c
  have hQ₂ : Q + Q ≠ 0 := fun e => hc.2 <| by
    simpa [twoTorsionPolynomial, Cubic.toPoly] using ((if_pos e).mp (abscissa_double hQ)).2
  have hp := isMonicOfDegree_sub hm' hN hD (xc Q)
  have hs : (N - C (xc Q) * D).Separable := by
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k _ _).2 fun x => ?_
    by_contra! hx
    have := aeval_ne_zero_of_isCoprime (isCoprime_of_abscissa h) x
    simp only [coe_aeval_eq_eval, derivative_sub, derivative_C_mul, eval_sub, eval_C_mul] at hx this
    refine hc.1 ⟨x, ?_, div_eq_of_eq_mul (by grind) (by grind)⟩
    simp
    grind
  obtain ⟨P₀, hP₀⟩ := nsmul_surjective (m := m) (fun h => by simp [h] at hm) Q
  have h0 (T : {P : W.toAffine.Point // m • P = 0}) : m • (P₀ + T) = Q := by
    rw [nsmul_add, T.2, hP₀, add_zero]
  have h1 (T : {P : W.toAffine.Point // m • P = 0}) : P₀ + T ≠ 0 := fun e => hQ (by
    rw [← h0 T, e, nsmul_zero])
  rw [← hp.natDegree_eq, ← card_rootSet_eq_natDegree hs (IsAlgClosed.splits _) (K := k),
    ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun T => ⟨xc (P₀ + T.1),
    hp.monic.mem_rootSet.2 ((isRoot_iff h hQ).2 ⟨_, h0 T, h1 T, rfl⟩)⟩) ⟨fun T T' e => ?_, fun x => ?_⟩
  · obtain e | e := eq_or_eq_neg (h1 T) (h1 T') (Subtype.ext_iff.1 e)
    · exact Subtype.ext (add_left_cancel e)
    · exact (hQ₂ (add_eq_zero_iff_eq_neg.2 (by rw [← h0 T', ← smul_neg, ← e, h0, h0]))).elim
  · obtain ⟨P, hP, -, e⟩ := (isRoot_iff h hQ).1 (hp.monic.mem_rootSet.1 x.2)
    exact ⟨⟨P - P₀, by rw [nsmul_sub, hP, hP₀, sub_self]⟩, Subtype.ext (by simpa)⟩

omit [W.IsElliptic] [IsAlgClosed k] in
theorem isSeparable_of_torsion {m : ℕ} (hm : (m : k) ≠ 0) {P : Pt W (AlgebraicClosure k)}
    (hP : m • P = 0) : IsSeparable k (xc P) ∧ IsSeparable k (yc P) := by
  obtain ⟨r, hx, hy⟩ := exists_pow_smul_mem (L := separableClosure k (AlgebraicClosure k)) W P
    fun σ => by
      have := separableClosure.isPurelyInseparable k (AlgebraicClosure k)
      obtain rfl : σ = 1 := AlgEquiv.coe_toAlgHom_injective (Subsingleton.elim ..)
      cases P <;> rfl
  have hc : (ringExpChar k ^ r).Coprime m := by
    generalize hp : ringExpChar k = p
    obtain _ | hp := hp ▸ ringExpChar.expChar k
    · simp
    · exact (hp.coprime_iff_not_dvd.2 (mt (CharP.cast_eq_zero_iff k p m).2 hm)).pow_left r
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (mem_zmultiples_nsmul_iff.2
    (hc.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hP)))
  obtain ⟨Q, rfl⟩ := hn ▸ zsmul_mem
    (mem_range_ptMap (separableClosure k (AlgebraicClosure k)).val hx hy) n
  rw [xCoord_ptMap, yCoord_ptMap]
  exact ⟨Subtype.property _, Subtype.property _⟩

end Map
