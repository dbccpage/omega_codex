import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.LinearCriterion
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.FunctionFieldCoordinates
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Poles.Jumps.Main

namespace FiniteCoverTheory.Isolation.Poles
open GaussianFoundations Set Real Filter Module
variable {Z : Flow} {S : Setting Z} {K : Type} [Field K] {k : Subfield K} {C₀ : ℕ}

theorem finrank_sup_le {α : Type} (G : Finset α) (V : Submodule k K) [FiniteDimensional k V] (T : α → K →ₗ[k] K) :
    finrank k ↥(G.sup fun g => V.map (T g)) ≤ G.card * finrank k V := by
  induction G using Finset.cons_induction with
  | empty => simp
  | cons g G _ ih =>
    rw [Finset.sup_cons, Finset.card_cons, add_mul]
    exact (Submodule.finrank_add_le_finrank_add_finrank ..).trans (by linarith [V.finrank_map_le (T g)])

theorem le_double {x y : ℝ} (a : 1 ≤ x) (b : 1 ≤ y) : 2 ≤ 2 * (x * y) ∧ x ≤ 2 * (x * y) ∧ y ≤ 2 * (x * y) := by refine ⟨?_, ?_, ?_⟩ <;> nlinarith

variable [Algebra ℝ K] (real : Realisable k C₀) {B : Frame k} (proper : ∀ p, ∀ g ∈ S.values p, B.Proper (algebraMap ℝ K g))
include real proper

theorem firstJumpProperty_natDegree : FirstJumpProperty S.values fun g => (B.den (algebraMap ℝ K g)).natDegree := by
  obtain ⟨C, e, e0, h⟩ := S.linear_one K C₀ B.N.succ_pos
  have one : 1 ≤ e⁻¹ + 1 := by simp [e0.le]
  refine ⟨_, one, C, fun H large s ⟨s1, _⟩ T iso => ?_⟩
  have H1 : 1 ≤ H := one.trans large
  have pos : 0 < e⁻¹ * H := by positivity
  refine h k real (B.polys ⌈e⁻¹ * H⌉₊ 1) (by simpa) s s1 T fun p m => ?_
  obtain ⟨-, ⟨g, v, lt, -⟩, few⟩ := iso p m
  rw [B.finrank_polys]
  refine ⟨g, v, _, B.dim_space _, fun y m u => B.eq_zero_of_mem (g := algebraMap ℝ K g) ?_ m (by rwa [Algebra.smul_def, mul_comm _ y] at u),
    le_trans (Nat.cast_le.2 (ncard_le_ncard ?_ ((finite_log_le _).subset fun _ => And.left))) few⟩
  · exact Nat.ceil_le.2 (by linarith)
  · rintro q ⟨l, g, v, no⟩
    exact ⟨l, g, v, not_le.1 fun le => no (((proper q g v).nearly _).weaken (le.trans ((inv_mul_le_iff₀ e0).1 (Nat.le_ceil _))))⟩

theorem isolated {O : Set Nat.Primes} {A X e s Q : ℝ} {D P : Polynomial k} {L b R : ℕ} (few : ∀ X, {p ∈ Oᶜ | log p ≤ X}.ncard ≤ A * exp (X / 8))
    (X8 : 8 ≤ X) (AX : A ≤ exp (X / 32)) (D0 : D ≠ 0) (d0 : 0 < P.natDegree) (L0 : 0 < L) (hs : s ∈ Ioc 0 1) (hb : 2 ≤ b) (Cb : S.C ≤ b)
    (large : S.C * L * (S.C * C₀ * (B.N + 1)) ≤ b) (NR : B.N + 1 ≤ R) (VR : exp (X + 1) * S.V ≤ R) (RX : C₀ * R ≤ exp (2 * X))
    (bQ : 3 * (b ^ 8 / s) ≤ Q) (QX : Q ^ 9 ≤ exp (2 * X)) (small : C₀ * e < (S.C : ℝ)⁻¹)
    (low : ∀ q ∈ O, log q ∈ Icc X (S.C * (2 * X)) → ∀ g ∈ S.values q, (B.den (algebraMap ℝ K g)).natDegree ≤ e * (L * P.natDegree : ℕ)) (T : Finset Nat.Primes)
    (iso : ∀ p ∈ T, log p ∈ Icc (X / 8) X ∧ (∃ g ∈ S.values p, PartDvd P (B.den (algebraMap ℝ K g)) (D * P) ∧ PartDvd P (D * P) (B.den (algebraMap ℝ K g))) ∧
      {q ∈ O | log q ≤ log p + s ∧ ∃ g ∈ S.values q, ¬PartDvd P (B.den (algebraMap ℝ K g)) (if log q < log p then D else D * P)}.ncard ≤ exp (log p / 2)) :
    ∑ p ∈ T, log p ≤ Q ^ S.C := by
  classical
  obtain ⟨s0, s1⟩ := hs
  let V (j : ℕ) := B.polys (L * P.natDegree) (P ^ j)
  have anti : Antitone V := fun i j l => B.polys_le (pow_dvd_pow _ l)
  have top : V 0 = B.polys (L * P.natDegree) 1 := by simp [V]
  have rank : finrank k (V 0) = L * P.natDegree := by rw [top, B.finrank_polys]
  obtain ⟨l, h⟩ := real V L (B.N + 1) R anti (B.polys_eq_bot (by simp)) (rank ▸ Nat.mul_pos L0 d0) B.N.succ_pos NR
  have b1 : (1 : ℝ) ≤ b := by norm_cast; omega
  have b8 : (b : ℝ) ≤ b ^ 8 / s := (le_self_pow₀ b1 (by norm_num)).trans (le_div_self (by positivity) s0 s1)
  have s' : 0 < s / b ^ 8 := by positivity
  have whole : b ^ 8 * (s / b ^ 8) = s := by field_simp
  have q₁ : b ≤ Q := by linarith
  have q₂ : (s / b ^ 8)⁻¹ ≤ Q := by rw [inv_div]; linarith
  have q₃ : exp (b ^ 8 * (s / b ^ 8)) ≤ Q := by rw [whole]; linarith [exp_le_exp.2 s1, exp_one_lt_three]
  refine h.isolated S anti hb s' Cb q₁ q₂ q₃ (e := 0) ?_ (by simpa using tolerance_pos₂ (by omega)) T fun p m => ?_
  · refine (h.strong_of_sweep S (c := .regular hb s') Cb ((Comb.regular_bounded_pow hb s' q₁ q₂ q₃).weaken QX) RX (B.dim_space _) small
      fun Y ⟨Y0, YX⟩ => ?_).mono fun w => le_trans ?_
    swap
    · have := S.rules.two_le
      have := h.pos.1
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast; simpa
    rw [log_exp] at YX
    rw [rank, top]
    refine le_trans (Nat.cast_le.2 ((ncard_le_ncard (t := {q : Nat.Primes | log q ≤ X} ∪ {q ∈ Oᶜ | log q ≤ Y}) ?_
      ((finite_log_le X).union ((finite_log_le Y).subset fun _ => And.right))).trans (ncard_union_le ..))) ?_
    · rintro q ⟨le, g, v, no⟩
      exact (le_total (log q) X).imp_right fun ge => ⟨fun o => no (((proper q g v).nearly _).weaken (low q o ⟨ge, le.trans YX⟩ g v)), le⟩
    calc _ ≤ exp X * 1 + A * exp (Y / 8) := by push_cast; linarith [ncard_log_le X, few Y]
      _ ≤ exp X * exp (Y / 4) + exp X * exp (Y / 4) := by
        gcongr
        exacts [one_le_exp (by positivity), AX.trans (exp_le_exp.2 (by linarith)), by norm_num]
      _ = 2 * exp X * exp (Y / 4) := by ring
      _ ≤ _ := by rw [two_mul X, exp_add]; gcongr; linarith [add_one_le_exp X]
  obtain ⟨⟨lo, hi⟩, ⟨g, v, up, down⟩, rare⟩ := iso p m
  let G := (finite_log_le (X + 1)).toFinset.biUnion S.values
  have card : G.card ≤ R := by
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun p _ => S.card_values p).trans ?_
    rw [← ncard_eq_toFinset_card _ (finite_log_le _)]; rify
    exact le_trans (by gcongr; apply ncard_log_le) VR
  let W := G.sup fun g => (V 0).map (.mulRight k (algebraMap ℝ K g))
  have smul (g : ℝ) (y : K) : g • y = y * algebraMap ℝ K g := by rw [Algebra.smul_def, mul_comm]
  have mem {q : Nat.Primes} {g j} (i) (le : log q ≤ X + 1) (v : g ∈ S.values q) (d : PartDvd P (B.den (algebraMap ℝ K g)) (D * P ^ i)) :
      ∀ y ∈ V (j + i), g • y ∈ B.deep P D j ⊓ W := fun y m => smul g y ▸ ⟨B.mem_deep d m,
    Finset.le_sup (f := fun g => (V 0).map (.mulRight k (algebraMap ℝ K g))) (Finset.mem_biUnion.2 ⟨q, by simpa, v⟩) ⟨y, anti (Nat.zero_le _) m, rfl⟩⟩
  refine ⟨g, v, fun j _ => ⟨B.deep P D j ⊓ W, ⟨inferInstance, ?_⟩, fun y m => ⟨fun u => ?_, mem 1 (by linarith) v (by simpa) y⟩, ?_⟩⟩
  · exact_mod_cast (Submodule.finrank_mono inf_le_right).trans ((finrank_sup_le ..).trans (Nat.mul_le_mul_right _ card))
  · exact B.of_mem_deep D0 (Polynomial.ne_zero_of_natDegree_gt d0) down m (smul g y ▸ u.1)
  set E := {q ∈ O | log q ≤ log p + s ∧ ∃ g ∈ S.values q, ¬PartDvd P (B.den (algebraMap ℝ K g)) (if log q < log p then D else D * P)}
  refine ⟨E ∪ {q ∈ Oᶜ | log q ≤ log p + 1}, .union ((finite_log_le _).subset fun _ a => a.2.1) ((finite_log_le _).subset fun _ a => a.2), ?_, fun q out g v => ?_⟩
  · have : A * exp ((log p + 1) / 8) ≤ exp (log p / 2) := by grw [AX, ← exp_add]; gcongr; linarith
    refine le_trans (Nat.cast_le.2 (ncard_union_le ..)) ?_
    push_cast; linarith [few (log p + 1)]
  have part (le : log q ≤ log p + s) : PartDvd P (B.den (algebraMap ℝ K g)) (if log q < log p then D else D * P) := by
    by_contra no; exact out ((em (q ∈ O)).imp (⟨·, le, g, v, no⟩) (⟨·, by linarith⟩))
  rw [whole]
  refine ⟨fun r => .of_le (by simp) (mem (j := j) 0 (by linarith) v ?_), fun ⟨r, r'⟩ => .of_le (by simp) (mem 1 (by linarith) v ?_)⟩
  · simpa [show log q < log p by linarith] using part (by linarith)
  · simpa [show ¬log q < log p by linarith] using part (by linarith)

theorem secondJumpProperty_natDegree {O} (sparse : Sparse Oᶜ) : SecondJumpProperty S.values O (fun g => B.den (algebraMap ℝ K g)) fun P => P.natDegree := by
  have two := S.rules.two_le
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt (a := (S.C : ℝ)⁻¹) (by positivity) (C₀ : ℝ)
  obtain ⟨b, Cb, large⟩ : ∃ b, S.C ≤ b ∧ S.C * (S.C * C₀ * (B.N + 1)) ≤ b := ⟨_, le_max_left .., le_max_right ..⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (3 * (b * (e⁻¹ + 1)) ^ 8) one_lt_two
  obtain ⟨A, few⟩ := sparse
  refine ⟨(m + 9) * S.C, fun M => ?_⟩
  filter_upwards [eventually_ge_atTop 8, (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (r := 32) (by norm_num))).eventually_ge_atTop A,
    tendsto_exp_atTop.eventually_ge_atTop (C₀ * (exp 1 * S.V + B.N + 2)),
    (tendsto_exp_div_pow_atTop (2 * M * ((m + 9) * 9))).eventually_ge_atTop (2 ^ ((m + 9) * 9))] with X X8 AX RX QX
  intro D P H s D0 P0 unit _ dH HX ⟨sX, s1⟩ low T iso
  have d0 : 0 < P.natDegree := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_ne_zero_of_nonunit P0 unit)
  have d1 : (1 : ℝ) ≤ P.natDegree := mod_cast d0
  have H0 : 0 < H := by linarith
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) sX
  set Y := 2 * H / (s * P.natDegree)
  have r1 : 1 ≤ H / P.natDegree := (one_le_div (by positivity)).2 dH
  have i1 : 1 ≤ s⁻¹ := (one_le_inv₀ s0).2 s1
  have eY : Y = 2 * (H / P.natDegree * s⁻¹) := by simp only [Y]; field_simp
  obtain ⟨Y2, rY, iY⟩ : 2 ≤ Y ∧ H / P.natDegree ≤ Y ∧ s⁻¹ ≤ Y := eY ▸ le_double r1 i1
  clear_value Y
  let L := ⌈e⁻¹ * (H / P.natDegree)⌉₊
  have L0 : 0 < L := Nat.ceil_pos.2 (by positivity)
  have LY : L ≤ (e⁻¹ + 1) * Y := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [add_mul]; gcongr; linarith only [Y2])
  have bL : b ≤ b * L := Nat.le_mul_of_pos_right _ L0
  rw [pow_mul]
  refine isolated real proper few X8 AX D0 d0 L0 ⟨s0, s1⟩ (b := b * L) (R := ⌈exp (X + 1) * S.V⌉₊ + (B.N + 1)) (two.trans (Cb.trans bL)) (Cb.trans bL)
    (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ large) le_add_self (Nat.ceil_le.1 le_self_add)
    ?_ ?_ ?_ small (fun q o r g v => (low q o ⟨r.1, r.2.trans ?_⟩ g v).trans ?_) T fun p m => (iso p m).2
  · have := Nat.ceil_lt_add_one (a := exp (X + 1) * S.V) (by positivity)
    have x1 : 1 ≤ exp X := one_le_exp (by linarith)
    rw [two_mul, exp_add X X]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right RX (exp_nonneg X))
    rw [mul_assoc]; gcongr; push_cast; rw [exp_add] at this ⊢
    linarith only [this, x1, mul_le_mul_of_nonneg_left x1 (B.N.cast_nonneg (α := ℝ))]
  · calc _ ≤ 3 * ((b * ((e⁻¹ + 1) * Y)) ^ 8 * Y) := by push_cast; rw [div_eq_mul_inv]; gcongr
      _ = 3 * (b * (e⁻¹ + 1)) ^ 8 * Y ^ 9 := by generalize e⁻¹ + 1 = t; ring
      _ ≤ _ := by rw [pow_add]; gcongr; exact hm.le.trans (by gcongr)
  · have : Y ≤ 2 * X ^ (2 * M) := by
      rw [eY, two_mul M, pow_add]; gcongr
      exacts [(div_le_self H0.le d1).trans HX, inv_le_of_inv_le₀ (by positivity) sX]
    rw [← pow_mul]; grw [this]; rw [mul_pow, ← pow_mul]
    exact ((le_div_iff₀ (by positivity)).1 QX).trans (exp_le_exp.2 (by linarith))
  · rw [← mul_assoc]; gcongr ?_ * _; norm_cast; rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · push_cast; grw [← Nat.le_ceil]; apply le_of_eq; field_simp

theorem exists_space : ∃ U : Submodule k K, FiniteDimensional k U ∧ Sparse {q | ∃ g ∈ S.values q, algebraMap ℝ K g ∉ U} := by
  obtain ⟨O, ⟨A, few⟩, C, le⟩ := (firstJumpProperty_natDegree real proper).exists_ordinary
  obtain ⟨D, D0, dvd⟩ := (secondJumpProperty_natDegree real proper ⟨A, few⟩).exists_den (fun _ _ a b => mod_cast Polynomial.natDegree_mul a b)
    (fun _ u => mod_cast Polynomial.natDegree_eq_zero_of_isUnit u)
    (fun _ p => le_trans (b := 1) (by norm_num) (mod_cast p.irreducible.natDegree_pos)) ⟨C, fun p o g v => ⟨(proper p g v).den_ne, le p o g v⟩⟩
  have := (B.dim_space (D.natDegree + 1)).1
  have z : Polynomial.aeval B.x D ≠ 0 := fun e => B.transcendental ⟨D, D0, e⟩
  refine ⟨(B.space (D.natDegree + 1)).map (.mulLeft k (Polynomial.aeval B.x D)⁻¹), inferInstance, A, fun X =>
    le_trans (Nat.cast_le.2 (ncard_le_ncard ?_ ((finite_log_le X).subset fun _ => And.right))) (few X)⟩
  rintro q ⟨⟨g, v, no⟩, l⟩
  exact ⟨fun o => no ⟨_, (proper q g v).mem_space (dvd q o g v) ((Polynomial.natDegree_lt_iff_degree_lt D0).1 (by omega)), by simp [z]⟩, l⟩

end FiniteCoverTheory.Isolation.Poles
