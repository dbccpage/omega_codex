import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CuspHeights
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.HeightsFirstSuccessiveMinimum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top Cusp
open GeneralLinearForms.AdelicAnalysis (ra)
namespace ReadyPoint

theorem prod_one {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.prod‖ = 1 :=
  Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) _ (fun x y hx hy => by rw [norm_mul, hx, hy, mul_one]) norm_one h
theorem esymm_le {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) (i : ℕ) : ‖a.esymm i‖ ≤ 2 ^ a.card := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 ?_).trans ?_)
  · intro x hx
    simp only [Multiset.mem_map, exists_exists_and_eq_and, Multiset.mem_powersetCard] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact (prod_one fun z hz => h z (Multiset.mem_of_le hb.1 hz)).le
  · simp only [Multiset.card_map, Multiset.card_powersetCard, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.choose_le_two_pow _ _
theorem term {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) {s M : ℝ} (hs : 1 ≤ s) {m : ℕ} (hm : m ≤ a.card) (l : ℕ) {z : ℂ} (hz : ‖z‖ ≤ M) :
    ‖(-1) ^ l * (s : ℂ) ^ (m * a.card) * a.esymm m * z‖ ≤ s ^ (a.card * a.card) * 2 ^ a.card * M := by
  have h0 : 0 ≤ s := zero_le_one.trans hs
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real, Real.norm_of_nonneg h0]
  have := esymm_le h m
  gcongr
theorem step {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) {s M : ℝ} (hs : 1 ≤ s) (u : ℕ → ℂ) (i : ℕ)
    (e : 0 = ∑ l ∈ Finset.range (a.card + 1 + 1), (-1) ^ l * (s : ℂ) ^ ((a.card + 1 - l) * a.card) * a.esymm (a.card + 1 - l) * u (i + l))
    (hM : ∀ l, i + 1 < l → l ≤ i + 1 + a.card → ‖u l‖ ≤ M) : ‖u (i + 1)‖ ≤ a.card * 2 ^ a.card * M := by
  have h0 : 0 < s := zero_lt_one.trans_le hs
  have z : a.esymm (a.card + 1) = 0 := by simp [Multiset.esymm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, z, mul_zero, zero_mul, add_zero, eq_comm, add_eq_zero_iff_eq_neg] at e
  have := (norm_sum_le_of_le (Finset.range a.card) fun l hl => term h hs (m := a.card + 1 - (l + 1 + 1)) (by omega) (l + 1 + 1)
    (hM (i + (l + 1 + 1)) (by omega) (by have := Finset.mem_range.1 hl; omega)))
  rw [e] at this
  simp only [zero_add, Nat.add_sub_cancel, norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul, norm_real, Real.norm_of_nonneg h0.le,
    GeneralLinearForms.Proofs₂.BandIdentityComparison.esymm_card, prod_one h, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact le_of_mul_le_mul_left (by linarith) (pow_pos h0 (a.card * a.card))
theorem down (u : ℕ → ℝ) {n N : ℕ} {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M)
    (h : ∀ i M, 0 ≤ M → (∀ l, i + 1 < l → l ≤ i + 1 + n → u l ≤ M) → u (i + 1) ≤ K * M) (h0 : ∀ l, N ≤ l → l ≤ N + n → u l ≤ M) (d : ℕ) :
    ∀ l, 1 ≤ l → N ≤ l + d → l ≤ N + n → u l ≤ K ^ d * M := by
  induction d with
  | zero => intro l _ h1 h2; simpa using h0 l h1 h2
  | succ d ih =>
    intro l h1 h2 h3
    have p : 0 ≤ K ^ d * M := by positivity
    rw [pow_succ', mul_assoc]
    by_cases c : N ≤ l + d
    · exact (ih l h1 c h3).trans (le_mul_of_one_le_left p hK)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact h i _ p fun l a b => ih l (by omega) (by omega) (by omega)
theorem last {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) {r M : ℝ} (hr : 1 ≤ r) (hM0 : 0 ≤ M) (u : ℕ → ℂ) (T : ℂ) {j : ℕ} (hj : j ≤ a.card)
    (e : (r : ℂ) ^ j.choose 2 * T = ∑ l ∈ Finset.range (j + 1), (-1) ^ l * (√r : ℂ) ^ ((j - l) * a.card) * a.esymm (j - l) * u (0 + l))
    (hM : ∀ l, 1 ≤ l → l ≤ a.card → ‖u l‖ ≤ M) :
    ‖T - √r ^ (j * (a.card + 1 - j)) * a.esymm j * u 0‖ ≤ a.card * (√r ^ (a.card * a.card) * 2 ^ a.card * M) := by
  have hs := Real.one_le_sqrt.2 hr
  have := (norm_sum_le_of_le (Finset.range j) fun l hl => term h hs (m := j - (l + 1)) (by omega) (l + 1)
    (hM (0 + (l + 1)) (by omega) (by have := Finset.mem_range.1 hl; omega)))
  have e1 : j * a.card = 2 * j.choose 2 + j * (a.card + 1 - j) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd, ← mul_add]
    rcases j with _ | j
    · simp
    · congr 1; omega
  have e2 : (√r : ℂ) ^ 2 = r := by exact_mod_cast Real.sq_sqrt (zero_le_one.trans hr)
  rw [Finset.sum_range_succ', Nat.sub_zero, e1, pow_add, pow_mul, e2, ← sub_eq_iff_eq_add] at e
  rw [← e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  refine le_trans (le_trans ?_ this) (by gcongr)
  rw [pow_zero, one_mul, mul_assoc, mul_assoc (_ * _), mul_assoc, ← mul_sub, norm_mul]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [norm_pow, norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)]; exact one_le_pow₀ hr

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {v : Pl k}
structure Pt (i : ℕ) (y : AdicGeneralLinear v (n + 1)) : Prop where
  deg : ∀ g, lnd (g * finitePlaceEmbedding v y) = lnd g - i * Real.log (q v)
  ht : ∀ (g : G k (n + 1)) (ξ : NonzeroVector k (n + 1)), ht (ra ξ.1 ᵥ* g.val) ≤ Real.exp (i * Real.log (q v)) * ht (ra ξ.1 ᵥ* (g * finitePlaceEmbedding v y).val)
  fix : ∀ z : Fin (n + 1) → Ad k, pv v (z 0) = 0 → z ᵥ* (finitePlaceEmbedding v y).val = z
theorem Pt.zero : Pt 0 (1 : AdicGeneralLinear v (n + 1)) := ⟨by simp, by simp, by simp⟩
theorem Pt.mul {i : ℕ} {x y : AdicGeneralLinear v (n + 1)} (hx : Pt 1 x) (hy : Pt i y) : Pt (i + 1) (x * y) where
  deg g := by rw [map_mul, ← mul_assoc, hy.deg, hx.deg]; push_cast; ring
  ht g ξ := by
    refine (hx.ht g ξ).trans ((mul_le_mul_of_nonneg_left (hy.ht _ ξ) (Real.exp_pos _).le).trans_eq ?_)
    rw [map_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  fix z h := by rw [map_mul, Units.val_mul, ← vecMul_vecMul, hx.fix z h, hy.fix z h]
theorem Pt.one (hn : 1 ≤ n) {ϖ} (hϖ : Unif v ϖ) {x : AdicGeneralLinear v (n + 1)} (h0 : x.val 0 0 = ϖ) (h1 : ‖x.val 0‖ ≤ 1) (h2 : ∀ i ≠ 0, x.val i = Pi.single i 1) :
    Pt 1 x := by
  have q0 : 0 < q v := two_pos.trans_le (q2 v)
  have C := (adelicAnalysis_aux_three_holds k (n + 1)).jF v x
  have h3 (i : Fin n) := h2 _ i.succ_ne_zero
  refine ⟨fun g => ?_, fun g ξ => ht_le (s_ht k) hn g ?_ ξ.2, fun z h => funext fun i => (adelic_analysis_basis_statement k).ext _ _ ?_ fun w => ?_⟩
  · have : x.val.det = ϖ := by
      rw [det_of_isUpperTriangular, Fin.prod_univ_succ, h0]
      · simp [h3]
      · intro i j c
        have c' : j < i := c
        rw [h2 i (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le _) c')), Pi.single_eq_of_ne c'.ne]
    rw [logDet_mul_jFin, this, nrm_unif hϖ, Real.log_inv]; simp [sub_eq_add_neg]
  · rw [Nat.cast_one, one_mul, Real.exp_log q0]
    have r (i : Fin n) (b) : (x⁻¹).val i.succ b = if i.succ = b then 1 else 0 := by
      have := congrFun₂ x.mul_inv i.succ b
      rw [mul_apply', h3, single_one_dotProduct, one_apply] at this
      exact this
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a
    · have := congrFun₂ x.mul_inv 0 b
      rw [mul_apply, Fin.sum_univ_succ, h0] at this
      simp only [r] at this
      have e : ‖ϖ.val * (x⁻¹).val 0 b‖ ≤ 1 := by
        rw [eq_sub_of_add_eq this]
        refine Fin.cases (by simp) (fun j => ?_) b
        simpa [one_apply, (Fin.succ_ne_zero j).symm] using (norm_le_pi_norm (x.val 0) j.succ).trans h1
      rwa [norm_mul, nrm_unif hϖ, inv_mul_le_iff₀ q0, mul_one] at e
    · rw [r]; split_ifs
      · simpa using one_le_two.trans (q2 v)
      · simpa using q0.le
  · refine (RingHom.map_vecMul ..).trans ?_
    show ((pinf ∘ z) ᵥ* (glInfiniteComponent (finitePlaceEmbedding v x)).val) i = _
    rw [C.1]; simp
  · rw [pv_vecMul₂]
    by_cases e : w = v
    · subst e
      rw [C.2.1, vecMul, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [h, h3, Pi.single_apply]
    · rw [C.2.2 w e]; simp
theorem iter {B : Finset (AdicGeneralLinear v (n + 1))} (hB : ∀ x ∈ B, Pt 1 x) (F : AdicGeneralLinear v (n + 1) → ℂ) (M : ℝ) (i : ℕ) : ∀ y, (∀ z, Pt i z → ‖F (y * z)‖ ≤ M) →
    ‖(fun (F : AdicGeneralLinear v (n + 1) → ℂ) y => ∑ x ∈ B, F (y * x))^[i] F y‖ ≤ B.card ^ i * M := by
  induction i with
  | zero => intro y h; simpa using h 1 .zero
  | succ i ih =>
    intro y h
    rw [Function.iterate_succ_apply']
    refine (norm_sum_le_of_le B fun x hx => ih (y * x) fun z hz => mul_assoc y x z ▸ h _ ((hB x hx).mul hz)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
theorem Pt.thick (hn : 1 ≤ n) {i : ℕ} {y : AdicGeneralLinear v (n + 1)} (h : Pt i y) {g : G k (n + 1)} (hg : Ready v g) (h0 : lnd g ≤ 0)
    (h1 : dl n * -lnd g ≤ i * Real.log (q v)) (h2 : i * Real.log (q v) ≤ dl n * -lnd g + dl n / 4 * -lnd g / n) :
    Thick (g * finitePlaceEmbedding v y) (Real.exp ((1 - dl n / 4) * lnd (g * finitePlaceEmbedding v y) / n)) := fun ξ => by
  obtain ⟨d0, -, -, d1⟩ := delta_pos_and_le_one_div_eight hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_trans (b := Real.exp ((1 + dl n / 4) * lnd g / n)) (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ n0.le)) ?_
  · have p := mul_nonneg d0.le (neg_nonneg.2 h0)
    rw [h.deg]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 d1), mul_nonneg p (sub_nonneg.2 d1)]
  by_cases c : pv v ((ra ξ.1 ᵥ* g.val) 0) = 0
  · rw [Units.val_mul, ← vecMul_vecMul, h.fix _ c]; exact hg.2.1 ξ
  · refine le_of_mul_le_mul_left (le_trans ?_ ((not_le.1 (mt (hg.2.2 ξ) c)).le.trans (h.ht g ξ))) (Real.exp_pos _)
    rw [← Real.exp_add, Real.exp_le_exp]
    refine (add_le_add_left h2 _).trans_eq (by ring)

end ReadyPoint
open ReadyPoint

theorem s_ready (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] (hF : St_fac k) : St_ready k := by
  intro n S a V hV v hv ϖ hϖ
  obtain ⟨hn, ha'⟩ := hV.unit
  obtain ⟨hc, ha⟩ := ha' v hv
  obtain ⟨B, hB, hB1, hB2⟩ := hF v n ϖ hϖ
  obtain ⟨C, hC⟩ := hV.v4
  obtain ⟨d0, -, d1, -⟩ := delta_pos_and_le_one_div_eight hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have L0 := lq0 v
  have q1 : 1 ≤ q v := one_le_two.trans (q2 v)
  have eq : q v = Real.exp (Real.log (q v)) := (Real.exp_log (one_pos.trans_le q1)).symm
  set L := Real.log (q v) with hL
  let D : ℝ := n * (√(q v) ^ (n * n) * 2 ^ n * (|C| * Real.exp (n * (n + 3) * L)))
  have D0 : 0 ≤ D := by positivity
  refine ⟨min (-(2 * D)) (-((n + 1) * L * n / (dl n / 4))), fun g hx hg j hj => ?_⟩
  obtain ⟨x1, x2⟩ := le_min_iff.1 hx
  have x0 : lnd g ≤ 0 := by linarith
  have x3 : (n + 1) * L ≤ dl n / 4 * -lnd g / n := by
    rw [le_neg, div_le_iff₀ (by positivity)] at x2
    rw [le_div_iff₀ n0]; linarith
  have p : 0 ≤ dl n * -lnd g := mul_nonneg d0.le (neg_nonneg.2 x0)
  obtain ⟨N, N1, N2⟩ : ∃ N : ℕ, dl n * -lnd g ≤ N * L ∧ N * L ≤ dl n * -lnd g + L := by
    refine ⟨⌈dl n * -lnd g / L⌉₊, (div_le_iff₀ L0).1 (Nat.le_ceil _), ?_⟩
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg p L0.le)).le L0.le
    rwa [add_mul, div_mul_cancel₀ _ L0.ne', one_mul] at this
  obtain ⟨g0, e0, e1⟩ : ∃ g0 : G k (n + 1), gv v g0 = 1 ∧ g0 * finitePlaceEmbedding v (gv v g) = g :=
    ⟨g * finitePlaceEmbedding v (gv v g)⁻¹, by rw [localComponent_mul_localEmbedding, mul_inv_cancel], by rw [map_inv, inv_mul_cancel_right]⟩
  have E := hB2 (a v) (fun y => V (g0 * finitePlaceEmbedding v y)) (fun x hx y => by
      simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]; exact hV.v1.2.2.1 v hv x hx _)
    (fun y hy ϖ hϖ i hi => by
      have := hV.v2 v hv (g0 * finitePlaceEmbedding v y) (by rwa [localComponent_mul_localEmbedding, e0, one_mul]) ϖ hϖ i hi
      simpa only [hk, MonoidHom.id_apply, map_mul, ← mul_assoc] using this) (gv v g) hg.1
  let u (i : ℕ) : ℂ := (fun (F : AdicGeneralLinear v (n + 1) → ℂ) y => ∑ x ∈ B, F (y * x))^[i] (fun y => V (g0 * finitePlaceEmbedding v y)) (gv v g)
  have w (l : ℕ) (l1 : N ≤ l) (l2 : l ≤ N + n) : ‖u l‖ ≤ |C| * Real.exp (n * (dl n * -lnd g + (n + 1) * L) + 2 * lnd g) := by
    have l1' : (N : ℝ) * L ≤ l * L := by gcongr
    have l2' : (l : ℝ) * L ≤ (N + n) * L := by gcongr; exact_mod_cast l2
    refine (iter (fun x hx => .one hn hϖ (hB1 x hx).1 (hB1 x hx).2.1 (hB1 x hx).2.2) _ (|C| * Real.exp (2 * lnd g)) l _ fun z hz => ?_).trans ?_
    · have c : lnd (g * finitePlaceEmbedding v z) ≤ lnd g := by rw [hz.deg]; linarith
      rw [map_mul, ← mul_assoc, e1]
      refine (hC _ (c.trans x0) (hz.thick hn hg x0 (by linarith) (by linarith))).trans ?_
      gcongr; exact le_abs_self C
    · rw [hB, eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_left_comm]
      gcongr; linarith
  have K : (n : ℝ) * 2 ^ n ≤ Real.exp (2 * n * L) := by
    have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (2 : ℝ) ^ n ≤ Real.exp (n * L) := by rw [Real.exp_nat_mul, ← eq]; exact pow_le_pow_left₀ two_pos.le (q2 v) n
    rw [mul_assoc, two_mul, Real.exp_add]; gcongr; linarith
  have dn := down (fun l => ‖u l‖) (K := Real.exp (2 * n * L)) (Real.one_le_exp (by positivity)) (by positivity) (fun i M hM h => by
    have e := E i (n + 1) le_rfl
    rw [ite_eq_right (by omega)] at e
    subst hc
    exact (ReadyPoint.step ha (Real.one_le_sqrt.2 q1) u i e h).trans (by gcongr)) w N
  have e := E 0 j (by omega)
  rw [ite_eq_left hj] at e
  have fin := ReadyPoint.last ha q1 (by positivity) u _ (hc ▸ hj) (by rw [hc]; exact e) fun l l1 l2 => dn l l1 (by omega) (by omega)
  simp only [hc, u, Function.iterate_zero, id, hk, map_mul, ← mul_assoc g0, e1] at fin
  refine le_trans fin (le_trans (b := D * Real.exp (3 / 2 * lnd g)) ?_ ?_)
  · rw [← Real.exp_nat_mul, mul_left_comm (Real.exp _), ← Real.exp_add]
    simp only [D, mul_assoc, ← Real.exp_add]
    gcongr _ * (_ * (_ * (_ * Real.exp ?_)))
    nlinarith [mul_le_mul_of_nonneg_left N2 n0.le, mul_le_mul_of_nonneg_right d1 (neg_nonneg.2 x0)]
  · have : D ≤ Real.exp (-lnd g / 2) := by linarith [Real.add_one_le_exp (-lnd g / 2)]
    refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; ring_nf

end GeneralLinearForms.Steinberg
