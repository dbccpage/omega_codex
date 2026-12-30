import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part31

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField Multiplicative
open ProPGrothendieck.CurveTowers.F (IsSmoothWithCoordinate s0_holds kummerNormalForm_of st_of et_of kummerBound_le)
open ProPGrothendieck.CurveTowers.T.L (CyclicTowerLevel₂ Km mem_iff_pow_dvd c2_op c2_sup generator_pow_pow_mem_levelSubgroup_succ₃ c2_act isLocalKummerRoot_mem_fixedField_level isLocalKummerRoot_pow_prime_pow_of_add conj_mem_levelSubgroup₅ character_generator_pow_toAdd section12_lemma2 section12_lemma19 allLocalLayersSmooth_holds localKummerRootsExist_holds)
open ProPGrothendieck.CurveTowers.C (norm_natCast_prime_eq_inv₂)
open AbsoluteGrothendieck.L0 (Qb)

theorem f1_n1 (r : ℕ) {a q M : ℝ} (a0 : 0 ≤ a) (q0 : 0 ≤ q) (q1 : q ≤ 1) (h : q * a ≤ M) : (q * a) ^ (r + 1) ≤ a * M ^ r := by
  rw [pow_succ, mul_comm a]
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg q0 a0) h r) (mul_le_of_le_one_left a0 q1) (mul_nonneg q0 a0)
    (pow_nonneg ((mul_nonneg q0 a0).trans h) r)

theorem f1_n2 (r : ℕ) {a e M : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e) (h : e ^ (r + 1) * a ≤ M) : (a * e ^ r) ^ (r + 1) ≤ a * M ^ r := by
  have : (a * e ^ r) ^ (r + 1) = a * (e ^ (r + 1) * a) ^ r := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h r) a0

theorem f1_seq {p : ℕ} (hp : 2 ≤ p) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (K : ℕ)
    (R : ∀ k ≥ K, a (k + 1) ^ p ≤ a k * max 1 (q * a k) ^ (p - 1)) : ∃ C, ∀ k, a k ^ p ^ k ≤ C := by
  have A : ∃ K' ≥ K, q * a K' ≤ 1 := by
    by_contra! H
    have h1 : ∀ n, a (K + n) ^ p ≤ q ^ n * a K ^ p := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h2 := R (K + n) (by omega)
        rw [max_eq_right (H _ (by omega)).le] at h2
        have h3 : a (K + n) * (q * a (K + n)) ^ (p - 1) = q ^ (p - 1) * a (K + n) ^ p := by
          obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          ring
        have h4 : q ^ (p - 1) ≤ q := pow_le_of_le_one q0.le q1.le (by omega)
        calc a (K + (n + 1)) ^ p ≤ q ^ (p - 1) * a (K + n) ^ p := by rw [← h3]; exact h2
          _ ≤ q * a (K + n) ^ p := mul_le_mul_of_nonneg_right h4 (pow_nonneg (ha _) _)
          _ ≤ q * (q ^ n * a K ^ p) := mul_le_mul_of_nonneg_left ih q0.le
          _ = q ^ (n + 1) * a K ^ p := by ring
    have h5 : ∀ n, 1 < a (K + n) ^ p := fun n => one_lt_pow₀
      ((H (K + n) (by omega)).trans_le (mul_le_of_le_one_left (ha _) q1.le)) (by omega)
    have M0 : 0 ≤ a K ^ p := pow_nonneg (ha _) _
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (a K ^ p + 1) by positivity) q1
    rw [lt_div_iff₀ (by positivity)] at hn
    have h6 := (h5 n).trans_le (h1 n)
    nlinarith [pow_pos q0 n]
  obtain ⟨K', hK, h0⟩ := A
  have B : ∀ n, q * a (K' + n) ≤ 1 ∧ a (K' + n + 1) ^ p ≤ a (K' + n) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by have := R K' hK; rwa [max_eq_left h0, one_pow, mul_one] at this⟩
    | succ n ih =>
      have h1 : q * a (K' + n + 1) ≤ 1 := by
        by_contra h
        push Not at h
        have h2 : 1 < a (K' + n + 1) := h.trans_le (mul_le_of_le_one_left (ha _) q1.le)
        have h3 : a (K' + n + 1) ≤ a (K' + n + 1) ^ p := le_self_pow₀ h2.le (by omega)
        have h4 := mul_le_mul_of_nonneg_left (h3.trans ih.2) q0.le
        linarith [ih.1]
      exact ⟨h1, by have := R (K' + n + 1) (by omega); rwa [max_eq_left h1, one_pow, mul_one] at this⟩
  have Cc : ∀ n, a (K' + n) ^ p ^ (K' + n) ≤ a K' ^ p ^ K' := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine le_trans ?_ ih
      rw [← add_assoc, pow_succ' p, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (ha _) _) (B n).2 _
  refine ⟨∑ k ∈ Finset.range (K' + 1), a k ^ p ^ k, fun k => ?_⟩
  have S : ∀ j ≤ K', a j ^ p ^ j ≤ ∑ k ∈ Finset.range (K' + 1), a k ^ p ^ k := fun j hj =>
    Finset.single_le_sum (f := fun k => a k ^ p ^ k) (fun i _ => pow_nonneg (ha i) _) (Finset.mem_range.2 (by omega))
  rcases le_total k K' with h | h
  · exact S k h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (Cc n).trans (S K' le_rfl)

theorem f1_holds : F1 := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  have et := et_of s0
  intro p hp Y T v D x ζ O hv hc hx dx hi hin hz τ ξ hτ hL
  obtain ⟨T₀, t1⟩ := hτ (ofAdd 1)
  have cτ := hL.1
  have hζ : IsPrimitiveRoot (ζ 1) p := by simpa only [pow_one] using (hz 1).1
  have op : ∀ k, IsOpen (CyclicTowerLevel₂ τ k : Set Y.Q) := fun k => c2_op cτ k
  have ex : ∀ k, ∃ s, IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) s := fun k =>
    (allLocalLayersSmooth_holds p Y T v D x ζ ⟨CyclicTowerLevel₂ τ k, op k⟩ hv hc hx dx hi hin hz).2
  choose s hs using ex
  have uq : ∀ k s', IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) s' → v (D s') = v (D (s k)) := fun k s' h =>
    (((s0 p T.KK v D _ Y.odd hv hc (s k) (hs k)).2 s' h.1.1).2.1 h.1.2.1).1 h.1
  have vp : v (p : T.KK) = ‖(p : Qb p)‖ := by rw [← map_natCast (algebraMap (Qb p) T.KK), hc]
  have q0 : 0 < v (p : T.KK) := by rw [vp, norm_natCast_prime_eq_inv₂]; exact inv_pos.2 (by exact_mod_cast hp.1.pos)
  have q1 : v (p : T.KK) < 1 := by rw [vp, norm_natCast_prime_eq_inv₂]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)
  have sm : ∀ (c : Qb p) a, v (c • a) = ‖c‖ * v a := fun c a => by rw [Algebra.smul_def, map_mul, hc]
  obtain ⟨K, hK⟩ := eventually_atTop.1 hL.2
  have ky : ∀ m, ∃ y, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) m y := fun m =>
    ((localKummerRootsExist_holds p Y T v D x ζ ⟨⊤, isOpen_univ⟩ hv hc hx dx hi hin hz) m).1 _ cτ
  have ξ0 : 0 < v ξ := by
    obtain ⟨y, hy⟩ := ky K
    exact (v.nonneg _).trans_lt (hK K le_rfl y hy)
  have p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.1.one_le
  let a : ℕ → ℝ := fun k => v (p : T.KK) ^ k * v (D (s k)) / v ξ
  have a0 : ∀ k, 0 ≤ a k := fun k => div_nonneg (mul_nonneg (pow_nonneg q0.le _) (v.nonneg _)) ξ0.le
  suffices rec : ∀ k ≥ K, a (k + 1) ^ p ≤ a k * max 1 (v (p : T.KK) * a k) ^ (p - 1) by
    obtain ⟨C, hC⟩ := f1_seq hp.1.two_le q0 q1 a a0 K rec
    refine ⟨C, fun k s' h => ?_⟩
    have : v (p ^ k * D s' / ξ) = a k := by simp only [a, map_div₀, map_mul, map_pow, uq k s' h]
    rw [this]
    exact hC k
  intro k hk
  obtain ⟨y, hy⟩ := ky (k + 1)
  have y0 := hy.1
  have a1 : T.af (T₀ ^ p ^ k) y = ζ 1 • y := c2_act hz t1 (by rwa [add_comm])
  have yL : y ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) := isLocalKummerRoot_mem_fixedField_level hz hy
  have nz : T₀ ^ p ^ k ∈ Subgroup.normalizer (CyclicTowerLevel₂ τ (k + 1) : Set Y.Q) := Subgroup.mem_normalizer_iff''.2 fun d =>
    ⟨fun o => conj_mem_levelSubgroup₅ o _, fun o => mem_iff_pow_dvd.2 (by simpa using mem_iff_pow_dvd.1 o)⟩
  have dL : ∀ z ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k), T.af (T₀ ^ p ^ k) z = z := fun z h =>
    (section12_lemma19 T _ _).1 h _ (mem_iff_pow_dvd.2 (by rw [character_generator_pow_toAdd t1, Nat.cast_pow]))
  have le : fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ≤ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) := fun z h => (section12_lemma19 T _ _).2 fun d o =>
    (section12_lemma19 T _ _).1 h d (mem_iff_pow_dvd.2 ((pow_dvd_pow _ k.le_succ).trans (mem_iff_pow_dvd.1 o)))
  have ypL : y ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := by
    have := isLocalKummerRoot_mem_fixedField_level hz (isLocalKummerRoot_pow_prime_pow_of_add hz (j := 1) hy)
    rwa [pow_one] at this
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc (s k) (ζ 1) (hs k) hζ (y ^ p) ypL (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have w0 : y / g ≠ 0 := div_ne_zero y0 g0
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af (T₀ ^ p ^ k) (y / g) = ζ 1 • (y / g) := by rw [map_div₀, a1, dL g hg, smul_div_assoc]
  have e4 := section12_lemma2 T (op (k + 1)) nz (generator_pow_pow_mem_levelSubgroup_succ₃ t1 k) hζ (div_mem yL (le hg)) w0 e3
  rw [c2_sup t1] at e4
  let σ : T.KK ≃ₐ[fx (Qb p) T.af (CyclicTowerLevel₂ τ k)] T.KK := AlgEquiv.ofRingEquiv (f := T.af (T₀ ^ p ^ k)) fun m => dL _ m.2
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · have sm' := et p T.KK v D _ Y.odd hv hc (s k) (ζ 1) G (y / g) σ (hs k) hζ hG vG e2 e3 (hi _)
    rw [e4] at sm'
    have e5 : a (k + 1) = v (p : T.KK) * a k := by
      simp only [a, ← uq (k + 1) _ sm', pow_succ]
      ring
    have := f1_n1 (p - 1) (a0 k) q0.le q1.le (le_max_right 1 (v (p : T.KK) * a k))
    rw [p1] at this
    rw [e5]
    exact this
  · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
    have smG : IsSmoothWithCoordinate v D (fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) G := ((s0 p T.KK v D _ Y.odd hv hc (s k) (hs k)).2 G hG).2.2 h3
    obtain ⟨b1, -, b3, -⟩ := st p T.KK v D _ Y.odd hv hc (ζ 1) η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
      ⟨hζ, h1, h2, smG, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
    rw [uq k G smG, uq (k + 1) _ b1] at b3
    have e5 : a (k + 1) = a k * ‖η‖ ^ (p - 1) := by
      simp only [a, b3, pow_succ]
      field_simp
    have c1 : (p * D (y / g) / (y / g)) * (y / g) ^ p = η ^ p • D G := by
      have h := congrArg D e2
      rw [D.leibniz_pow, map_add, D.map_one_eq_zero, zero_add, D.map_smul] at h
      have hw : (y / g) ^ p = (y / g) ^ (p - 1) * (y / g) := by rw [← pow_succ, p1]
      rw [← h, hw]
      simp only [smul_eq_mul, nsmul_eq_mul]
      field_simp
    have c2 : v ((y / g) ^ p) ≤ 1 := by
      rw [e2]
      refine (hv _ _).trans (max_le v.map_one.le ?_)
      rw [sm, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ η0.le h2) (v.nonneg _) vG
    have c3 : ‖η‖ ^ p * v (D (s k)) ≤ v (p * D (y / g) / (y / g)) := by
      have h := congrArg v c1
      rw [map_mul, sm, norm_pow, uq k G smG] at h
      rw [← h]
      exact mul_le_of_le_one_right (v.nonneg _) c2
    have c4 : p ^ (k + 1) * D (y / g) / (y / g) = p ^ (k + 1) * D y / y - p ^ (k + 1) * D g / g := by
      rw [D.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have c5 : v (p ^ (k + 1) * D y / y) ≤ v ξ := by
      have h := hv (p ^ (k + 1) * D y / y - ξ) ξ
      rw [sub_add_cancel] at h
      exact h.trans (max_le (hK (k + 1) (by omega) y hy).le le_rfl)
    have c6 : v (p ^ (k + 1) * D g / g) ≤ v (p : T.KK) * (v (p : T.KK) ^ k * v (D (s k))) := by
      refine (kummerBound_le (hs k) hg g0 _).trans_eq ?_
      rw [map_mul, map_pow, pow_succ]
      ring
    have c7 : v (p : T.KK) ^ k * v (p * D (y / g) / (y / g)) ≤ max (v ξ) (v (p : T.KK) * (v (p : T.KK) ^ k * v (D (s k)))) := by
      have h : v (p : T.KK) ^ k * v (p * D (y / g) / (y / g)) = v (p ^ (k + 1) * D (y / g) / (y / g)) := by
        simp only [map_mul, map_div₀, map_pow, pow_succ]
        ring
      rw [h, c4, sub_eq_add_neg]
      exact (hv _ _).trans (max_le_max c5 (by rwa [v.map_neg]))
    have c8 : ‖η‖ ^ (p - 1 + 1) * a k ≤ max 1 (v (p : T.KK) * a k) := by
      rw [p1]
      have h : ‖η‖ ^ p * a k ≤ v (p : T.KK) ^ k * v (p * D (y / g) / (y / g)) / v ξ := by
        simp only [a]
        rw [mul_div_assoc', div_le_div_iff_of_pos_right ξ0, mul_left_comm]
        exact mul_le_mul_of_nonneg_left c3 (pow_nonneg q0.le _)
      refine h.trans ?_
      rw [div_le_iff₀ ξ0, max_mul_of_nonneg _ _ ξ0.le, one_mul]
      simp only [a]
      rwa [mul_assoc, div_mul_cancel₀ _ ξ0.ne']
    have := f1_n2 (p - 1) (a0 k) η0.le c8
    rw [p1] at this
    rw [e5]
    exact this

end ProPGrothendieck.MotivicMarkedExtensions.T1.H
