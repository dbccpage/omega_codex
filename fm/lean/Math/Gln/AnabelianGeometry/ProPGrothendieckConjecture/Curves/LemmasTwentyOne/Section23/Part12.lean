import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open ProPGrothendieck.CurveTowers.F Finset
theorem derivation_iterate_mul_leibniz {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (D : Derivation R F F) (a b : F) (n : ℕ) : D^[n] (a * b) = ∑ x ∈ antidiagonal n, n.choose x.1 • (D^[x.1] a * D^[x.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := F) (fun i j => D^[i] a * D^[j] b) n, Function.iterate_succ_apply', ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x h => ?_
    rw [map_nsmul, D.leibniz, Function.iterate_succ_apply', Function.iterate_succ_apply', ← n.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm, smul_add, smul_eq_mul, smul_eq_mul, mul_comm (D^[x.2] b)]
theorem elliptic_second_statement_holds : W.DerivationPthPower := by
  intro p hp F _ _ v D L p2 hv hc s f fL ε B h B1 sB pe e1 hf a aL
  have ind := (s0_holds p F v D L p2 hv hc s h).1
  have ex := s0_exp hv hc h
  obtain ⟨⟨hs, s1, -⟩, -, -, d0, hD⟩ := h
  have B0 : 0 ≤ B := zero_le_one.trans B1
  have pv : v (p : F) ≤ ε := by rwa [s0_nat hc, Padic.norm_p]
  have e0 : 0 ≤ ε := (v.nonneg _).trans pv
  have nn := v.nonneg
  have d1 : ∀ a ∈ L, v (D a) ≤ B * v a := fun a m => (hD a m).2.trans (by rw [mul_comm]; gcongr)
  have it : ∀ n, ∀ a ∈ L, D^[n] a ∈ L ∧ v (D^[n] a) ≤ B ^ n * v a := fun n a m => by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ⟨(hD _ ih.1).1, (d1 _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 B0)⟩
  obtain ⟨T, hT⟩ : ∃ T : F →+ F, ∀ a, T a = D s * D^[p] a - D^[p] s * D a := ⟨.mk' (fun a => D s * D^[p] a - D^[p] s * D a) fun a b => by rw [iterate_map_add, map_add]; ring, fun _ => rfl⟩
  have ps : v (D^[p] s) ≤ B ^ p := (it p s hs).2.trans (mul_le_of_le_one_right (by positivity) s1)
  have t0 : ∀ a (r : ℝ), v (D^[p] a) ≤ B ^ p * r → v (D a) ≤ B * r → v (T a) ≤ B ^ (p + 1) * r := fun a r x y => by
    rw [hT]
    refine (s0_sub hv _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul sB x (nn _) B0).trans_eq (by ring)
    · exact (mul_le_mul ps y (nn _) (by positivity)).trans_eq (by ring)
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
  have mu : ∀ a ∈ L, ∀ b ∈ L, v (T a) ≤ B ^ (p + 1) * (ε * v a) → v (T b) ≤ B ^ (p + 1) * (ε * v b) → v (T (a * b)) ≤ B ^ (p + 1) * (ε * v (a * b)) := fun a m b m' x y => by
    have e : T (a * b) = a * T b + b * T a + D s * ∑ i ∈ range q, p.choose (i + 1) • (D^[i + 1] a * D^[p - (i + 1)] b) := by
      have := derivation_iterate_mul_leibniz D a b p
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, sum_range_succ, congrArg range hq, sum_range_succ'] at this
      simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, Nat.sub_self, Nat.sub_zero, Function.iterate_zero_apply] at this
      rw [hT, hT, hT, this, D.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have := nn a
    have := nn b
    rw [e, map_mul v a b]
    refine (hv _ _).trans (max_le ((hv _ _).trans (max_le ?_ ?_)) ?_) <;> rw [map_mul]
    · exact (mul_le_mul_of_nonneg_left y (nn a)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left x (nn b)).trans_eq (by ring)
    refine (mul_le_mul sB (s0_sum hv _ _ (r := ε * (B ^ p * (v a * v b))) (by positivity) fun i o => ?_) (nn _) B0).trans_eq (by ring)
    have l : i + 1 < p := by have := mem_range.1 o; omega
    obtain ⟨c, z⟩ := hp.out.dvd_choose_self i.succ_ne_zero l
    rw [Nat.succ_eq_add_one] at z
    rw [z, nsmul_eq_mul, map_mul, map_mul, Nat.cast_mul, map_mul]
    refine mul_le_mul ((mul_le_of_le_one_right (nn _) (by rw [s0_nat hc]; exact Padic.norm_int_le_one c)).trans pv) ((mul_le_mul (it _ a m).2 (it _ b m').2 (nn _) (by positivity)).trans_eq ?_) (mul_nonneg (nn _) (nn _)) e0
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' l.le]
  have pw : ∀ b ∈ L, v (T (b ^ p)) ≤ B ^ (p + 1) * (ε * v (b ^ p)) := fun b m => by
    have x : v (D (b ^ p)) ≤ B * (ε * v (b ^ p)) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, congrArg (b ^ ·) hq, pow_succ, map_mul, show p - 1 = q by omega]
      exact (mul_le_mul pv (mul_le_mul_of_nonneg_left (d1 b m) (nn _)) (mul_nonneg (nn _) (nn _)) e0).trans_eq (by ring)
    refine t0 _ _ ?_ x
    rw [congrArg (D^[·] (b ^ p)) hq, Function.iterate_succ_apply, congrArg (B ^ ·) hq, pow_succ, mul_assoc]
    exact (it q _ (hD _ (pow_mem m p)).1).2.trans (mul_le_mul_of_nonneg_left x (by positivity))
  have sp : ∀ b ∈ L, ∀ i, v (T (s ^ i * b ^ p)) ≤ B ^ (p + 1) * (ε * v (s ^ i * b ^ p)) := fun b m i => by
    induction i with
    | zero => simpa only [pow_zero, one_mul] using pw b m
    | succ i ih =>
      rw [pow_succ' s, mul_assoc s]
      exact mu s hs _ (mul_mem (pow_mem hs i) (pow_mem m p)) (by rw [hT, mul_comm, sub_self, map_zero]; exact mul_nonneg (by positivity) (mul_nonneg e0 (nn _))) ih
  have tt : ∀ a ∈ L, v (T a) ≤ B ^ (p + 1) * (ε * v a) := fun a m => by
    obtain ⟨b, x⟩ := ex a m
    have := nn a
    replace x := x.trans ((mul_le_mul_of_nonneg_left pv this).trans_eq (mul_comm _ _))
    have y : a - ∑ i, s ^ i.1 * (b i).1 ^ p ∈ L := sub_mem m (sum_mem fun i _ => mul_mem (pow_mem hs _) (pow_mem (b i).2 _))
    have z := (s0_sub hv a _).trans (max_le le_rfl (x.trans (mul_le_of_le_one_left this e1.le)))
    rw [sub_sub_cancel] at z
    rw [← congrArg T (sub_add_cancel a (∑ i, s ^ i.1 * (b i).1 ^ p)), map_add, map_sum]
    refine (hv _ _).trans (max_le (t0 _ _ ((it p _ y).2.trans (by gcongr)) ((d1 _ y).trans (by gcongr))) (s0_sum hv _ _ (by positivity) fun i _ => (sp _ (b i).2 _).trans ?_))
    gcongr
    rw [map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (nn _) _) (pow_le_one₀ (nn _) s1)).trans ((ind b i).trans z)
  have f0 : f ≠ 0 := fun o => e1.not_ge (by simpa [o] using hf)
  have fp := v.pos f0
  have f1 : v (D f - f) ≤ ε * v f := by
    rw [show D f - f = (D f / f - 1) * f by field_simp, map_mul]; gcongr
  have f2 : v f ≤ v (D f) := by
    have := s0_sub hv (D f) (D f - f)
    rw [sub_sub_cancel] at this
    exact (le_max_iff.1 this).resolve_right (f1.trans_lt (mul_lt_of_lt_one_left fp e1)).not_ge
  have f3 : 1 ≤ v (D s) := (le_mul_iff_one_le_right fp).1 (f2.trans (hD f fL).2)
  have f4 : ∀ n, v (D^[n + 1] f - D f) ≤ B ^ n * (ε * v f) := fun n => by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [← sub_add_sub_cancel _ (D^[n + 1] f), Function.iterate_succ_apply _ (n + 1), ← iterate_map_sub]
      exact (hv _ _).trans (max_le ((it _ _ (sub_mem (hD f fL).1 fL)).2.trans (by gcongr)) (ih.trans (by gcongr; omega)))
  have f5 := f4 q
  rw [← hq] at f5
  have e : (D^[p] a - D a) * (D s * D f) = T a * D f - T f * D a + D a * (D^[p] f - D f) * D s := by rw [hT, hT]; ring
  have g0 := fp.trans_le f2
  have := nn a
  have two := hp.out.two_le
  refine le_of_mul_le_mul_right ?_ (mul_pos (v.pos d0) g0)
  rw [← map_mul, ← map_mul, e, map_mul]
  refine (hv _ _).trans (max_le ((s0_sub hv _ _).trans (max_le ?_ ?_)) ?_) <;> simp only [map_mul]
  · calc _ ≤ B ^ (p + 1) * (ε * v a) * (1 * v (D f)) := by rw [one_mul]; gcongr; exact tt a aL
      _ ≤ B ^ (2 * p) * (ε * v a) * (v (D s) * v (D f)) := by gcongr; omega
      _ = _ := by ring
  · calc _ ≤ B ^ (p + 1) * (ε * v f) * (v a * v (D s)) := mul_le_mul (tt f fL) (hD a aL).2 (nn _) (by positivity)
      _ ≤ B ^ (2 * p) * (ε * v (D f)) * (v a * v (D s)) := by gcongr; omega
      _ = _ := by ring
  · calc _ ≤ B * v a * (B ^ q * (ε * v f)) * v (D s) := mul_le_mul_of_nonneg_right (mul_le_mul (d1 a aL) f5 (nn _) (by positivity)) (nn _)
      _ = B ^ (q + 1) * (ε * v f) * (v a * v (D s)) := by ring
      _ ≤ B ^ (2 * p) * (ε * v (D f)) * (v a * v (D s)) := by gcongr; omega
      _ = _ := by ring
end ProPGrothendieck.CurveTowers.U
