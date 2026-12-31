import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ}
private def s3R (hv : IsNonarchimedean v) : Subring F where
  carrier := {a | v a ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    change v (a * b) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ ha (v.nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (hv a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by change v (-a) ≤ 1; rw [v.map_neg]; exact ha
private theorem s3_lt (hv : IsNonarchimedean v) {x y : F} (hx : v x < 1) (hy : v y < 1) : v (x + y) < 1 := (hv x y).trans_lt (max_lt hx hy)
private theorem s3_le (hv : IsNonarchimedean v) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x + y) ≤ 1 := (hv x y).trans (max_le hx hy)
private theorem nonarchimedean_pow_sub_pow_le (hv : IsNonarchimedean v) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (n : ℕ) : v (x ^ n - y ^ n) ≤ v (x - y) := by
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (⟨x, hx⟩ : s3R hv) ⟨y, hy⟩ n
  have e : x ^ n - y ^ n = (x - y) * r.1 := congrArg Subtype.val hr
  rw [e, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) r.2
private theorem s3_fr (h2 : p ≠ 2) (hv : IsNonarchimedean v) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) : v ((x - y) ^ p - (x ^ p - y ^ p)) ≤ v (p : F) := by
  have hy' : v (-y) ≤ 1 := by rw [v.map_neg]; exact hy
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (⟨x, hx⟩ : s3R hv) ⟨-y, hy'⟩
  have e : (x + -y) ^ p = x ^ p + (-y) ^ p + p * x * -y * r.1 := by simpa using congrArg Subtype.val hr
  have e' : (x - y) ^ p - (x ^ p - y ^ p) = p * (x * -y * r.1) := by
    rw [sub_eq_add_neg x y, e, ((Fact.out : p.Prime).odd_of_ne_two h2).neg_pow]
    ring
  rw [e', map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) ((s3R hv).mul_mem ((s3R hv).mul_mem hx hy') r.2)
variable [Algebra (Qb p) F]
private theorem s3_k1 (h2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {D : Derivation (Qb p) F F}
    {L' L'' : IntermediateField (Qb p) F} {s : F} (le : L' ≤ L'') (S' : IsSmoothWithCoordinate v D L' s) (S'' : IsSmoothWithCoordinate v D L'' s) {a c : F} (ha : a ∈ L') (a1 : v a ≤ 1)
    (hcL : c ∈ L'') (h : v (a - c ^ p) < 1) : ∃ b ∈ L', v b ≤ 1 ∧ v (a - b ^ p) < 1 ∧ v (b - c) < 1 := by
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have vp : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  obtain ⟨e1, e2⟩ := s0_holds p F v D L' h2 hv hc s S'
  obtain ⟨b, hb⟩ := (e2 a ha).1
  have ve : v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1 := hb.trans_lt (by
    calc v a * v (p : F) ≤ 1 * v (p : F) := mul_le_mul_of_nonneg_right a1 (v.nonneg _)
      _ < 1 := by rwa [one_mul])
  have vS : v (∑ i, s ^ i.1 * (b i).1 ^ p) ≤ 1 := by
    have e : ∑ i, s ^ i.1 * (b i).1 ^ p = a + -(a - ∑ i, s ^ i.1 * (b i).1 ^ p) := by ring
    rw [e]
    exact s3_le hv a1 (by rw [v.map_neg]; exact ve.le)
  have b1 : v (b ⟨0, pp⟩).1 ≤ 1 := (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne').1 ((e1 b ⟨0, pp⟩).trans vS)
  have c1 : v c ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (v.nonneg _) pp.ne').1 ?_
    have e : c ^ p = a + -(a - c ^ p) := by ring
    rw [← map_pow, e]
    exact s3_le hv a1 (by rw [v.map_neg]; exact h.le)
  let β : Fin p → L'' := fun i => if i = ⟨0, pp⟩ then ⟨(b ⟨0, pp⟩).1 - c, sub_mem (le (b ⟨0, pp⟩).2) hcL⟩ else ⟨(b i).1, le (b i).2⟩
  have dS : ∑ i, s ^ i.1 * (β i).1 ^ p - ∑ i, s ^ i.1 * (b i).1 ^ p = ((b ⟨0, pp⟩).1 - c) ^ p - (b ⟨0, pp⟩).1 ^ p := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨0, pp⟩ : Fin p)]
    · simp [β]
    · intro j _ hj
      rw [show β j = ⟨(b j).1, le (b j).2⟩ from if_neg hj]
      simp
    · simp
  have vβ : v (∑ i, s ^ i.1 * (β i).1 ^ p) < 1 := by
    have e : ∑ i, s ^ i.1 * (β i).1 ^ p = (a - c ^ p) + (-(a - ∑ i, s ^ i.1 * (b i).1 ^ p) +
        (((b ⟨0, pp⟩).1 - c) ^ p - ((b ⟨0, pp⟩).1 ^ p - c ^ p))) := by linear_combination dS
    rw [e]
    exact s3_lt hv h (s3_lt hv (by rw [v.map_neg]; exact ve) ((s3_fr h2 hv b1 c1).trans_lt vp))
  have k0 := ((s0_holds p F v D L'' h2 hv hc s S'').1 β ⟨0, pp⟩).trans_lt vβ
  have bc : v ((b ⟨0, pp⟩).1 - c) < 1 := by
    have : (β ⟨0, pp⟩).1 = (b ⟨0, pp⟩).1 - c := by simp [β]
    rw [this] at k0
    exact (pow_lt_one_iff_of_nonneg (v.nonneg _) pp.ne').1 k0
  refine ⟨(b ⟨0, pp⟩).1, (b ⟨0, pp⟩).2, b1, ?_, bc⟩
  have e : a - (b ⟨0, pp⟩).1 ^ p = (a - c ^ p) + -((b ⟨0, pp⟩).1 ^ p - c ^ p) := by ring
  rw [e]
  exact s3_lt hv h (by rw [v.map_neg]; exact (nonarchimedean_pow_sub_pow_le hv b1 c1 p).trans_lt bc)
variable {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} {P : IntermediateField (Qb p) F → Prop}
private theorem s3_k2 (h2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hP : ∀ L', P L' → L' ≤ L ∧ IsSmoothWithCoordinate v D L' s)
    (hd : ∀ L', P L' → ∀ b ∈ L, ∃ L'', P L'' ∧ L' ≤ L'' ∧ b ∈ L'') {L' : IntermediateField (Qb p) F} (PL : P L') :
    ∀ (n : ℕ), ∀ a ∈ L', v a ≤ 1 → (∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ b ∈ L', v (a - b ^ p ^ n) < 1
  | 0, a, ha, _, _ => ⟨a, ha, by simp⟩
  | n + 1, a, ha, a1, ⟨b, hb, h⟩ => by
    obtain ⟨L'', P'', le, bL⟩ := hd L' PL b hb
    rw [pow_succ, pow_mul] at h
    obtain ⟨b0, b0L, b01, h1, h3⟩ := s3_k1 h2 hv hc le (hP L' PL).2 (hP L'' P'').2 ha a1 (pow_mem bL _) h
    obtain ⟨b', b'L, h4⟩ := s3_k2 h2 hv hc hP hd PL n b0 b0L b01 ⟨b, hb, h3⟩
    refine ⟨b', b'L, ?_⟩
    have b'1 : v (b' ^ p ^ n) ≤ 1 := by
      have e : b' ^ p ^ n = b0 + -(b0 - b' ^ p ^ n) := by ring
      rw [e]
      exact s3_le hv b01 (by rw [v.map_neg]; exact h4.le)
    have e : a - b' ^ p ^ (n + 1) = (a - b0 ^ p) + (b0 ^ p - (b' ^ p ^ n) ^ p) := by rw [pow_succ, pow_mul]; ring
    rw [e]
    exact s3_lt hv h1 ((nonarchimedean_pow_sub_pow_le hv b01 b'1 p).trans_lt h4)
private theorem smooth_of_directed_union (h2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hP : ∀ L', P L' → L' ≤ L ∧ IsSmoothWithCoordinate v D L' s)
    (hd : ∀ L', P L' → ∀ b ∈ L, ∃ L'', P L'' ∧ L' ≤ L'' ∧ b ∈ L'') {L0 : IntermediateField (Qb p) F} (P0 : P L0) : IsSmoothWithCoordinate v D L s := by
  classical
  obtain ⟨le0, S0'⟩ := hP L0 P0
  have fin : ∀ A : Finset F, (∀ a ∈ A, a ∈ L) → ∃ L', P L' ∧ ∀ a ∈ A, a ∈ L' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨L0, P0, by simp⟩
    | insert a A _ ih =>
      intro h
      obtain ⟨L', PL, hA⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
      obtain ⟨L'', P'', le, aL⟩ := hd L' PL a (h a (Finset.mem_insert_self _ _))
      refine ⟨L'', P'', fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact aL
      · exact le (hA x hx)
  refine ⟨⟨le0 S0'.1.1, S0'.1.2.1, fun b hb => ?_⟩, fun A => ?_, fun a a1 hy => ?_, S0'.2.2.2.1, fun a ha => ?_⟩
  · obtain ⟨L'', P'', -, bL⟩ := hd L0 P0 b hb
    exact (hP L'' P'').2.1.2.2 b bL
  · obtain ⟨L', PL, hA⟩ := fin (A.image Subtype.val) fun a ha => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      exact x.2
    obtain ⟨N, ϖ, NL, hN, hϖ, hh⟩ := (hP L' PL).2.2.1 ((A.image Subtype.val).subtype (· ∈ L'))
    exact ⟨N, ϖ, fun x hx => (hP L' PL).1 (NL hx), fun a ha => hN ⟨a.1, hA a.1 (Finset.mem_image_of_mem _ ha)⟩
      (Finset.mem_subtype.2 (Finset.mem_image_of_mem _ ha)), hϖ, hh⟩
  · obtain ⟨b0, b0L, h0⟩ := hy 0
    rw [pow_zero, pow_one] at h0
    obtain ⟨L', PL, -, bL⟩ := hd L0 P0 b0 b0L
    have b01 : v b0 ≤ 1 := by
      have e : b0 = a + -(a - b0) := by ring
      rw [e]
      exact s3_le hv a1 (by rw [v.map_neg]; exact h0.le)
    obtain ⟨c, hcc⟩ := (hP L' PL).2.2.2.1 b0 b01 fun n => by
      obtain ⟨b, hb, h⟩ := hy n
      refine s3_k2 h2 hv hc hP hd PL n b0 bL b01 ⟨b, hb, ?_⟩
      have e : b0 - b ^ p ^ n = (a - b ^ p ^ n) + -(a - b0) := by ring
      rw [e]
      exact s3_lt hv h (by rw [v.map_neg]; exact h0)
    refine ⟨c, ?_⟩
    have e : a - algebraMap (Qb p) F c = (a - b0) + (b0 - algebraMap (Qb p) F c) := by ring
    rw [e]
    exact s3_lt hv h0 hcc
  · obtain ⟨L'', P'', -, aL⟩ := hd L0 P0 a ha
    exact ⟨(hP L'' P'').1 ((hP L'' P'').2.2.2.2.2 a aL).1, ((hP L'' P'').2.2.2.2.2 a aL).2⟩
end
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
private def openStabilizer₂ (b : X.T.KK) : OpenSubgroup X.P where
  carrier := {d | X.T.af d b = b}
  mul_mem' := fun {d e} hd he => by
    change X.T.af (d * e) b = b
    rw [map_mul, RingAut.mul_apply, show X.T.af e b = b from he, show X.T.af d b = b from hd]
  one_mem' := by
    change X.T.af 1 b = b
    rw [map_one, RingAut.one_apply]
  inv_mem' := fun {d} hd => by
    change X.T.af d⁻¹ b = b
    have h : X.T.af d⁻¹ (X.T.af d b) = b := by rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
    rwa [show X.T.af d b = b from hd] at h
  isOpen' := X.T.lin.2 b
private theorem s3_mono {O O' : Subgroup X.P} (h : O ≤ O') : fx (Qb p) X.T.af O' ≤ fx (Qb p) X.T.af O :=
  fun z hz => (tower_mem_fixedField_iff X.T O z).2 fun d hd => (tower_mem_fixedField_iff X.T O' z).1 hz d (h hd)
end
theorem s3_of (hE : UnramifiedLayerBySimpleRoot) (hS : D.SL) : S3 := by
  intro p _ X w U O s nv _ OU hI hSm
  refine smooth_of_directed_union (P := fun L' => ∃ O' : OpenSubgroup X.P, O ≤ O'.toSubgroup ∧ O' ≤ U ∧ L' = fx (Qb p) X.T.af O'.toSubgroup) X.odd nv.1 nv.2 ?_ ?_
    (L0 := fx (Qb p) X.T.af U.toSubgroup) ⟨U, OU, le_rfl, rfl⟩
  · rintro _ ⟨O', OO, OU', rfl⟩
    refine ⟨s3_mono X OO, ?_⟩
    obtain ⟨η, f, fm, fc, fz, fd, e⟩ := hE p X w U O' nv OU' (hI.trans OO)
    rw [← e]
    exact hS p _ w X.D _ X.odd nv.1 nv.2 s η f hSm fm fc fz fd
  · rintro _ ⟨O', OO, OU', rfl⟩ b hb
    refine ⟨_, ⟨O' ⊓ openStabilizer₂ X b, ?_, inf_le_left.trans OU', rfl⟩, s3_mono X ?_, (tower_mem_fixedField_iff X.T _ b).2 ?_⟩
    · exact fun d hd => ⟨OO hd, (tower_mem_fixedField_iff X.T O b).1 hb d hd⟩
    · exact fun d hd => hd.1
    · exact fun d hd => hd.2
theorem s3_join (h2 : S2) (h3 : S3) : inertiaFieldSmoothClause := by
  intro p _ X w y gs I hI
  obtain ⟨s, hs⟩ := h2 p X w y gs
  refine ⟨s, hs.1.1, h3 p X w ⊤ I s gs.1 (by rw [hI]; exact isClosed_inertia₂ X w) (fun _ _ => trivial) (fun d hd => ?_) hs⟩
  have : d ∈ (I : Set X.P) := by rw [hI]; exact hd.1
  exact this
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
