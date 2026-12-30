import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LinearConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.PlacesAbovePrime
noncomputable section
namespace ArtinSoluble.L.Construct
open R.Construct
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 LieOverSamePlace)
variable {p : ℕ} [hp : Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {Bz : Z.Base p} {g h d : GQ} {v : QPlace}

theorem apply_sqrt {a : ℚ} {x : Qb} (hx : x ^ 2 = a) (g : GQ) : g x = (quadChar a g : ℤ) * x := by
  have k := (quadChar_eq_one (g := g)).trans (mem_gal_sqrtField_iff hx)
  rcases Int.units_eq_one_or (quadChar a g) with e | e
  · simpa [e] using k.1 e
  · simpa [e] using (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hx, map_ratCast] : g x ^ 2 = x ^ 2)).resolve_left
      (by rw [← k, e]; decide)

theorem quadChar_mul {a b : ℚ} (h : a * b ≠ 0) (g : GQ) : quadChar (a * b) g = quadChar a g * quadChar b g := by
  have s : (ArtinGalois.Data.sq a * ArtinGalois.Data.sq b) ^ 2 = (a * b : ℚ) := by simp [mul_pow, sq_spec]
  refine Units.ext (Int.cast_injective (mul_right_cancel₀ (ne_zero_pow two_ne_zero (s.trans_ne (Rat.cast_ne_zero.2 h))) ?_))
  rw [← apply_sqrt s, map_mul, apply_sqrt (sq_spec a), apply_sqrt (sq_spec b)]; push_cast; ring

variable (d2) in
abbrev chE : GQ →* ℤˣ := quadChar (-(d2.q1 : ℚ))
variable (d2) in
abbrev chR : GQ →* ℤˣ := quadChar ((d2.l1 : ℚ) * d2.l2)

theorem mem_k_iff : g ∈ Gal d2.k ↔ (chE d2 g = 1 ∧ quadChar (-(d2.q2 : ℚ)) g = 1) ∧ chR d2 g = 1 := by
  simp only [quadChar_eq_one, ← R.Construct.mem_sup]; rfl

theorem mem_gal_kp_of_mem_gal_k (h : g ∈ Gal d2.k) : g ∈ Gal d2.kp := by
  obtain ⟨⟨a, b⟩, c⟩ := mem_k_iff.1 h
  refine mem_sup.2 ⟨quadChar_eq_one.1 ?_, quadChar_eq_one.1 c⟩
  rw [← neg_mul_neg, quadChar_mul (by simp [d2.prime.1.ne_zero, d2.prime.2.1.ne_zero]), a, b, mul_one]

theorem dec_split (d3 : I3 p d1 d2) (hv : v.char = p) (hd : d ∈ v.D) : chE d2 d = 1 ∧ quadChar (-(d2.q2 : ℚ)) d = 1 :=
  (mem_sup.1 (mem_Gal.2 (d3.split _ v.isMaximal (isOver hv).2 d (v.D_eq.le hd) 1))).imp quadChar_eq_one.2 quadChar_eq_one.2

theorem exists_inert (d3 : I3 p d1 d2) (hv : v.char = p) : ∃ d ∈ v.D, chR d2 d = -1 := by
  by_contra! n
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (ArtinGalois.Data.sq (d2.l1 * d2.l2))).2 fun σ => by
    obtain ⟨d, hd, e⟩ := d3.inert.2 _ v.isMaximal (isOver hv).2 σ
    exact (e _ (IntermediateField.mem_adjoin_simple_self _ _)).symm.trans
      ((mem_gal_sqrtField_iff (sq_spec _)).1 (quadChar_eq_one.1 ((Int.units_eq_one_or _).resolve_right (n d (v.D_eq.ge hd)))))
  obtain ⟨m, hm⟩ : IsSquare (d2.l1 * d2.l2) := Rat.isSquare_natCast_iff.1 ⟨q, (algebraMap ℚ Qb).injective (by
    rw [← pow_two, map_pow, hq, sq_spec]; simp)⟩
  obtain ⟨-, -, p1, p2⟩ := d2.prime
  obtain ⟨r, rfl⟩ : d2.l1 ∣ m := or_self_iff.1 (p1.dvd_mul.1 (Dvd.intro _ hm))
  have e := (Nat.prime_dvd_prime_iff_eq p1 p2).1 ⟨r * r, mul_left_cancel₀ p1.ne_zero (by rw [hm]; ring)⟩
  simpa [e] using d2.distinct

theorem isComplexConjugation_conj₆ : GQ.IsComplexConjugation Qb.conj := ⟨Qb.toC, Qb.toComplex_conj⟩

theorem chE_conj : chE d2 Qb.conj = -1 :=
  (Int.units_eq_one_or _).resolve_left (by simp [quadChar_complexConjugation_eq_one_iff isComplexConjugation_conj₆, d2.prime.1.ne_zero])

theorem conj_mem_gal₂ (c6 : d6.Claims) : Qb.conj ∈ Gal d6.M :=
  have h := (d6.hMt _).1 (mem_Gal.2 (c6.2.2 _ isComplexConjugation_conj₆)); (d6.hM _).2 ⟨h.1, h.2.1⟩

theorem samePl_mul {k : Fld} (ht : h ∈ Gal k) : LieOverSamePlace k (Bz.inducedPlace (g * h)).ideal (Bz.inducedPlace g).ideal :=
  samePl_iff.2 ⟨_, inv_mem ht, (Bz.inducedPlace_mul _ _).symm⟩

variable (d8 Bz) in
structure CharacterWeights where
  w : GQ → ℤ
  t : ZMod p → GQ
  c6 : d6.Claims
  lin : Linear d8
  place : (Bz.inducedPlace 1).ideal = d3.P
  eq : ∀ g, chE d2 g = 1 → w g = d8.w (Bz.emb g)
  cx : ∀ g, w (g * Qb.conj) = -w g
  t_mem : ∀ a, t a ∈ Gal d2.k
  c_t : ∀ a, d6.c (t a) = a

namespace CharacterWeights
variable (W : CharacterWeights d8 Bz)

def f (g : GQ) (a : ZMod p) : ℤ := W.w (g * W.t a)

theorem chE_t (a) : chE d2 (W.t a) = 1 := (mem_k_iff.1 (W.t_mem a)).1.1
theorem s_mem (a) : d8.s a ∈ Gal d2.k := (mem_sup.1 (d8.cos.1 a)).1

include W in
theorem two (hg : chE d2 g = 1) : LieOverSamePlace d2.k (Bz.inducedPlace g).ideal d3.v0 ∨ LieOverSamePlace d2.k (Bz.inducedPlace g).ideal d3.v1 :=
  Main.BoundaryDataConstruction.two_places (W.place ▸ samePl_mul (g := 1) (quadChar_eq_one.1 hg))

theorem dist (hg : chE d2 g = 1) (x : ℤ) : (∃ a, W.w (g * d8.s a) = x) ↔ ∃ j : ℤ, |j| ≤ d3.b ∧ j * d4.κ = x := by
  have k (a) : W.w (g * d8.s a) = d8.w ((Bz.emb g).comp (d8.s a : Qb →+* Qb)) :=
    W.eq _ (by rw [map_mul, hg, (mem_k_iff.1 (s_mem a)).1.1, mul_one])
  simpa [ArtinGalois.Data.stepWeights, abs_le, k] using congrArg (x ∈ ·) (d8.dist _ (isOver (Bz.char_inducedPlace g)) (W.two hg) _ (Bz.ind_inducedPlace g))

theorem le_top (hg : chE d2 g = 1) : W.w g ≤ d3.b * d4.κ := by
  obtain ⟨j, h, e⟩ := (W.dist (g := g * (d8.s 0)⁻¹) (by simp [hg, (mem_k_iff.1 (s_mem 0)).1.1]) (W.w g)).1 ⟨0, by simp⟩
  rw [← e]; gcongr; exact le_of_abs_le h

theorem rel (hg : chE d2 g = 1) (hd : d ∈ (Bz.inducedPlace g).D) (n : chR d2 d = -1) (hk : h ∈ Gal d2.k) (hM : h ∈ Gal d6.M) :
    (LieOverSamePlace d2.k (Bz.inducedPlace g).ideal d3.v1 → W.w (g * d) + W.w (g * h) = 0) ∧ (LieOverSamePlace d2.k (Bz.inducedPlace g).ideal d3.v0 →
      W.w (g * d) + W.w (g * h) = d4.κ ∨ (W.w (g * d) = -(d3.b * d4.κ : ℤ) ∧ W.w (g * h) = W.w (g * d))) := by
  rw [W.eq (g * d) (by simp [hg, (dec_split d3 (Bz.char_inducedPlace g) hd).1]), W.eq _ (by simp [hg, (mem_k_iff.1 hk).1.1])]
  have i := Bz.ind_inducedPlace (g * d)
  rw [Bz.inducedPlace_mul, QPlace.mem_D.1 (inv_mem hd)] at i
  refine W.lin.opposite _ _ _ _ i (Bz.ind_inducedPlace _) (samePl_mul (mem_sup.2 ⟨hk, hM⟩)).symm ?_
  by_contra! e
  exact absurd (n.symm.trans (mem_k_iff.1 (mem_Gal.2 fun x hx =>
    ((Bz.emb g).injective (e x hx)).trans (mem_Gal.1 hk x hx))).2) (by decide)

theorem w_mul_M (g) (hM : h ∈ Gal d6.M) : W.w (g * h) = chE d2 h * W.w g := by
  have cM := conj_mem_gal₂ W.c6
  have a (g h) (hM : h ∈ Gal d6.M) (hh : chE d2 h = 1) (hg : chE d2 g = 1) : W.w (g * h) = W.w g := by
    obtain ⟨d, hd, n⟩ := exists_inert d3 (Bz.char_inducedPlace g)
    have r := W.rel hg hd n ((mem_k ((d6.hM _).1 hM).1).2 hh) hM
    have s := W.rel hg hd n (one_mem _) (one_mem _)
    rw [mul_one] at s
    have := W.le_top hg
    have := W.le_top (g := g * h) (by simp [hg, hh])
    have := d4.pos
    rcases W.two hg with k | k
    · have := r.2 k; have := s.2 k; omega
    · have := r.1 k; have := s.1 k; omega
  have b (h) (hM : h ∈ Gal d6.M) (hh : chE d2 h = 1) : W.w (g * h) = W.w g := by
    refine (Int.units_eq_one_or _).elim (a g h hM hh) fun hg => ?_
    simpa [← mul_assoc, W.cx] using a (g * Qb.conj) _ (mul_mem (mul_mem (inv_mem cM) hM) cM) (by simp [hh]) (by simp [hg, chE_conj])
  rcases Int.units_eq_one_or (chE d2 h) with e | e
  · simp [e, b h hM e]
  · simp [e, ← b _ (mul_mem hM cM) (by simp [e, chE_conj]), ← mul_assoc, W.cx]

theorem w_mul (g) (hh : h ∈ Gal d2.kp) : W.w (g * h) = chE d2 h * W.f g (d6.c h) := by
  have t := mem_gal_kp_of_mem_gal_k (W.t_mem (d6.c h))
  have m := mul_mem (inv_mem t) hh
  have e := d6.cocyc _ t _ m
  rw [mul_inv_cancel_left, W.c_t, left_eq_add, ω_eq] at e
  simpa [mul_assoc, W.chE_t, f] using W.w_mul_M (g * W.t (d6.c h))
    ((d6.hM _).2 ⟨m, ((Units.isUnit _).map (Int.castRingHom _)).mul_right_eq_zero.1 e⟩)

theorem f_mul (g) (hh : h ∈ Gal d2.kp) (a) : W.f (g * h) a = chE d2 h * W.f g (d6.c h + d2.ω h * a) := by
  have t := mem_gal_kp_of_mem_gal_k (W.t_mem a)
  rw [f, mul_assoc, W.w_mul g (mul_mem hh t), d6.cocyc _ hh _ t, W.c_t, map_mul, W.chE_t, mul_one]

theorem f_dec (g) (hv : v.char = p) (hd : d ∈ v.D) (e : chR d2 d = 1) (a) : W.f (g * d) a = W.f g a := by
  have s := dec_split d3 hv hd
  obtain ⟨m, c, o⟩ := (d6.hMt _).1 (mem_Gal.2 (W.c6.2.1 _ (isOver hv) d ⟨v.D_eq.le hd, mem_gal_kp_of_mem_gal_k (mem_k_iff.2 ⟨s, e⟩)⟩))
  simp [W.f_mul g m, c, o, s.1]

theorem range (V : Basic) (hb : V.b = d3.b) (hκ : V.κ = d4.κ) (g) : ∃ e : ZMod p ≃ Fin V.N, ∀ a, W.f g a = V.wt (e a) := by
  obtain ⟨h, hh, hg⟩ : ∃ h ∈ Gal d2.kp, chE d2 (g * h) = 1 := (Int.units_eq_one_or (chE d2 g)).elim
    (fun e => ⟨1, one_mem _, by simpa⟩) fun e => ⟨_, ((d6.hM _).1 (conj_mem_gal₂ W.c6)).1, by simp [e, chE_conj]⟩
  have (i : Fin V.N) : ∃ a, W.f g a = V.wt i := by
    have : (i : ℕ) < 2 * V.b + 1 := i.2
    obtain ⟨a, e⟩ := (W.dist hg (chE d2 h * V.wt i)).2 ⟨chE d2 h * ((i : ℕ) - V.b), by
      rw [abs_mul, Int.isUnit_iff_abs_eq.1 (Units.isUnit _), one_mul, abs_le]; omega, by simp [Basic.wt, Basic.top, hκ]; ring⟩
    rw [mul_assoc, W.w_mul g (mul_mem hh (mem_gal_kp_of_mem_gal_k (s_mem a))), map_mul, (mem_k_iff.1 (s_mem a)).1.1, mul_one] at e
    exact ⟨_, (Units.mul_right_inj _).1 e⟩
  choose e he using this
  have bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun i j k => Fin.ext (by simpa [he, Basic.wt, hκ, d4.pos.ne'] using congrArg (W.f g) k),
      by rw [Fintype.card_fin, ZMod.card, Basic.N, hb, ← d3.hb]⟩
  exact ⟨(Equiv.ofBijective e bij).symm, bij.2.forall.2 fun i => by simp [he]⟩

theorem injective (g) : Function.Injective (W.f g) := fun a b h =>
  let ⟨e, he⟩ := W.range ⟨_, _⟩ rfl rfl g
  e.injective (Fin.ext (by simpa [he, Basic.wt, d4.pos.ne'] using h))

theorem opposite (hg : chE d2 g = 1) (hd : d ∈ (Bz.inducedPlace g).D) (n : chR d2 d = -1) : (∀ a, W.f g a + W.f (g * d) a = 0) ∨
    ∃ i, (W.f (g * d) i = -(d3.b * d4.κ) ∧ W.f g i = -(d3.b * d4.κ)) ∧ ∀ a ≠ i, W.f g a + W.f (g * d) a = d4.κ := by
  have r (a) := W.rel (g := g * W.t a) (d := (W.t a)⁻¹ * d * W.t a) (by simp [hg, W.chE_t])
    (by simpa [Bz.inducedPlace_mul, QPlace.mem_D_smul, mul_assoc] using hd) (by simp [n]) (one_mem _) (one_mem _)
  simp only [← mul_assoc, mul_inv_cancel_right, mul_one, ← f.eq_1] at r
  refine (W.two hg).symm.imp (fun k a => (add_comm _ _).trans ((r a).1 ((samePl_mul (W.t_mem a)).trans k))) fun k => ?_
  replace r := fun a => (r a).2 ((samePl_mul (W.t_mem a)).trans k)
  obtain ⟨i, hi⟩ : ∃ i, W.f g i = -(d3.b * d4.κ) :=
    let ⟨e, he⟩ := W.range ⟨_, _⟩ rfl rfl g; ⟨e.symm ⟨0, Nat.succ_pos _⟩, by simp [he, Basic.wt, Basic.top]⟩
  have : W.f (g * d) i ≤ _ := W.le_top (by simp [hg, W.chE_t, (dec_split d3 (Bz.char_inducedPlace g) hd).1])
  have := d4.pos
  exact ⟨i, by have := r i; omega, fun a ha => by have := r a; have := (W.injective g).ne ha; omega⟩

theorem generic {I : Type} [Fintype I] (hv : v.char = p) (d : I → GQ) (hd : ∀ i, d i ∈ v.D) {o : I} (n : chR d2 (d o) = -1)
    {a b : ZMod p} (h : ∀ γ, ∑ i, W.f (γ * d i) a = ∑ i, W.f (γ * d i) b) : a = b := by
  obtain ⟨u, hu, r, hr, ne⟩ : ∃ u : QPlace, u.char = d6.l6 ∧ ∃ r ∈ u.I, d6.c r ≠ 0 := by
    obtain ⟨P, hP, k⟩ := d6.ram
    refine ⟨⟨P, hP.1⟩, QPlace.char_eq_of_mem d6.new.1 hP.2, ?_⟩
    by_contra! z
    exact k ⟨0, fun g hg => by simpa using z g hg.1⟩
  have sp {u : QPlace} (hu : u.char = d6.l6) {r} (hr : r ∈ u.I) : r ∈ Gal d2.k ∧ d2.ω r = 1 :=
    (mem_sup.1 (mem_sup.1 (mem_Gal.2 (d6.split _ u.isMaximal (isOver hu).2 r (u.D_eq.le (u.I_le_D hr)) 1))).1).imp id
      fun h => (ω_eq _).trans (congrArg Units.val (quadChar_eq_one.2 h))
  have rot {u : QPlace} (hu : u.char = d6.l6) {r} (hr : r ∈ u.I) (g a) : W.f (g * r) a = W.f g (d6.c r + a) := by
    obtain ⟨k, o⟩ := sp hu hr
    simp [W.f_mul g (mem_gal_kp_of_mem_gal_k k), o, (mem_k_iff.1 k).1.1]
  have pow (m : ℕ) : d6.c (r ^ m) = m * d6.c r := by
    induction m with
    | zero => simpa using ((d6.hM 1).1 (one_mem _)).2
    | succ m ih =>
      rw [pow_succ', d6.cocyc _ (mem_gal_kp_of_mem_gal_k (sp hu hr).1) _ (mem_gal_kp_of_mem_gal_k (sp hu (pow_mem hr m)).1), ih, (sp hu hr).2]; push_cast; ring
  have (x : ZMod p) : ∃ s ∈ u.I, d6.c s = x := ⟨_, pow_mem hr (x / d6.c r).val, by simp [pow, ne]⟩
  choose s hs cs using this
  have key (x i a) : W.f (s x * d i) a = if chR d2 (d i) = 1 then W.f 1 (x + a) else W.f (d o) a := by
    split_ifs with k
    · simpa [W.f_dec _ hv (hd i) k, cs] using rot hu (hs x) 1 a
    have hu' : ((d o)⁻¹ • u).char = d6.l6 := by simpa using hu
    have m : (d o)⁻¹ * s x * d o ∈ ((d o)⁻¹ • u).I := by simpa [QPlace.mem_I_smul, mul_assoc] using hs x
    have z : d6.c ((d o)⁻¹ * s x * d o) = 0 := by_contra fun z => by
      obtain ⟨t, ht, e⟩ := samePl_iff.1 (W.lin.one _ _ (isOver hu') (isOver hu) ⟨_, m, z⟩ ⟨r, hr, ne⟩)
      have := (mem_k_iff.1 (mem_sup.1 (mem_sup.1 (mem_Gal.2 (d6.split _ u.isMaximal (isOver hu).2 (d o * t)
        (u.D_eq.le (QPlace.mem_D.2 (by rw [mul_smul, e, smul_inv_smul]))) 1))).1).1).2
      rw [map_mul, n, quadChar_eq_one.2 (mem_sup.1 ht).2] at this
      exact absurd this (by decide)
    have e := rot hu' m (d o) a
    rw [z, ← W.f_dec _ hv (mul_mem (inv_mem (hd o)) (hd i)) (by simp [n, (Int.units_eq_one_or _).resolve_left k])] at e
    simpa [mul_assoc] using e
  have e := Finset.sum_congr (s₁ := .univ) rfl fun x _ => h (s x)
  have sh (a) : ∑ x, W.f 1 (x + a) = ∑ x, W.f 1 x := Equiv.sum_comp (Equiv.addRight a) _
  simp only [key, Finset.sum_ite, Finset.sum_const, Finset.sum_add_distrib, ← Finset.smul_sum, sh, add_right_inj] at e
  have c1 : (Finset.univ.filter fun i => ¬ chR d2 (d i) = 1).card ≠ 0 := Finset.card_ne_zero.2 ⟨o, by simp [n]⟩
  exact W.injective (d o) (nsmul_right_injective c1 (nsmul_right_injective (Finset.card_ne_zero.2 Finset.univ_nonempty) e))

end CharacterWeights
end ArtinSoluble.L.Construct
