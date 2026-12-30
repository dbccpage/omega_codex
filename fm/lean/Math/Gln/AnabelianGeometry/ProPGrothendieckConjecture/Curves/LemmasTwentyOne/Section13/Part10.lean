import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v v₀ : AbsoluteValue F ℝ} {L : IntermediateField (Qb p) F}
  {S S₀ : Set (ValuationSubring F)} {A A₀ : Subring F} {s : F} {φ : A →+* (Qb p)⟦X⟧} {φ₀ : A₀ →+* (Qb p)⟦X⟧}
variable (v L S A s φ) in
structure dyK : Prop where
  hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  gs : CircleCoordinateCondition (p := p) v s
  sL : s ∈ L
  mem : ∀ a, a ∈ A ↔ a ∈ L ∧ v a ≤ 1 ∧ ∀ V ∈ S, a ∈ V
  fr : ∀ a ∈ L, ∃ b ∈ A, b ≠ 0 ∧ a * b ∈ A
  gr : ∀ a : A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖) (v a)
  ex : ∃ V ∈ S, V.valuation s < 1
  pl : ∀ V ∈ S, IsPlaceTrivialOnConstants (Qb p) V ∧ ∃ c : Qb p, ‖c‖ < 1 ∧ V.valuation (s - algebraMap _ _ c) < 1
  dv : ∀ V ∈ S, ∀ c : Qb p, ‖c‖ < 1 → V.valuation (s - algebraMap _ _ c) < 1 → ∀ a : A, ∃ (b : Qb p) (a' : A), ‖b‖ ≤ 1 ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    a.1 = algebraMap _ _ b + (s - algebraMap _ _ c) * a' ∧ φ a = C b + (X - C c) * φ a'

theorem ne_of_gs (g : CircleCoordinateCondition (p := p) v s) (c : Qb p) : s - algebraMap _ _ c ≠ 0 := fun h => by
  have := g c
  rw [h, map_zero] at this
  exact absurd (this ▸ le_max_left 1 ‖c‖ :) (by norm_num)

theorem gs_absoluteValue_property {D W} (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (g : CircleCoordinateCondition (p := p) v s) (h : T.L.IsDiscParameter₂ v D L W s) : ∃ φ, dyK v L {V | T.L.PlaceLiesInLocalDisc p W V} W.A s φ := by
  obtain ⟨-, un, m, -, fr, hs, φ, e, h1, h2, h3⟩ := h
  refine ⟨φ, hc, g, un.1, m, fun a ha => (fr a ha).1, fun a => (h1 a).2.1, by simpa using h2 0 (by simp), fun V hV => ⟨hV.1, ?_⟩, fun V hV c c1 l a => ?_⟩
  · obtain ⟨c, c1, c2⟩ := hV.2 s hs
    exact ⟨c, c2 un.2.1, c1⟩
  obtain ⟨b, -, b1, b2⟩ := (h3 V c hV l).2 a
  have cA : algebraMap _ F c ∈ W.A := (m _).2 ⟨L.algebraMap_mem c, (hc c).trans_le c1.le, fun V hV => algebraMap_mem_of_Pl hV.1 c⟩
  have e1 : a.1 = algebraMap _ _ b + (s - algebraMap _ _ c) * ((a.1 - algebraMap _ _ b) / (s - algebraMap _ _ c)) := by
    rw [mul_div_cancel₀ _ (ne_of_gs g c), add_sub_cancel]
  have bA : algebraMap _ F b ∈ W.A := by
    rw [← sub_eq_iff_eq_add.2 e1]
    exact sub_mem a.2 (mul_mem (sub_mem hs cA) b2)
  refine ⟨b, ⟨_, b2⟩, hc b ▸ ((m _).1 bA).2.1, b1, e1, ?_⟩
  rw [← (h1 ⟨_, bA⟩).1 b rfl, ← (h1 ⟨_, cA⟩).1 c rfl, ← e, ← map_sub, ← map_mul, ← map_add]
  exact congrArg φ (Subtype.ext e1)

theorem dyK.zero (K : dyK v L S A s φ) {V} (hV : V ∈ S) (l : V.valuation s < 1) (a : A) : ∃ (b : Qb p) (a' : A), ‖b‖ ≤ 1 ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    a.1 = algebraMap _ _ b + s * a' ∧ φ a = C b + X * φ a' := by
  simpa using K.dv V hV 0 (by simp) (by simpa using l) a

theorem eq_zero_of_pl_of_valuation_lt_one {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (l : V.valuation (algebraMap _ _ c) < 1) : c = 0 := by
  by_contra o
  exact l.ne (valuation_algebraMap_eq_one_of_Pl h o)

theorem abv_le_one_of_larger_disc {κ₀ : Qb p} (K₀ : dyK v₀ L S₀ A₀ (algebraMap _ _ κ₀ * s) φ₀) (K : dyK v L S A s φ) (hS : S ⊆ S₀) (k1 : ‖κ₀‖ ≤ 1) (a : A₀) : v a ≤ 1 := by
  obtain ⟨V, hV, l⟩ := K.ex
  have pl := (K.pl V hV).1
  have ml : ∀ (c : Qb p) z, V.valuation z < 1 → V.valuation (algebraMap _ _ c * z) < 1 := fun c z h => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (algebraMap_mem_of_Pl pl c))).trans_lt h
  have s0 : s ≠ 0 := by simpa using ne_of_gs K.gs 0
  have key : ∀ n (a : A₀) (κ : Qb p) (u : A), u.1 = algebraMap _ _ κ * a → ‖coeff n (φ u)‖ ≤ ‖κ‖ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a κ u e
      obtain ⟨b, a', b1, b2, b3, -⟩ := K₀.zero (hS hV) (ml _ _ l) a
      obtain ⟨d, u', -, d2, d3, d4⟩ := K.zero hV l u
      have : κ * b - d = 0 := eq_zero_of_pl_of_valuation_lt_one pl (by
        have := (V.valuation.map_sub _ _).trans_lt (max_lt d2 (ml κ _ b2))
        rwa [e, show ∀ k a b d : F, k * a - d - k * (a - b) = k * b - d from fun _ _ _ _ => by ring, ← map_mul, ← map_sub] at this)
      obtain rfl := sub_eq_zero.1 this
      rw [d4]
      cases n with
      | zero => simpa using mul_le_of_le_one_right (norm_nonneg κ) b1
      | succ n =>
        rw [map_add, coeff_succ_X_mul, coeff_C, if_neg n.succ_ne_zero, zero_add]
        refine (ih n n.lt_succ_self a' (κ * κ₀) u' (mul_left_cancel₀ s0 ?_)).trans (by simpa using mul_le_of_le_one_right (norm_nonneg κ) k1)
        rw [map_mul] at d3 ⊢
        linear_combination e - d3 + algebraMap _ F κ * b3
  have a1 : 0 < v a + 1 := by positivity
  obtain ⟨κ, k0, k2⟩ := NormedField.exists_norm_lt (Qb p) (inv_pos.2 a1)
  have m := (K₀.mem _).1 a.2
  have uA : algebraMap _ F κ * a ∈ A := (K.mem _).2 ⟨mul_mem (L.algebraMap_mem κ) m.1, by
    rw [map_mul, K.hc]
    rw [lt_inv_comm₀ k0 a1] at k2
    rw [← le_inv_mul_iff₀ k0]
    linarith, fun V hV => mul_mem (algebraMap_mem_of_Pl (K.pl V hV).1 κ) (m.2.2 V (hS hV))⟩
  obtain ⟨n, e⟩ := (K.gr ⟨_, uA⟩).1
  have := e.symm.trans_le (key n a κ ⟨_, uA⟩ rfl)
  rw [map_mul, K.hc] at this
  exact (mul_le_iff_le_one_right k0).1 this

variable (S s) in
def hasOrdersInDisc (g : F) (e : Qb p →₀ ℤ) : Prop := ∀ V ∈ S, ∀ c : Qb p, V.valuation (s - algebraMap _ _ c) < 1 → V.valuation g = V.valuation (s - algebraMap _ _ c) ^ e c

theorem dyK.pos (K : dyK v L S A s φ) (V : ValuationSubring F) (c : Qb p) : V.valuation (s - algebraMap _ _ c) ≠ 0 := (map_ne_zero _).2 (ne_of_gs K.gs c)

theorem dyK.one (K : dyK v L S A s φ) (c : Qb p) (n : ℤ) : hasOrdersInDisc S s ((s - algebraMap _ _ c) ^ n) (Finsupp.single c n) := fun V hV d l => by
  rw [map_zpow₀]
  by_cases h : c = d
  · simp [h]
  have := valuation_algebraMap_eq_one_of_Pl (K.pl V hV).1 (sub_ne_zero.2 (Ne.symm h))
  rw [Finsupp.single_eq_of_ne (Ne.symm h), zpow_zero, show s - algebraMap _ _ c = s - algebraMap _ _ d + algebraMap _ _ (d - c) by rw [map_sub]; ring,
    V.valuation.map_add_eq_of_lt_right (this ▸ l), this, one_zpow]

theorem dyK.mul (K : dyK v L S A s φ) {g h e f} (a : hasOrdersInDisc (p := p) S s g e) (b : hasOrdersInDisc S s h f) : hasOrdersInDisc S s (g * h) (e + f) := fun V hV d l => by
  rw [map_mul, a V hV d l, b V hV d l, Finsupp.add_apply, zpow_add₀ (K.pos V d)]

theorem dyK.all (K : dyK v L S A s φ) (e : Qb p →₀ ℤ) : ∃ h ∈ L, hasOrdersInDisc S s h e := by
  induction e using Finsupp.induction_linear with
  | zero => exact ⟨1, one_mem _, fun _ _ _ _ => by simp⟩
  | add e f a b =>
    obtain ⟨g, a1, a2⟩ := a
    obtain ⟨h, b1, b2⟩ := b
    exact ⟨_, mul_mem a1 b1, K.mul a2 b2⟩
  | single c n => exact ⟨_, zpow_mem (sub_mem K.sL (L.algebraMap_mem c)) n, K.one c n⟩

theorem dyK.fac (K : dyK v L S A s φ) (g) (hg : g ∈ L) (g0 : g ≠ 0) : ∃ e, hasOrdersInDisc (p := p) S s g e := by
  have key : ∀ n (a : A), a.1 ≠ 0 → ‖coeff n (φ a)‖ = v a → ∃ e, hasOrdersInDisc (p := p) S s a e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a a0 e
      by_cases h : ∀ V ∈ S, V.valuation a = 1
      · exact ⟨0, fun V hV _ _ => by simpa using h V hV⟩
      push Not at h
      obtain ⟨V, hV, h⟩ := h
      replace h := ((V.valuation_le_one_iff _).2 (((K.mem _).1 a.2).2.2 V hV)).lt_of_ne h
      obtain ⟨pl, c, c1, c2⟩ := K.pl V hV
      obtain ⟨b, u, -, b2, b3, b4⟩ := K.dv V hV c c1 c2 a
      obtain rfl : b = 0 := eq_zero_of_pl_of_valuation_lt_one pl (by simpa using (V.valuation.map_sub _ _).trans_lt (max_lt h b2))
      rw [map_zero, zero_add] at b3 b4
      have u0 : u.1 ≠ 0 := fun o => a0 (by rw [b3, o, mul_zero])
      have vu : v a = v u := by rw [b3, map_mul, K.gs, max_eq_left c1.le, one_mul]
      have sm : ∀ n, ‖c * coeff n (φ u)‖ < v u := fun n => by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left ((K.gr u).2 ⟨n, rfl⟩) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (v.pos u0) c1)
      rw [b4, sub_mul, map_sub, coeff_C_mul, vu] at e
      cases n with
      | zero => exact absurd (by simpa using e) (by simpa using (sm 0).ne)
      | succ n =>
        rw [coeff_succ_X_mul] at e
        obtain ⟨f, hf⟩ := ih n n.lt_succ_self u u0 (((K.gr u).2 ⟨n, rfl⟩).eq_of_not_lt fun o => e.not_lt (by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt o (by rw [norm_neg]; exact sm _))))
        exact ⟨_, by simpa only [zpow_one, ← b3] using K.mul (K.one c 1) hf⟩
  have k2 : ∀ a ∈ A, a ≠ 0 → ∃ e, hasOrdersInDisc (p := p) S s a e := fun a ha a0 => (K.gr ⟨a, ha⟩).1.elim fun n e => key n ⟨a, ha⟩ a0 e
  obtain ⟨b, b1, b0, b2⟩ := K.fr g hg
  obtain ⟨e, he⟩ := k2 _ b1 b0
  obtain ⟨f, hf⟩ := k2 _ b2 (mul_ne_zero g0 b0)
  refine ⟨f - e, fun V hV c l => ?_⟩
  rw [Finsupp.sub_apply, zpow_sub₀ (K.pos V c), ← he V hV c l, ← hf V hV c l, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero _).2 b0)]

theorem dyK.unit (K : dyK v L S A s φ) {q : ℕ} (q0 : q ≠ 0) (g) (hg : g ∈ L) (H : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ h ∈ L, V.valuation (g * h ^ q) = 1) :
    ∃ h ∈ L, ∃ (μ : Qb p) (a : A), ‖μ‖ ≤ 1 ∧ g * h ^ q = 1 + algebraMap _ _ μ * s + s ^ 2 * a := by
  obtain ⟨O, hO, lO⟩ := K.ex
  have g0 : g ≠ 0 := fun o => by simpa [o] using H O (K.pl O hO).1
  obtain ⟨e, he⟩ := K.fac g hg g0
  obtain ⟨h, hL, hh⟩ := K.all (e.mapRange (fun n => -(n / q)) (by simp))
  have un : ∀ V ∈ S, V.valuation (g * h ^ q) = 1 := fun V hV => by
    obtain ⟨pl, c, -, l⟩ := K.pl V hV
    obtain ⟨w, wL, hw⟩ := H V pl
    obtain ⟨f, hf⟩ := K.fac w wL fun o => by simp [o, q0] at hw
    rw [map_mul, map_pow, he V hV c l] at hw ⊢
    rw [hf V hV c l, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (K.pos V c), zpow_eq_one_iff_right₀ zero_le l.ne, add_eq_zero_iff_eq_neg, ← neg_mul] at hw
    rw [hh V hV c l, Finsupp.mapRange_apply, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (K.pos V c), hw, Int.mul_ediv_cancel _ (by exact_mod_cast q0)]
    simp
  have uL : g * h ^ q ∈ L := mul_mem hg (pow_mem hL q)
  generalize hu : g * h ^ q = u at un uL
  have u0 : u ≠ 0 := fun o => by simpa [o] using un O hO
  obtain ⟨κ, hκ⟩ : ∃ κ : Qb p, ‖κ‖ = v u := by
    obtain ⟨b, b1, b0, b2⟩ := K.fr u uL
    obtain ⟨n, e1⟩ := (K.gr ⟨_, b1⟩).1
    obtain ⟨m, e2⟩ := (K.gr ⟨_, b2⟩).1
    refine ⟨coeff m (φ ⟨_, b2⟩) / coeff n (φ ⟨_, b1⟩), ?_⟩
    simp only at e1 e2
    rw [norm_div, e1, e2, map_mul, mul_div_cancel_right₀ _ (v.pos b0).ne']
  have mk : ∀ κ : Qb p, ‖κ‖ = v u → u / algebraMap _ _ κ ∈ A ∧ (u / algebraMap _ _ κ)⁻¹ ∈ A := fun κ hκ => by
    have k0 : κ ≠ 0 := norm_pos_iff.1 (hκ ▸ v.pos u0)
    have m := div_mem uL (L.algebraMap_mem κ)
    have v1 : v (u / algebraMap _ _ κ) = 1 := by rw [map_div₀, K.hc, hκ, div_self (v.pos u0).ne']
    have V1 : ∀ V ∈ S, V.valuation (u / algebraMap _ _ κ) = 1 := fun V hV => by rw [map_div₀, un V hV, valuation_algebraMap_eq_one_of_Pl (K.pl V hV).1 k0, div_one]
    exact ⟨(K.mem _).2 ⟨m, v1.le, fun V hV => (V.valuation_le_one_iff _).1 (V1 V hV).le⟩,
      (K.mem _).2 ⟨inv_mem m, by rw [map_inv₀, v1, inv_one], fun V hV => (V.valuation_le_one_iff _).1 (by rw [map_inv₀, V1 V hV, inv_one])⟩⟩
  have k0 : κ ≠ 0 := norm_pos_iff.1 (hκ ▸ v.pos u0)
  have k1 : algebraMap _ F κ ≠ 0 := (map_ne_zero _).2 k0
  obtain ⟨t, a, t1, -, t2, t3⟩ := K.zero hO lO ⟨_, (mk κ hκ).1⟩
  obtain ⟨r, b, r1, -, -, r3⟩ := K.zero hO lO ⟨_, (mk κ hκ).2⟩
  have tr : t * r = 1 := by
    have : (⟨_, (mk κ hκ).1⟩ * ⟨_, (mk κ hκ).2⟩ : A) = 1 := Subtype.ext (mul_inv_cancel₀ (div_ne_zero u0 k1))
    have := congrArg (fun z => constantCoeff (φ z)) this
    simp only [map_mul φ, t3, r3] at this
    simpa using this
  obtain ⟨μ, c, m1, -, m2, -⟩ := K.zero hO lO a
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r / κ) (Nat.pos_of_ne_zero q0)
  have rA : algebraMap _ F r ∈ A := (K.mem _).2 ⟨L.algebraMap_mem r, (K.hc r).trans_le r1, fun V hV => algebraMap_mem_of_Pl (K.pl V hV).1 r⟩
  refine ⟨algebraMap _ _ z * h, mul_mem (L.algebraMap_mem z) hL, r * μ, ⟨_, rA⟩ * c, by rw [norm_mul]; exact mul_le_one₀ r1 (norm_nonneg _) m1, ?_⟩
  have tr' : algebraMap _ F t * algebraMap _ F r = 1 := by rw [← map_mul, tr, map_one]
  simp only at t2
  rw [mul_pow, ← map_pow, hz, map_div₀, mul_left_comm, hu, map_mul, Subring.coe_mul, div_mul_comm, t2, m2]
  linear_combination tr'
end ProPGrothendieck.CurveTowers.U.M
