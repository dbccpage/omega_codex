import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.ConductorPoleDepth
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Graph

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {R : Carrier I} {L : MarkedPrimeParameters I X} (T : Theory I X) {a : I.K}

structure Chosen (D : Poles L) (ρ : Point D.Res) (x : I.K) : Prop where
  pos : 0 < x
  slight : L.Slight x⁻¹
  pow_le : x ^ 10 ≤ L.P
  card_le : D.Q.card.val * L.P ≤ L.w
  le_card : L.ℓ * L.w ≤ D.Q.card.val * L.P ^ 3
  le_step : 2 * (L.P ^ 3 / L.w) ≤ D.step 1
  step_le : D.step 1 ≤ (x ^ 2)⁻¹
  short (q) : (D.res q ρ).val.size ≤ L.m
  gcd : (D.Q.family.mean fun q => ((D.res q ρ).val.gcd (q.ofSize L.m)).size) ≤ L.P ^ 3 / x ^ 2
  bounds : D.Bounds T one_pos (x ^ 6)
  splits {a t : I.K} (ha : 0 < a) : a ∈ Icc 1 x → t ∈ Ioc 0 (L.P * x ^ 2) →
    D.Splits T ha ρ t (x ^ 6)⁻¹ ∧ ∃ η ≤ (x ^ 15)⁻¹, ∃ φ, D.Rigid T ha t (x ^ 7) η φ

structure Orders (L : MarkedPrimeParameters I X) (κ : ℕ) (x z y : I.K) : Prop where
  slight : L.Slight x⁻¹
  large : x.Large
  ℓ_le : L.ℓ ≤ x
  le_z : x ^ 30 * (x ^ 7) ^ κ ≤ z
  P_eq : L.P = z ^ 24
  w_eq : L.w = y ^ 2
  le_y : z ^ 100 ≤ y
  le_log : z ^ 18 ≤ 2 * y.log

theorem exists_orders (L : MarkedPrimeParameters I X) (κ) : ∃ x z y, Orders L κ x z y := by
  obtain ⟨z, pz, ez⟩ := K.exists_root L.P_pos.le (n := 24) (by simp)
  obtain ⟨x, px, ex⟩ := K.exists_root pz (n := 30 + 7 * κ) (by simp)
  obtain ⟨y, py, ey⟩ := K.exists_root L.w_pos.le (n := 2) (by simp)
  have lz : z.Large := .of_pow (ez ▸ L.large_P) pz
  have lx : x.Large := .of_pow (ex ▸ lz) px
  have ly : y.Large := .of_pow (ey ▸ L.large_w) py
  have slight : L.Slight x⁻¹ := ⟨inv_pos.2 lx.pos, (30 + 7 * κ) * 24, by rw [inv_pow, pow_mul, ex, ez, inv_mul_cancel₀ L.P_pos.ne']⟩
  have le : z ^ 18 ≤ 2 * y.log := le_of_pow_le_pow_left₀ (n := 4) (by simp) (by linarith [ly.log.pos]) <| by
    have := L.wide; rw [← ez, ← ey, K.log_pow ly.pos] at this; push_cast at this; linarith
  refine ⟨x, z, y, slight, lx, ((inv_lt_inv₀ lx.pos L.ℓ_pos).1 (slight.lt_inv L.mild_ℓ)).le, by rw [← ex, ← pow_mul, pow_add],
    ez.symm, ey.symm, ?_, le⟩
  calc _ ≤ (z ^ 18) ^ 6 := by rw [← pow_mul]; exact pow_le_pow_right₀ lz.one_le (by simp)
    _ ≤ (2 * y.log) ^ 6 := by gcongr
    _ ≤ y := by have := ly.mul_log_pow_le 64 6; push_cast at this; linarith

namespace Orders
variable {κ : ℕ} {x z y : I.K} (h : Orders L κ x z y)
include h

theorem x_le (C : ℕ) {n : ℕ} (lt : n < 30 := by decide) : C * x ^ n ≤ z :=
  (h.large.mul_pow_le C lt).trans ((le_mul_of_one_le_right (pow_pos h.large.pos _).le
    (one_le_pow₀ (one_le_pow₀ h.large.one_le))).trans h.le_z)

theorem large_z : z.Large := h.large.mono (by simpa using h.x_le 1 (n := 1))

theorem z_le (C : ℕ) {n : ℕ} (lt : n < 100 := by decide) : C * z ^ n ≤ y := (h.large_z.mul_pow_le C lt).trans h.le_y

theorem large_y : y.Large := h.large_z.mono (by simpa using h.z_le 1 (n := 1))

end Orders

theorem exists_nat {a : I.K} (h : 1 ≤ a) : ∃ n : I.N, 0 < n ∧ a ≤ n.val ∧ n.val ≤ 2 * a :=
  ⟨a.ceil, K.ceil_pos (by linarith), a.le_ceil, by linarith [K.ceil_lt_add_one (a := a) (by linarith)]⟩

variable {κ : ℕ} {x z y : I.K}

set_option maxHeartbeats 600000 in
theorem Orders.exists_ready (h : Orders L κ x z y) (E : L.Efficient T) (D₀ : Poles L) (card : D₀.Q.card.val ≤ 2 * (y ^ 2 / z ^ 58)) :
    ∃ (D : Poles L) (K : _), D.Q = D₀.Q ∧ D.p₁ = D₀.p₁ ∧ 2 * (L.P ^ 3 / L.w) ≤ D.step 1 ∧ ∀ {a} (ha : 0 < a), a ∈ Icc 1 (x ^ 2) →
      D.step a < z⁻¹ ∧ D.Ready T ha K (z⁻¹ ^ 2) (x ^ 6) ∧
        ∀ t ∈ Icc 0 (L.P * x ^ 2), ∃ η ≤ (x ^ 15)⁻¹, ∃ φ, D.Rigid T ha t (x ^ 7) η φ := by
  have px := h.large.pos; have pz := h.large_z.pos; have py := h.large_y.pos
  have x₁ := h.large.one_le; have z₁ := h.large_z.one_le; have y₁ := h.large_y.one_le
  have pℓ := L.ℓ_pos; have pc := D₀.card_pos
  obtain ⟨J, pJ, J₁, J₂⟩ := exists_nat (one_le_pow₀ z₁ : 1 ≤ z ^ 17)
  obtain ⟨D, Z, eQ, ep, le, ready⟩ := Poles.exists_ready T E D₀ (a₀ := x ^ 2) (Δ₀ := z ^ 72 / y ^ 2) (Δ₁ := z ^ 72 / y) (e := z⁻¹ ^ 2)
    (one_le_pow₀ x₁) (by have := h.x_le 200 (n := 4); push_cast at this; linarith [h.P_eq, le_self_pow₀ z₁ (n := 24) (by simp)])
    (by positivity) (by positivity) (by
      have a := h.x_le 800 (n := 2); have b := h.z_le 1 (n := 73); push_cast at a b
      field_simp; linear_combination z ^ 72 * a + b) pJ (by
      have a := h.x_le 8 (n := 4); push_cast at a
      rw [K.log_div (by positivity) (by positivity), K.log_div (by positivity) py, K.log_pow py]
      have pJ := J.val_nonneg
      grw [(K.log_le_sub_one (by positivity : 0 < 2 * (x ^ 2) ^ 2)).trans (sub_le_self _ zero_le_one), J₂]
      push_cast; linear_combination (z ^ 17 * a + h.le_log) / 2) (by
      have a := h.x_le 8 (n := 3); push_cast at a
      grw [MarkedPrimeParameters.m, h.P_eq, h.w_eq, h.ℓ_le, card, ← J₁]
      field_simp; linarith)
  refine ⟨D, Z, eQ, ep, by rwa [h.P_eq, h.w_eq, ← pow_mul], fun {a} ha mem => ?_⟩
  obtain ⟨step, ready⟩ := ready ha mem
  have lt : D.step a < z⁻¹ := step.trans_lt (by have := h.z_le 2 (n := 73); push_cast at this; field_simp; linarith)
  have bd : D.Bounds T ha (x ^ 6) := ready.toBounds.mono T (by
    grw [h.ℓ_le]; linear_combination x ^ 5 * h.large.ofNat_le 200)
  refine ⟨lt, { ready with toBounds := bd }, fun t ht => ⟨(3 * x ^ 6 + 3 * x ^ 7 + 2) * z⁻¹, ?_, ?_⟩⟩
  · have a := h.x_le 9 (n := 21); have b := h.x_le 9 (n := 22); have c := h.x_le 6 (n := 15); push_cast at a b c
    field_simp; linarith
  obtain ⟨J, pJ, J₁, J₂⟩ := exists_nat (one_le_mul_of_one_le_of_one_le y₁ (one_le_pow₀ z₁ : 1 ≤ z ^ 17))
  obtain ⟨v, neg, low⟩ := ready.low
  have pm := L.m_pos; have pw := L.w_pos; have pJ' := N.val_pos.2 pJ
  refine D.exists_rigid T ha mem.1 ready.tight (low.trans (T.piece_mono _ 0 le_rfl (by linarith [D.step_pos ha]))) bd ht.1 pJ ?_ lt ?_ ?_
  · have a := h.x_le 1 (n := 2); have b := h.z_le 8 (n := 89); have c := h.z_le 2 (n := 25); push_cast at a b c
    grw [ht.2, J₂, MarkedPrimeParameters.m, h.P_eq, h.w_eq]
    linear_combination z ^ 24 * a + (y * b + c + y * y₁) / 2
  · have a := h.x_le 2 (n := 6); push_cast at a
    rw [Poles.step, eQ, div_le_iff₀ pc] at step
    grw [step, card, ← J₁]
    field_simp; linarith
  · have a := h.x_le 4 (n := 6); have b := h.z_le 1 (n := 91); push_cast at a b
    grw [J₂, MarkedPrimeParameters.m, h.P_eq, h.w_eq]
    field_simp; linear_combination z ^ 90 * a + b

set_option maxHeartbeats 1000000 in
theorem exists_chosen (seesaw : T.HasSeesaw) (E : L.Efficient T) {S : Set I.P} {ε} (lt : ε < 1)
    (most : (PrimeSet.window L.P).family.Most ε fun p => p ∈ S ∧ p.Has X.Split) :
    ∃ (D : Poles L) (ρ x : _), (∀ q ∈ D.Q, q ∈ S) ∧ D.Chosen T ρ x := by
  have good (n : ℕ) : ∃ p > n, X.Good p := by
    obtain ⟨N, h⟩ := X.eventually_good.exists_forall_of_atTop
    obtain ⟨p, le, prime⟩ := Nat.exists_infinite_primes (N + n + 1)
    exact ⟨p, by omega, h p (by omega) prime⟩
  obtain ⟨p, -, g₀⟩ := good 0
  obtain ⟨p', ne, g₁⟩ := good p
  have small p h : (P.const I p h).log < L.P := P.log_const.trans_lt ((I.real_lt.2 (lt_add_one _)).trans_le (L.large_P.real_le _))
  obtain ⟨κ, seesaw⟩ := seesaw p g₀
  obtain ⟨x, z, y, h⟩ := exists_orders L κ
  have px := h.large.pos; have pz := h.large_z.pos; have py := h.large_y.pos
  have x₂ := h.large.ofNat_le 2; have z₁ := h.large_z.one_le; have y₁ := h.large_y.one_le
  have pℓ := L.ℓ_pos; have pn := X.card_pos I
  obtain ⟨n, pos, n₁, n₂⟩ := exists_nat (a := y ^ 2 / z ^ 58)
    (by have := h.z_le 1 (n := 58); push_cast at this; field_simp; linear_combination this + y * y₁)
  have many := PrimeSet.not_isSparsePrimeSet_window ((div_lt_one L.P_pos).1 L.slight_logU_div.lt_one).le
  obtain ⟨Q, few, rfl, mem⟩ := PrimeSet.exists_subset _ many
    (most.mp ((PrimeSet.ae_notMem _ many L.few).mono fun _ => And.intro)) lt pos
  obtain ⟨D, Z, eQ, ep, le, ready⟩ := h.exists_ready T E ⟨Q, few, fun q k => (mem q k).1, fun q k => (mem q k).2.2.2,
    fun q k => (mem q k).2.1, .const I p' (X.prime g₁), by simpa, small .., 1, one_pos⟩ n₂
  obtain rfl : D.Q = Q := eQ
  have card : D.Q.card.val * L.P ≤ L.w := by
    grw [h.P_eq, h.w_eq, n₂]; field_simp; exact (h.large_z.pow (by simp)).ofNat_le 2
  have out : P.const I p (X.prime g₀) ∉ PrimeSet.window L.P := fun k => (PrimeSet.le_log L.large_P k).not_gt (small ..)
  have six : 6 ≤ L.P ^ 3 / x ^ 2 := by
    have := h.x_le 6 (n := 2); push_cast at this
    rw [h.P_eq]; field_simp; linarith [le_self_pow₀ z₁ (n := 72) (by simp)]
  obtain ⟨ρ, α, vec, short, gcd⟩ := (ready (by positivity) ⟨by nlinarith, le_rfl⟩).2.1.exists_point (a' := 2 * x) (by positivity)
    (D.free _ _ _ (by simpa) (mt (L.subset _) out) (mt (D.subset _) out)
      (fun e => ne.ne (by simpa using congrArg (·.Has (· = p')) (e.trans ep))) (.inl rfl))
    (c := p) (u := (y ^ 2 * z ^ 13)⁻¹) (s := L.P ^ 3 / x ^ 2) (mod_cast (X.prime g₀).pos)
    (P.log_const.trans (((I.is_const p).log (I.real_pos.2 (mod_cast (X.prime g₀).pos))).eq.trans (by simp))).le
    (by have := h.large (2 * p); push_cast at this; linear_combination x * this) (by positivity) (by linarith)
    ((div_le_self (pow_pos L.P_pos 3).le (by nlinarith)).trans (by unfold MarkedPrimeParameters.m; linarith [pow_pos L.P_pos 3])) (by
      have a := h.x_le (8 * Fintype.card X.G ^ 2) (n := 8); have b := h.x_le (8 * Fintype.card X.G) (n := 2); push_cast at a b
      have one : 1 ≤ y ^ 2 * z ^ 13 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ y₁) (one_le_pow₀ z₁)
      calc _ ≤ Fintype.card X.G * ((Fintype.card X.G * x ^ 6 + 1) / (y ^ 2 * z ^ 13)⁻¹ + y ^ 2 * z ^ 13) := by
            gcongr; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ z₁)
        _ < y ^ 2 / z ^ 58 * (L.P ^ 3 / x ^ 2 / 2) := by rw [h.P_eq]; field_simp; linarith
        _ ≤ _ := mul_le_mul n₁ (by linarith) (by linarith) D.card_pos.le)
  have x₆ := one_le_pow₀ h.large.one_le (n := 6)
  have step {a} (ha : 0 < a) (k : a ∈ Icc 1 (x ^ 2)) : D.step a ≤ (x ^ 2)⁻¹ :=
    (ready ha k).1.le.trans (inv_anti₀ (by positivity) (by simpa using h.x_le 1 (n := 2)))
  have one : (1 : I.K) ∈ Icc 1 (x ^ 2) := ⟨le_rfl, by nlinarith⟩
  refine ⟨D, ρ, x, fun q k => (mem q k).2.2.1, px, h.slight, ?_, card, ?_, le, step one_pos one, short, gcd,
    (ready one_pos one).2.1.toBounds, fun {a t} ha ⟨a₁, a₂⟩ ⟨t₁, t₂⟩ => ?_⟩
  · rw [h.P_eq]; exact le_trans (by simpa using h.x_le 1 (n := 10)) (le_self_pow₀ z₁ (by simp))
  · grw [h.P_eq, h.w_eq, ← n₁, h.ℓ_le]; field_simp
    exact le_trans (by simpa using h.x_le 1 (n := 1)) (le_self_pow₀ z₁ (by simp))
  have k : a ∈ Icc 1 (x ^ 2) := ⟨a₁, by nlinarith⟩
  obtain ⟨η, hη, φ, rigid⟩ := (ready ha k).2.2 t ⟨t₁.le, t₂⟩
  refine ⟨fun v v' hv lt => ?_, η, hη, φ, rigid⟩
  have hn := h.large (2 * Fintype.card X.G); push_cast at hn
  have filtered := (ready ha k).2.1.filtered (.id _) D.resWidths (ε := (x ^ 7)⁻¹) ((inv_inv (x ^ 7)).symm ▸ rigid)
    ⟨t₁.le, t₂.trans (by
      have a := h.x_le 1 (n := 2); have b := h.z_le 1 (n := 25); push_cast at a b
      rw [h.P_eq, h.w_eq]; linear_combination z ^ 24 * a + b + y * y₁)⟩
    (by have := h.large.mul_pow_le 2 (m := 1) (n := 7) (by simp); push_cast at this
        rw [inv_inv]; linarith [step ha k, inv_le_one_of_one_le₀ one.2])
    (by rw [inv_inv]; linear_combination x ^ 6 * hn)
    (by grw [hη, ← show x ^ 8 ≤ z by simpa using h.x_le 1 (n := 8)]; field_simp; nlinarith)
  obtain ⟨s, hs, fail⟩ := seesaw (D.ext (a := 2 * x) (by positivity) (.id _)) (D.ext ha (.id _)) (m := L.m) (c := 8 * L.ℓ * L.w)
    (Index.Z.eq_iff_out.2 (by
      filter_upwards [(P.const I p (X.prime g₀)).out_val, (P.has_const (I := I) (h := X.prime g₀) (Q := (· = p))).2 rfl,
        Index.Z.out_intCast I p] with i a b c
      rw [a, b, ← c, Int.cast_natCast]))
    t₁ (by positivity) (by have := L.w_pos; positivity)
    ⟨by positivity, inv_anti₀ two_pos ((h.large.pow (by simp)).ofNat_le 2)⟩
    ⟨rfl, rfl, rfl, by rintro (_ | _ | _) _ <;> rfl, by rintro (_ | _ | _) _ <;> rfl, by rintro (_ | _ | _) _ <;> rfl,
      by have := D.Λ_pos; rintro (_ | _ | _) _ <;> simp <;> field_simp <;> linarith,
      by have := D.Λ_pos; rintro (_ | _ | _) _ <;> simp <;> nlinarith⟩
    vec (D.logConductor_le _ _ _ card (by linarith [small p (X.prime g₀)])) (by
      grw [t₂, h.P_eq, h.w_eq, h.ℓ_le, inv_pow]
      have a := h.x_le 576 (n := 4); push_cast at a
      have b := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.large.one_le)).trans h.le_z
      field_simp; linarith [mul_le_mul a b (by positivity) pz.le]) filtered v v' hv lt
  exact ⟨s, hs, fail.trans (by field_simp; exact h.large κ)⟩

end FiniteCoverTheory.DivisibilityMarkings.Poles
