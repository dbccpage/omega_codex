import Gln.GaussianModel.FiniteCovers.Square.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic

noncomputable section
namespace FiniteCoverTheory.Plane
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Graphs GaussianFoundations.Places Filter MeasureTheory Set
open Integers (placesOver)
open Motives (ReductionLE)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {p q : Nat.Primes} {v : L.Place} {w : ℕ} {χ φ α : Z → ℝ} {a h s ξ : ℝ}

def prime (p : Nat.Primes) (s : ℝ) : L.Place → ℝ := max s 0 • P.c.ord p

def mult (w : ℕ) (p : Nat.Primes) (s : ℝ) : L.Sub Unit := P.van w (P.prime p s)

theorem regular_prime (p s) : P.c.Regular (P.prime p s) := Crossings.regular_ord P.c p (le_max_right s 0)

theorem integral_prime (p s) : ∫ v, P.prime p s v = max s 0 := by simp [prime, integral_const_mul, Crossings.integral_ord]

theorem coprime_ord (ne : p ≠ q) : Coprime (P.c.ord p) (P.c.ord q) := PrimeCrossings.ord_disjoint ne

theorem coprime_prime (ne : p ≠ q) (s t) : Coprime (P.prime p s) (P.prime q t) := ((P.coprime_ord ne).symm.smul _).symm.smul _

@[simp] theorem const_mult (w p s) : P.Const (P.mult w p s) := P.const_van ..
@[simp] theorem on_mult (w p s) : On P.sites (P.mult w p s) := P.on_van ..

theorem mult_anti (w p) : Antitone (P.mult w p) := fun _ _ l => P.van_anti w (P.regular_prime ..) (P.regular_prime ..)
  (.of_forall fun _ => mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (Crossings.ord_nonneg ..))

theorem mult_of_nonpos (w p) (l : s ≤ 0) : P.mult w p s = ⊤ := by simp [mult, prime, l]

theorem rk_mult (n : 0 < w) (p) (m : s ∈ Icc (0 : ℝ) w) : w * rk (P.mult w p s) = w - s := by
  simp [mult, P.rk_van n (P.regular_prime p s), integral_prime, m.1, m.2]

structure At (p : Nat.Primes) (v : L.Place) : Prop extends P.M.SharpAt p v where
  ord_eq : P.D.ord p v = P.c.ord p v
  stab_eq : P.c.stab v = Subgroup.zpowers (P.θ (p, v))
  isConj : IsConj (P.cls p) (P.θ (p, v))
  isOver : Crossings.Over P.c p v
  mult {w : ℕ} {α : Z → ℝ} {s h ξ : ℝ} : IsProfile α → mass α < w → 0 ≤ h → (∀ z, α z ≤ h) → (∀ z, 0 < α z → Z.pos z ∈ Ioo ξ (ξ + Real.log p)) →
    excessUpToDepth (P.mult w p s) (P.K w α) v ((s - h * Real.log p) * Real.exp ξ * P.D.ord p v) = 0

theorem ae_at (g : p ∈ P.good) : ∀ᵐ v ∂placesOver P.D p, P.At p v := by
  have ac {Q : L.Place → Prop} (h : ∀ᵐ v, Q v) : ∀ᵐ v ∂placesOver P.D p, Q v := (Integers.placesOver_ac P.D p).ae_le h
  filter_upwards [P.M.sharp g, ac (P.ord_eq p), P.stab_eq p g, P.isConj p g, ac (Crossings.ae_over P.c p), ac (Crossings.ae_kills P.c p)]
    with v sharp e stab conj ov kills
  have pos : 0 < P.c.ord p v := e ▸ sharp.ord_pos
  refine ⟨sharp, e, stab, conj, ov pos, fun {w α s h ξ} b m n le near => ?_⟩
  obtain l | lt := le_or_gt s (h * Real.log p)
  · exact excessUpToDepth_of_nonpos _ _ _ (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) (by positivity)) sharp.ord_pos.le)
  have l : α ≤ Crossings.intervalSlab Z h ξ (ξ + Real.log p) := fun z => by
    rw [Crossings.intervalSlab_apply]; split_ifs with k; exacts [le z, not_lt.1 fun q => k (near z q)]
  have ps := (mul_nonneg n (Crossings.log_pos p).le).trans lt.le
  have k : Crossings.Kills P.c (P.prime p s) α v _ := .of_le b tendsto_const_nhds ((kills pos s h ξ _ n lt le_rfl).eventually.mono fun k z =>
    (Crossings.excTo_mono (by rw [prime, max_eq_left ps]) (P.c.K_anti b (Crossings.isProfile_band n) l k)).trans z.le)
  rw [e, Crossings.excTo_eq_zero]; intro d l
  obtain ⟨g, x, fin⟩ := Crossings.exists_approx P.c.square b
  let f := P.frame w
  refine (tendsto_nhds_unique ((Crossings.tendsto_excAt tendsto_const_nhds (x.K f.factor) v d).congr fun i =>
    Crossings.excAt_const f (P.c.σ.vanLaws.const ..) (P.c.σ.vanLaws.on ..) (fin i) v d)
      ((Crossings.tendsto_excAt tendsto_const_nhds (x.curve f.k) v d).div_const _)).trans ?_
  rw [Crossings.excTo_eq_zero.1 (k f.k (by rwa [P.frame_k (mod_cast (mass_nonneg b).trans_lt m)])) d l, zero_div]

theorem _root_.FiniteCoverTheory.redLE_iff {X Y : L.Sub Unit} (n : 0 < a) : ReductionLE v a X Y ↔ excessUpToDepth X Y v a = 0 :=
  ⟨fun (h : _ = _) => by rw [SlidingFunctions.Curves.excTo_eq_locDist X Y v n.le, h]; ring, Crossings.redLE_of_excTo n⟩

namespace At
variable {P} (t : P.At p v) (o : IsOpenProfile φ) (o' : IsOpenProfile α)
include t o o'

theorem excTo_eq_zero (x : IsOpenProfile χ) (m : mass χ + mass (φ ⊔ α) < w) (k : ℕ)
    (l : ∀ z, 0 < α (z * P.θ (p, v) ^ k) → α (z * P.θ (p, v) ^ k) + h / Z.exp z ≤ φ z) :
    excessUpToDepth (P.K w (χ + φ)) (P.K w (χ + α)) v (h * Real.log p * P.D.ord p v) = 0 := by
  have pos := mul_pos (Crossings.log_pos p) t.ord_pos
  obtain z | n := le_or_gt h 0
  · exact excessUpToDepth_of_nonpos _ _ _ (by nlinarith)
  have m' : mass (φ ⊔ α) < w := by linarith [mass_nonneg x.profile]
  have := (redLE_iff (by nlinarith)).1 (t.crossing k o o' (SlidingFunctions.Curves.masses o o' m').1 n l)
  refine .trans (integral_congr_ae (.of_forall fun a => mul_left_cancel₀ ?_ (t.twist x o o' m m' a))) this
  exact ((mass_nonneg (o.sup o').profile).trans_lt m').ne'

theorem excAt_eq (m : mass (φ ⊔ α) < w) (s : ∀ (k : ℤ) z, 0 < φ z → α (z * P.θ (p, v) ^ k) = 0) (a) : w * excessAtDepth (P.K w φ) (P.K w α) v a = mass α := by
  have n : 0 < w := mod_cast (mass_nonneg (o.sup o').profile).trans_lt m
  have top : val v (P.K w φ) ⊔ val v (P.K w α) = ⊤ := t.toSharpAt.apart o o' m s
  have : excessAtDepth (P.K w φ) (P.K w α) v a = 1 - rk (P.K w α) :=
    ((excessAt_le_excess ..).trans (sub_le_sub_right (rk_le_one _) _)).antisymm (.trans (by simp [exc, top]) (excess_val_le_excessAt ..))
  rw [this]; linarith [P.mul_rk_K n o'.profile (SlidingFunctions.Curves.masses o o' m).2.le]

theorem excAt_eq_of_short (m : mass (φ ⊔ α) < w) (d : ∀ z, 0 < φ z → α z = 0) (s : ∀ z z', 0 < φ z → 0 < α z' → |Z.pos z - Z.pos z'| < Real.log p) (a) :
    w * excessAtDepth (P.K w φ) (P.K w α) v a = mass α := by
  refine t.excAt_eq o o' m (fun k z pos => le_antisymm (not_lt.1 fun q => ?_) (o'.nonneg _)) a
  obtain rfl : k = 0 := by
    have := s _ _ pos q
    rw [Z.pos_mul, Z.pos_zpow, P.pos_θ, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos (Crossings.log_pos p),
      mul_lt_iff_lt_one_left (Crossings.log_pos p)] at this
    exact Int.abs_lt_one_iff.1 (mod_cast this)
  simp [d z pos] at q

end At

theorem mul_excessAt_eq_mass_sub_crossTail (n : 0 < w) (o : IsProfile φ) (o' : IsProfile α) (m : mass (α ⊔ φ) ≤ w) (v a) :
    w * excessAtDepth (P.K w φ) (P.K w α) v a = mass α - P.c.crossTail α φ v a := P.width n ▸ Crossings.excAt_kernel (P.F w) o' o (P.le_width n m) v a

theorem ht_cross (f : P.Fin α) (f' : P.Fin φ) (d : Disjoint (tsupport α) (tsupport φ)) (m : mass (α + φ) < w) :
    w * (ht (P.K w α) + ht (P.K w φ) - ht (P.K w (α + φ))) = ∫ v, P.c.crossLen α φ v := by
  have a := mass_nonneg f.profile; have b := mass_nonneg f'.profile; have e := mass_add f.profile f'.profile
  have n : 0 < w := Nat.cast_pos (α := ℝ).1 (by linarith)
  rw [(Crossings.integral_crossLen f f' d).2, mul_sub, mul_add, P.ht_K n f (by linarith), P.ht_K n f' (by linarith), P.ht_K n (Cross.fin_add f f') m,
    e, comass_add f.profile f'.profile]
  simp only [Square.cross, zero_add, Square.E_zero, E]; ring

end FiniteCoverTheory.Plane
