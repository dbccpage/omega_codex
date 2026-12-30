import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.Notation
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open Entropy Real Function
open ZMod (toAddCircle)

variable {s N N' h n : ℕ} {Ω α : Type*} {η δ A : ℝ}

theorem isLocallyConstant_mod (c : ℕ) : IsLocallyConstant fun (a : Fin s → ℤ_[2]) j => (a j).toZModPow c := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [Metric.closedBall_mem_nhds a (ε := 2 ^ (-c : ℤ)) (by positivity)] with x m
  ext j
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (dist_le_pi_dist ..).trans m

theorem isClopen_cong (c) (a : Fin s → ℤ_[2]) : IsClopen {x | Cong c x a} := by
  simpa only [funext_iff, Cong] using (isLocallyConstant_mod c).isClopen_fiber fun j => (a j).toZModPow c

theorem cong_of_le {a a' : Fin s → ℤ_[2]} (c : Cong N a a') (l : h ≤ N) : Cong h a a' := fun j => by
  rw [← PadicInt.cast_toZModPow _ _ l, c j, PadicInt.cast_toZModPow _ _ l]

theorem number_congr {a a' : Fin s → ℤ_[2]} (c : Cong N a a') : number (N := N) a = number a' := by ext; simp only [number, c _]

theorem abs_dot_le (a b : Fin s → ℝ) : |a ⬝ᵥ b| ≤ s * (‖a‖ * ‖b‖) := (Finset.abs_sum_le_sum_abs ..).trans <| by
  simpa using Finset.sum_le_sum (s := .univ) fun i _ => norm_mul_le_of_le (norm_le_pi_norm a i) (norm_le_pi_norm b i)

def top (h : ℕ) (x : ZMod (2 ^ N)) : ZMod (2 ^ h) := lead h x

@[simp] theorem val_top (h) (x : ZMod (2 ^ N)) : (top h x).val = lead h x :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (x.val_lt.trans_le (by rw [← pow_add]; gcongr <;> omega)))

theorem norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := QuotientAddGroup.norm_mk_le_norm

theorem dist_top (l : h ≤ N) (x : ZMod (2 ^ N)) : dist (top h x).toAddCircle x.toAddCircle ≤ 1 / 2 ^ h := by
  obtain ⟨d, rfl⟩ := exists_add_of_le l
  rw [dist_comm, dist_eq_norm, ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, val_top, lead, add_tsub_cancel_left, ← AddCircle.coe_sub]
  generalize x.val = k
  have e : (k : ℝ) = 2 ^ d * (k / 2 ^ d : ℕ) + (k % 2 ^ d : ℕ) := mod_cast (Nat.div_add_mod ..).symm
  have : ((k % 2 ^ d : ℕ) : ℝ) / 2 ^ d ≤ 1 := div_le_one_of_le₀ (mod_cast (Nat.mod_lt _ (by positivity)).le) (by positivity)
  grw [norm_coe_le, ← this, ← abs_of_nonneg (a := ((k % 2 ^ d : ℕ) : ℝ) / 2 ^ d / 2 ^ h) (by positivity), e]
  exact (congrArg _ (by push_cast; rw [pow_add]; field_simp; ring)).le

theorem dist_mul (g : ℕ) (x : ZMod (2 ^ N)) (y : ZMod (2 ^ N')) : dist (g * x).toAddCircle (g * y).toAddCircle ≤ g * dist x.toAddCircle y.toAddCircle := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul g y, map_nsmul, map_nsmul, dist_eq_norm, dist_eq_norm, ← nsmul_sub]; exact norm_nsmul_le

def Knows (k : Ω → α) (X : Ω → ZMod (2 ^ N)) (η : ℝ) : Prop := ∀ v v', k v = k v' → dist (X v).toAddCircle (X v').toAddCircle ≤ η

namespace Knows
variable {k : Ω → α} {X : Ω → ZMod (2 ^ N)} {Y : Ω → ZMod (2 ^ N')}

theorem near (a : Knows k X η) (l : ∀ v, dist (X v).toAddCircle (Y v).toAddCircle ≤ δ) : Knows k Y (δ + η + δ) := fun v v' e => by
  grw [dist_triangle4 _ (X v).toAddCircle (X v').toAddCircle, a v v' e, l, dist_comm, l]

theorem mul (a : Knows k X η) (g : ℕ) : Knows k (fun v => (g : ZMod _) * X v) (g * η) := fun v v' e => by grw [dist_mul, a v v' e]

theorem of_lead (l : h ≤ N) (f : (fun v => lead h (X v)).FactorsThrough k) : Knows k X (1 / 2 ^ h + 0 + 1 / 2 ^ h) :=
  near (fun _ _ e => by simp [top, f e]) fun _ => dist_top l _

theorem given_le [Fintype Ω] (a : Knows k X η) (l : h ≤ N) (p : 0 ≤ A) (e : η ≤ A / 2 ^ h) : given (fun v => lead h (X v)) k ≤ logb 2 (2 * A + 5) := by
  have b := a.near fun v => (dist_comm ..).trans_le (dist_top l (X v))
  refine given_le_of_choices (by linarith) fun v => ⟨(Finset.Icc (-⌊A + 2⌋) ⌊A + 2⌋).image fun j : ℤ => (j + top h (X v)).val, ?_, fun w c => ?_⟩
  · have : ((Finset.Icc (-⌊A + 2⌋) ⌊A + 2⌋).card : ℝ) = ⌊A + 2⌋ + 1 - -⌊A + 2⌋ :=
      mod_cast Int.card_Icc_of_le _ _ (by have : 0 ≤ ⌊A + 2⌋ := (by positivity); omega)
    grw [Finset.card_image_le]; linarith [Int.floor_le (A + 2)]
  · obtain ⟨j, e'⟩ := ZMod.intCast_surjective (top h (X w) - top h (X v))
    have d := b w v c
    grw [e, dist_eq_norm, ← map_sub, ← e', ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq] at d
    generalize round (_ : ℝ) = r at d
    refine Finset.mem_image.2 ⟨j - (2 ^ h : ℕ) * r, Finset.mem_Icc.2 (abs_le.1 (Int.le_floor.2 ?_)), ?_⟩
    · push_cast at d ⊢
      rw [div_sub' (by positivity), abs_div, abs_of_pos (a := (2 : ℝ) ^ h) (by positivity)] at d
      field_simp at d; linarith
    · rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, e']; simp

end Knows

abbrev twist (n g : ℕ) (x : ZMod (2 ^ N)) : ℕ := lead n ((g : ZMod (2 ^ N)) * x)

section
variable [Fintype Ω] {g : ℕ} (X : Ω → ZMod (2 ^ N))

theorem given_mul (l : n ≤ N) (g : ℕ) : given (fun v => twist n g (X v)) (fun v => lead n (X v)) ≤ logb 2 (2 * (2 * g) + 5) :=
  ((Knows.of_lead l .rfl).mul g).given_le l (by positivity) (le_of_eq (by ring))

variable (l : n ≤ h) (l' : h ≤ N) (p : 0 ≤ A) (e : (g / 2 ^ h : ℝ) ≤ A / 2 ^ n)
include l l' p e

theorem given_top : given (fun v => twist n g (top h (X v))) (fun v => twist n g (X v)) ≤ logb 2 (2 * (2 * A + 2) + 5) :=
  ((Knows.of_lead (l.trans l') .rfl).near (δ := A / 2 ^ n) fun v => by grw [dist_mul, dist_comm, dist_top l', mul_one_div, e]).given_le l
    (by positivity) (le_of_eq (by ring))

theorem given_label (c : Ω → α) (f : α → ZMod (2 ^ N)) :
    given (fun v => twist n g (top h (X v - f (c v)))) (fun v => (twist n g (top h (X v)), c v)) ≤ logb 2 (2 * (4 * A + 2) + 5) := by
  have d (x : ZMod (2 ^ N)) : dist (g * top h x).toAddCircle (g * x).toAddCircle ≤ A / 2 ^ n := by grw [dist_mul, dist_top l', mul_one_div, e]
  have a := (Knows.of_lead (k := fun v => (twist n g (top h (X v)), c v)) l fun _ _ => congrArg Prod.fst).near fun v => d (X v)
  refine (Knows.near (fun v v' e => le_of_eq_of_le ?_ (a v v' e)) fun v => (dist_comm ..).trans_le (d _)).given_le l (by positivity) (le_of_eq (by ring))
  simp only [mul_sub, map_sub, (Prod.mk.inj e).2, dist_sub_right]

end

theorem given_near (l : h ≤ N) (a) {b b' : Fin s → ℝ} (d : ‖b' - b‖ ≤ (2 ^ N)⁻¹) :
    given (fun v : Point s N => lead h (number a b' v)) (fun v => lead h (number a b v)) ≤ logb 2 (2 * (2 * s + 4) + 5) := by
  refine ((Knows.of_lead l .rfl).near (δ := (s + 1) / 2 ^ h) fun v => ?_).given_le l (by positivity) (le_of_eq (by ring))
  have k := abs_dot_le (b' - b) fun i => (v.2 i).val
  grw [d, (pi_norm_le_iff_of_nonneg (x := fun i => ((v.2 i).val : ℝ)) (r := 2 ^ N) (by positivity)).2 fun i => by
    rw [Real.norm_natCast]; exact_mod_cast ZMod.val_le _, inv_mul_cancel₀ (by positivity), sub_dotProduct] at k
  rw [dist_eq_norm, ← map_sub, number, number, sub_sub_sub_cancel_left, ← Int.cast_sub, ZMod.toAddCircle_intCast]
  grw [norm_coe_le, abs_div, Nat.abs_cast]
  push_cast; gcongr
  · simp only [dotProduct] at k
    generalize ∑ i, b' i * _ = x, ∑ i, b i * _ = y at k
    rw [abs_le] at *; constructor <;> linarith [Int.floor_le x, Int.floor_le y, Int.lt_floor_add_one x, Int.lt_floor_add_one y]
  · norm_num

theorem exists_lift (e : h + N' = N) : ∃ f : ZMod (2 ^ h) →+ ZMod (2 ^ N), ∀ t, 2 ^ N' ∣ f t ∧ ∀ x, top h (x + f t) = top h x + t := by
  subst e
  refine ⟨ZMod.lift _ ⟨zmultiplesHom _ (2 ^ N'), by rw [zmultiplesHom_apply]; simpa [pow_add] using ZMod.natCast_self (2 ^ (h + N'))⟩, fun t => ?_⟩
  obtain ⟨t, rfl⟩ := ZMod.natCast_zmod_surjective t
  rw [← Int.cast_natCast (R := ZMod _) t, ZMod.lift_coe, zmultiplesHom_apply]
  refine ⟨by simp, fun x => ?_⟩
  have (k : ℕ) : top h (k : ZMod (2 ^ (h + N'))) = (k / 2 ^ N' : ℕ) := by
    rw [top, lead, ZMod.val_natCast, add_tsub_cancel_left, pow_add, Nat.mod_mul_left_div_self, ZMod.natCast_mod]
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective x
  simpa [this x, Nat.add_mul_div_right] using this (x + t * 2 ^ N')

theorem ent_lead_mul [Fintype Ω] {X : Ω → ZMod (2 ^ N)} (a : Uniform X) (l : n ≤ N) (u : (ZMod (2 ^ N))ˣ) : ent (fun v => lead n (u.1 * X v)) = n := by
  obtain ⟨f, k⟩ := exists_lift (Nat.add_sub_cancel' l)
  rw [a.ent_eq fun x => lead n (u.1 * x), ← ent_congr (k := fun x => top n (u.mulLeft x)) fun _ _ => by simp [← (ZMod.val_injective _).eq_iff],
    (uniform_equiv _).ent_eq, (given_eq_of_gates (k' := fun _ => ()) fun a b => ⟨.addRight (f (b - a)), by simp +contextual [-map_sub, (k _).2]⟩).2.1]
  simp [logb_pow]

theorem exists_register {a : Fin s → ℤ_[2]} (u : ∃ i, IsUnit (a i)) (b) (e : h + N' = N) : ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
    (e : Point s N ≃ ZMod (2 ^ h) × B), (∀ v, (e v).1 = top h (number a b v)) ∧ ∃ g : B → _, ∀ v, g (e v).2 = lowPart N' v := by
  obtain ⟨f, k⟩ := exists_lift e
  obtain ⟨i, u⟩ := u
  obtain ⟨c, u⟩ := (u.map (PadicInt.toZModPow N)).exists_right_inv
  let act (t) (v : Point s N) : Point s N := (v.1 + Pi.single i (c * f t), v.2)
  let X (v : Point s N) := top h (number a b v)
  have x (t v) : X (act t v) = X v + t := by
    rw [← (k t).2]
    refine congrArg (top h) ?_
    simp [act, number, mul_add, Finset.sum_add_distrib, Pi.single_apply, ← mul_assoc, u, add_sub_right_comm]
  have inv (t v) : act (-t) (act t v) = v := by simp [act, Pi.single_neg]
  refine ⟨{v // X v = 0}, inferInstance, ⟨act (-X 0) 0, by simp [x]⟩, ⟨fun v => (X v, ⟨act (-X v) v, by simp [x]⟩), fun p => act p.1 p.2,
    fun v => by simpa using inv (-X v) v, fun p => by simp [x, p.2.2, inv]⟩, fun _ => rfl, (lowPart N' ·.1), fun v => Prod.ext (funext fun j => ?_) rfl⟩
  have d : 2 ^ N' ∣ 2 ^ N := pow_dvd_pow _ (by omega)
  obtain ⟨y, e⟩ := (k (-X v)).1
  have z : (2 ^ N' : ZMod (2 ^ N')) = 0 := mod_cast ZMod.natCast_self _
  simp only [lowPart, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ← ZMod.castHom_apply (h := d), Equiv.coe_fn_mk, act, e, Pi.add_apply,
    map_add, Pi.single_apply, apply_ite (ZMod.castHom _ _), map_mul, map_pow, map_ofNat, z, map_zero, zero_mul, mul_zero, ite_self, add_zero]

theorem uniform_top {a : Fin s → ℤ_[2]} (u : ∃ i, IsUnit (a i)) (b) (l : h ≤ N) : Uniform fun v : Point s N => top h (number a b v) := fun g => by
  obtain ⟨B, _, _, e, k, -⟩ := exists_register u b (Nat.add_sub_cancel' l)
  simpa only [k] using (uniform_equiv e (g ·.1)).trans (uniform_fst g)

theorem exists_perm_comp_eq_of_uniform [Fintype Ω] [Nonempty Ω] [Fintype α] {X Y : Ω → α} (x : Uniform X) (y : Uniform Y) : ∃ γ : Equiv.Perm Ω, ∀ v, X (γ.symm v) = Y v := by
  have e (a) : Nonempty ({v // Y v = a} ≃ {v // X v = a}) := Finite.card_eq.1 (by
    simpa [prob_eq_card] using (uniform_iff.1 y a).trans (uniform_iff.1 x a).symm)
  exact ⟨(Equiv.ofFiberEquiv fun a => (e a).some).symm, Equiv.ofFiberEquiv_map _⟩

end FiniteCoverTheory.Converse.Boxes
