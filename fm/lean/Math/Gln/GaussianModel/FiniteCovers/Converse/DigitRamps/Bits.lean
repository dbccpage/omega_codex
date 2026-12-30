import Gln.GaussianModel.FiniteCovers.Converse.DigitRamps.Notation
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Converse
open Entropy Function Real

variable {s N l lo hi h N' : ℕ}

namespace RampLaws

theorem mod_iff {a b : ℕ} : a % 2 ^ l = b % 2 ^ l ↔ ∀ m < l, a.testBit m = b.testBit m :=
  ⟨fun e m p => by simpa [p] using congrArg (·.testBit m) e, fun e => Nat.eq_of_testBit_eq fun m => by
    by_cases p : m < l <;> simp [p, e]⟩

theorem div_iff {a b : ℕ} : a / 2 ^ l = b / 2 ^ l ↔ ∀ m ≥ l, a.testBit m = b.testBit m :=
  ⟨fun e m p => by simpa [Nat.testBit_div_two_pow, Nat.sub_add_cancel p] using congrArg (·.testBit (m - l)) e,
    fun e => Nat.eq_of_testBit_eq fun m => by simp [Nat.testBit_div_two_pow, e]⟩

theorem cast_dvd_iff {a b : ℕ} (p : l ≤ N) : 2 ^ l ∣ (a - b : ZMod (2 ^ N)) ↔ a % 2 ^ l = b % 2 ^ l := by
  refine ⟨fun h => ?_, fun h => by simpa using Int.cast_dvd_cast (α := ZMod (2 ^ N)) _ _ (Nat.ModEq.dvd h.symm)⟩
  have := map_dvd (ZMod.castHom (pow_dvd_pow 2 p) (ZMod (2 ^ l))) (show ((2 ^ l : ℕ) : ZMod (2 ^ N)) ∣ a - b by simpa using h)
  rwa [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at this

theorem dvd_iff {u v : ZMod (2 ^ N)} (p : l ≤ N) : 2 ^ l ∣ u - v ↔ u.val % 2 ^ l = v.val % 2 ^ l := by
  simpa using cast_dvd_iff (a := u.val) (b := v.val) p

theorem testBit_val (u : ZMod (2 ^ N)) (p : N ≤ l) : u.val.testBit l = false :=
  Nat.testBit_lt_two_pow (u.val_lt.trans_le (Nat.pow_le_pow_right two_pos p))

theorem bits_iff {u v : ZMod (2 ^ N)} : bits lo hi u = bits lo hi v ↔ ∀ m ≥ lo, m < hi → u.val.testBit m = v.val.testBit m := by
  rw [bits, bits, div_iff]
  exact forall₂_congr fun m _ => by by_cases p : m < hi <;> simp [p]

theorem bits_cast (p : lo ≤ hi) (q : hi ≤ N) (n : ℕ) : bits lo hi (n : ZMod (2 ^ N)) = n / 2 ^ lo % 2 ^ (hi - lo) := by
  rw [bits, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 q), ← Nat.mod_mul_right_div_self, ← pow_add, Nat.add_sub_cancel' p]

theorem given_bits_le {Ω α : Type} [Fintype Ω] (p : lo ≤ hi) (q : hi ≤ N) {X X' : Ω → ZMod (2 ^ N)} (ρ : Ω → α) (f : α → ZMod (2 ^ N))
    (e : ∀ v, X' v = X v + f (ρ v)) : given (fun v => bits lo hi (X' v)) (fun v => bits lo hi (X v)) ≤ ent ρ + 1 := by
  grw [given_le_of_carry fun v => (ρ v, decide (2 ^ lo ≤ (X v).val % 2 ^ lo + (f (ρ v)).val % 2 ^ lo)), ent_pair_le, ent_le_card (α := Bool)]
  · simp
  intro x y b c
  have e v : X' v = ((X v).val + (f (ρ v)).val : ℕ) := by simp [e]
  rw [← ZMod.natCast_zmod_val (X x), ← ZMod.natCast_zmod_val (X y), bits_cast p q, bits_cast p q] at b
  rw [Prod.mk.injEq, decide_eq_decide] at c
  simp only [e, bits_cast p q, Nat.add_div (Nat.two_pow_pos lo), c.2]
  rw [c.1]; exact (Nat.ModEq.add_right _ b).add_right _

theorem _root_.FiniteCoverTheory.Converse.Cong.exists_eq {c} {a a' : Fin s → ℤ_[2]} (h : Cong c a a') : ∃ d : Fin s → ℤ_[2], a = a' + (2 ^ c : ℤ_[2]) • d := by
  have (j : Fin s) : (2 ^ c : ℤ_[2]) ∣ a j - a' j := by
    simpa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] using (RingHom.sub_mem_ker_iff _).2 (h j)
  choose d e using this
  exact ⟨d, funext fun j => by simp [← e]⟩

theorem isUnit_odd (d : ℤ_[2]) : IsUnit (1 + 2 * d) := by
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -d) (PadicInt.p_nonunit (p := 2)))

variable {a : Fin s → ℤ_[2]} {b : Fin s → ℝ} {i : Fin s}

theorem number_sub {v v' : Point s N} (e : v.2 = v'.2) : number a b v - number a b v' = ∑ j, (a j).toZModPow N * (v.1 j - v'.1 j) := by
  simp [number, e, mul_sub]

theorem exists_replace (u : IsUnit (a i)) (b N) : ∃ γ : Equiv.Perm (Point s N), ∀ v, γ v = (update v.1 i (number a b v), v.2) := by
  refine ⟨.ofBijective (fun v => (update v.1 i (number a b v), v.2)) (Finite.injective_iff_bijective.1 fun v v' e => ?_), fun _ => rfl⟩
  obtain ⟨e, r⟩ := Prod.mk.inj e
  have o j (n : j ≠ i) : v.1 j = v'.1 j := by simpa [n] using congrFun e j
  have := congrFun e i
  rw [update_self, update_self, ← sub_eq_zero, number_sub r, Fintype.sum_eq_single i (by simp +contextual [o]),
    (u.map _).mul_right_eq_zero, sub_eq_zero] at this
  exact Prod.ext (funext fun j => by grind) r

theorem bits_uniform (u : IsUnit (a i)) (b) (p : lo ≤ hi) (q : hi ≤ N) : ent (fun v : Point s N => bits lo hi (number a b v)) = hi - lo ∧
    info (fun v : Point s N => bits lo hi (number a b v)) (lowPart lo) = 0 := by
  let K (x : ZMod (2 ^ N)) : ZMod (2 ^ (hi - lo)) := bits lo hi x
  have E (n : ℕ) : K n = (n / 2 ^ lo : ℕ) := by simp only [K, bits_cast p q, ZMod.natCast_mod]
  have same x y : K x = K y ↔ bits lo hi x = bits lo hi y := by
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, E, E, bits_cast p q, bits_cast p q, ZMod.natCast_eq_natCast_iff']
  obtain ⟨c, inv⟩ := (u.map (PadicInt.toZModPow N)).exists_right_inv
  obtain ⟨-, e, f⟩ := given_eq_of_gates (k := fun v : Point s N => K (number a b v)) (k' := lowPart lo) fun x y => by
    refine ⟨.addRight (Pi.single i (c * (y - x).val * 2 ^ lo), 0), fun v => ⟨Prod.ext (funext fun j => (dvd_iff (p.trans q)).1 ?_) (add_zero _), ?_⟩⟩
    · by_cases e : j = i <;> simp [e]
    have : number a b (v + (Pi.single i (c * (y - x).val * 2 ^ lo), 0)) = ((number a b v).val + (y - x).val * 2 ^ lo : ℕ) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ← sub_eq_iff_eq_add', number_sub (add_zero _)]
      simp [Pi.single_apply, ← mul_assoc, inv]
    intro e
    rw [Equiv.coe_addRight]; dsimp only
    rw [this, E, Nat.add_mul_div_right _ _ (Nat.two_pow_pos lo), Nat.cast_add, ← E, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, e, add_sub_cancel]
  refine ⟨(ent_congr fun _ _ => (same ..).symm).trans (e.trans (by simp [logb_pow, p])), le_antisymm ?_ (info_nonneg ..)⟩
  exact (info_mono (fun _ _ => (same ..).1) fun _ _ => id).trans f.le

end RampLaws
open RampLaws
variable {a : Fin s → ℤ_[2]} (u : ∃ i, IsUnit (a i)) (b : Fin s → ℝ)

theorem lowPart_factors (p : l ≤ N') : (lowPart (s := s) (N := N) l).FactorsThrough (lowPart N') := fun v v' => by
  simp only [lowPart, Prod.mk.injEq, funext_iff, mod_iff]; grind

theorem bits_factors (l : hi ≤ N') : (fun v : Point s N => bits lo hi (number a b v)).FactorsThrough (lowPart N') := fun v v' e => by
  obtain ⟨e, r⟩ := Prod.mk.inj (lowPart_factors ((min_le_left hi N).trans l) e)
  have : 2 ^ min hi N ∣ number a b v - number a b v' :=
    number_sub r ▸ Finset.dvd_sum fun j _ => ((dvd_iff (by simp)).2 (congrFun e j)).mul_left _
  rw [dvd_iff (by simp), mod_iff] at this
  exact bits_iff.2 fun m _ p => (lt_or_ge m N).elim (fun q => this m (lt_min p q)) fun q => by simp [testBit_val _ q]

include u

theorem uniform_number : Uniform (number (N := N) a b) := fun g => by
  obtain ⟨i, u⟩ := u
  obtain ⟨γ, e⟩ := exists_replace u b N
  simpa [e] using (uniform_equiv γ _).trans ((Lens.fst.trans (.apply i) : Lens (Point s N) _).uniform g)

theorem info_number : info (number (N := N) a b) Prod.snd = 0 := by
  obtain ⟨i, u⟩ := u
  refine le_antisymm ((info_mono (fun v v' e => ZMod.val_injective _ ?_) fun _ _ e => (Prod.mk.inj e).2).trans
    (bits_uniform u b N.zero_le le_rfl).2.le) (info_nonneg ..)
  simpa [bits, Nat.mod_eq_of_lt (ZMod.val_lt _)] using e

theorem ent_bits (l : lo ≤ hi) (l' : hi ≤ N) : ent (fun v : Point s N => bits lo hi (number a b v)) = hi - lo :=
  (bits_uniform u.choose_spec b l l').1

theorem ent_lead (l : h ≤ N) : ent (fun v : Point s N => lead h (number a b v)) = h := by
  simp [lead_eq_bits, ent_bits u b (N.sub_le h) le_rfl, l]

theorem info_lead (l : h + N' ≤ N) : info (fun v : Point s N => lead h (number a b v)) (lowPart N') = 0 := by
  simp only [lead_eq_bits]
  exact le_antisymm ((info_mono (fun _ _ => id) (lowPart_factors (by omega))).trans
    (bits_uniform u.choose_spec b (N.sub_le h) le_rfl).2.le) (info_nonneg ..)

end FiniteCoverTheory.Converse
