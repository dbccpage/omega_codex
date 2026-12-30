import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Part01

open Fintype
noncomputable section
namespace HeightLimitLattices.Ending
open AbcFoundations HCone

def dig (M lam j x : ℕ) : ZMod lam := (x / (M * lam ^ j) : ℕ)

theorem mod_mul_iff (a b x x' : ℕ) : x % (a * b) = x' % (a * b) ↔ x % a = x' % a ∧ x / a % b = x' / a % b :=
  ⟨fun h => ⟨by rw [← Nat.mod_mul_right_mod x a b, h, Nat.mod_mul_right_mod],
    by rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]⟩,
    fun h => by rw [Nat.mod_mul, Nat.mod_mul, h.1, h.2]⟩

theorem mod_iff (M lam x x' b : ℕ) : x % (M * lam ^ b) = x' % (M * lam ^ b) ↔
    x % M = x' % M ∧ ∀ j < b, dig M lam j x = dig M lam j x' := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, ← mul_assoc, mod_mul_iff, ih, Nat.forall_lt_succ_right, and_assoc, dig, dig,
      ZMod.natCast_eq_natCast_iff']

theorem mod_iff₁ (lam x x' b : ℕ) : x % lam ^ b = x' % lam ^ b ↔ ∀ j < b, dig 1 lam j x = dig 1 lam j x' := by
  simpa [Nat.mod_one] using mod_iff 1 lam x x' b

theorem div_iff {N lam I x x' : ℕ} (h : x < N * lam ^ I) (h' : x' < N * lam ^ I) :
    x / N = x' / N ↔ ∀ j < I, dig N lam j x = dig N lam j x' := by
  have := mod_iff₁ lam (x / N) (x' / N) I
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h')] at this
  simpa only [dig, one_mul, Nat.div_div_eq_div_mul] using this

theorem sub_eq_of_mod {M x x' : ℕ} (h : x % M = x' % M) :
    (x : ℤ) - x' = M * (((x / M : ℕ) : ℤ) - (x' / M : ℕ)) := by
  have a := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod x M)
  have b := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod x' M)
  rw [h] at a
  rw [Nat.cast_add, Nat.cast_mul] at a b
  linear_combination b - a

theorem mod_iff_dvd (M x x' : ℕ) : x % M = x' % M ↔ (M : ℤ) ∣ (x : ℤ) - x' :=
  eq_comm.trans Nat.modEq_iff_dvd

theorem val_rel {N₀ : ℕ} [NeZero N₀] (z y : ZMod N₀) (m : ℤ) :
    ∃ k : ℤ, ((z + m * y).val : ℤ) = z.val + m * y.val + N₀ * k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val + m * y.val) ((z + m * y).val : ℤ) N₀).1 (by simp)
  exact ⟨k, by linear_combination hk⟩

theorem carry {N lam I N₀ : ℕ} [NeZero N₀] (hN : N₀ = N * lam ^ I) {b : ℕ} (hb : b < I) (η : ℤ) (z z' y y' : ZMod N₀)
    (hy : y.val % lam ^ b = y'.val % lam ^ b) (hz : z.val % (N * lam ^ b) = z'.val % (N * lam ^ b)) :
    (z + (N * η : ℤ) * y).val % (N * lam ^ b) = (z' + (N * η : ℤ) * y').val % (N * lam ^ b) ∧
    dig N lam b (z + (N * η : ℤ) * y).val - dig N lam b (z' + (N * η : ℤ) * y').val =
      dig N lam b z.val - dig N lam b z'.val + η * (dig 1 lam b y.val - dig 1 lam b y'.val) := by
  obtain ⟨k, hk⟩ := val_rel z y (N * η)
  obtain ⟨k', hk'⟩ := val_rel z' y' (N * η)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
  have e₀ : (N₀ : ℤ) = (N * lam ^ b : ℕ) * (lam * lam ^ c) := by rw [hN]; push_cast; ring
  have ne : ((N * lam ^ b : ℕ) : ℤ) ≠ 0 := fun e => NeZero.ne N₀ (by rw [e, zero_mul] at e₀; exact_mod_cast e₀)
  have e₁ := sub_eq_of_mod hy
  have e₂ := sub_eq_of_mod hz
  have e₃ : (((z + (N * η : ℤ) * y).val : ℕ) : ℤ) - ((z' + (N * η : ℤ) * y').val : ℕ) = (N * lam ^ b : ℕ) *
      ((((z.val / (N * lam ^ b) : ℕ) : ℤ) - (z'.val / (N * lam ^ b) : ℕ)) +
        η * (((y.val / lam ^ b : ℕ) : ℤ) - (y'.val / lam ^ b : ℕ)) + lam * (lam ^ c * (k - k'))) := by
    have e₄ : ((N * lam ^ b : ℕ) : ℤ) = N * ((lam ^ b : ℕ) : ℤ) := Nat.cast_mul _ _
    rw [e₄] at e₀ e₂ ⊢
    linear_combination hk - hk' + e₂ + N * η * e₁ + (k - k') * e₀
  have m := (mod_iff_dvd _ _ _).2 ⟨_, e₃⟩
  refine ⟨m, ?_⟩
  have e₅ := congrArg (Int.cast : ℤ → ZMod lam) (mul_left_cancel₀ ne ((sub_eq_of_mod m).symm.trans e₃))
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at e₅
  simpa only [dig, one_mul, Int.cast_mul, Int.cast_natCast] using e₅

variable {Ω R Γ : Type} {N lam I N₀ : ℕ}
def loE (N : ℕ) (E : R → ZMod N₀) : R → ZMod N := fun ρ => ((E ρ).val : ZMod N)
def hE (N lam I : ℕ) (E : R → ZMod N₀) : Fin I → R → ZMod lam := fun j ρ => dig N lam j (E ρ).val
def yE (lam I : ℕ) (y : ZMod N₀) : Fin I → ZMod lam := fun j => dig 1 lam j y.val
def topE (N lam I : ℕ) (Z : R → ZMod N₀) : R → ZMod N := fun ρ => (((Z ρ).val / lam ^ I : ℕ) : ZMod N)

theorem fin_lt {P : ℕ → Prop} {b : ℕ} (hb : b ≤ I) : (∀ j : Fin I, j.1 < b → P j) ↔ ∀ j < b, P j :=
  ⟨fun h j l => h ⟨j, l.trans_le hb⟩ l, fun h j l => h j l⟩

theorem K2_res (E : Ω → R → ZMod N₀) (Y : Ω → ZMod N₀) {b : ℕ} (hb : b ≤ I) (ω ω') :
    K2 (fun ω => loE N (E ω)) (fun ω => hE N lam I (E ω)) (fun ω => yE lam I (Y ω)) b b ω ω' ↔
      (∀ ρ, (E ω ρ).val % (N * lam ^ b) = (E ω' ρ).val % (N * lam ^ b)) ∧
        (Y ω).val % lam ^ b = (Y ω').val % lam ^ b := by
  rw [K2_iff, mod_iff₁, ← fin_lt hb, ← and_assoc]
  refine and_congr_left' ?_
  simp only [mod_iff, ← fin_lt hb, funext_iff, loE, hE, ZMod.natCast_eq_natCast_iff']
  exact ⟨fun h ρ => ⟨h.1 ρ, fun j l => h.2 j l ρ⟩, fun h => ⟨fun ρ => (h ρ).1, fun j l ρ => (h ρ).2 j l⟩⟩

variable [NeZero N₀]
theorem parts_lemma84 (hN : N₀ = N * lam ^ I) (E E' : R → ZMod N₀) :
    hE N lam I E = hE N lam I E' ↔ cell (fun _ => N) E = cell (fun _ => N) E' := by
  simp only [funext_iff, hE, cell]
  rw [forall_comm]
  refine forall_congr' fun ρ => ?_
  rw [div_iff ((ZMod.val_lt _).trans_eq hN) ((ZMod.val_lt _).trans_eq hN)]
  exact ⟨fun h j l => h ⟨j, l⟩, fun h j => h j j.2⟩

theorem topE_iff (hN : N₀ = N * lam ^ I) (Z Z' : R → ZMod N₀) :
    topE N lam I Z = topE N lam I Z' ↔ cell (fun _ => lam ^ I) Z = cell (fun _ => lam ^ I) Z' := by
  simp only [funext_iff, topE, cell]
  refine forall_congr' fun ρ => ?_
  have l : ∀ z : ZMod N₀, z.val / lam ^ I < N := fun z =>
    Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq (hN.trans (mul_comm _ _)))
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (l _), Nat.mod_eq_of_lt (l _)]

theorem eq_of_div_mod {M : ℕ} {z z' : ZMod N₀} (a : z.val / M = z'.val / M) (b : z.val % M = z'.val % M) : z = z' :=
  ZMod.val_injective N₀ (by rw [← Nat.div_add_mod z.val M, a, b, Nat.div_add_mod])

theorem unif_digits [Fintype Ω] [Fintype R] [Fintype Γ] [NeZero N] [NeZero lam] (hN : N₀ = N * lam ^ I) (ρ₀ : R)
    {E Z : Ω → R → ZMod N₀} {w : Ω → Γ} (h : Unif fun ω => (E ω, Z ω, w ω)) :
    Unif fun ω => (loE N (E ω), hE N lam I (E ω), yE lam I (Z ω ρ₀), (topE N lam I (Z ω), w ω)) := by
  classical
  refine unif_fst (g := fun ω (ρ : {ρ // ρ ≠ ρ₀}) => yE lam I (Z ω ρ)) (unif_bij h (e := fun t =>
    ((loE N t.1, hE N lam I t.1, yE lam I (t.2.1 ρ₀), (topE N lam I t.2.1, t.2.2)),
      fun ρ : {ρ // ρ ≠ ρ₀} => yE lam I (t.2.1 ρ))) ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩))
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨⟨e1, e2, e3, e4, e5⟩, e6⟩ := e
    refine ⟨funext fun ρ => eq_of_div_mod (congrFun ((parts_lemma84 hN _ _).1 e2) ρ)
      ((ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun e1 ρ)),
      funext fun ρ => eq_of_div_mod (congrFun ((topE_iff hN _ _).1 e4) ρ) ?_, e5⟩
    have : yE lam I (b ρ) = yE lam I (b' ρ) := by
      by_cases l : ρ = ρ₀
      · exact l ▸ e3
      · exact congrFun e6 ⟨ρ, l⟩
    exact (mod_iff₁ _ _ _ _).2 fun j l => congrFun this ⟨j, l⟩
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_pos_iff.2 ⟨ρ₀⟩).ne'
    have : card {ρ // ρ ≠ ρ₀} = r := by simp [Fintype.card_subtype_compl, hr]
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, this, hr]
    rw [hN]
    ring

end HeightLimitLattices.Ending
