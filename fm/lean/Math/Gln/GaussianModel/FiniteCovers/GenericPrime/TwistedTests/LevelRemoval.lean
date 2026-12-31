import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.CommonPart
import Gln.GaussianModel.FiniteCovers.GenericPrime.TwistedTests.Shears
import Gln.GaussianModel.FiniteCovers.GenericPrime.Twist
import Gln.GaussianModel.FiniteCovers.CostFunction.TestFunctions.Transfer

noncomputable section
namespace FiniteCoverTheory.Generic.Tests
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Real Cost Cost.Tests Function

variable {a E E₀ W D B q m n : ℕ} {Ω A A' S α β : Type} {ζ : ℂ} {K : ℝ} {d₀ d : Fin W → Unit → Coord a → ℤ} [NeZero B] [NeZero q]

abbrev Guarded (D B q : ℕ) := Fin D → ZMod (B * q)

theorem high_lt (x : Guarded D B q) (j) : high q x j < B := Nat.div_lt_of_lt_mul ((x j).val_lt.trans_eq (mul_comm ..))

theorem high_eq_iff {x y : Guarded D B q} : high q x = high q y ↔ ∀ j, (high q x j : ZMod B) = high q y j := by
  simp only [funext_iff, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (high_lt _ _)]

theorem cast_high {x : Guarded D B q} {j} {z : ℤ} (h : x j = z) : (high q x j : ZMod B) = (z / q : ℤ) := by
  rw [high, ← Int.cast_natCast, Int.natCast_div, h, ZMod.val_intCast, Int.emod_def, Nat.cast_mul, mul_right_comm,
    Int.sub_mul_ediv_right _ _ (NeZero.ne _)]
  simp

variable (D B q) in
theorem exists_lens : ∃ l : Lens (Guarded D B q) (Fin D → ZMod B), ∀ x j, l.get x j = high q x j := by
  refine ⟨.trans (.ofEquiv (.ofBijective (fun x => (fun j => (high q x j : ZMod B), fun j => ((x j).val : ZMod q)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => funext fun j => ?_, by simp [mul_pow]⟩))) .fst, fun _ _ => rfl⟩
  exact ZMod.val_injective _ (Nat.ext_div_mod (congrFun (high_eq_iff.2 fun j => congr($e.1 j)) j) ((ZMod.natCast_eq_natCast_iff' ..).1 congr($e.2 j)))

theorem cast_ediv (z : ℤ) : ((z / q : ℤ) : ℝ) ≤ z / q ∧ (z / q : ℝ) < (z / q : ℤ) + 1 := by
  have : ⌊(z : ℝ) / q⌋ = z / q := by rw [Int.floor_div_natCast, Int.floor_intCast]
  exact this ▸ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem gap_le_of_near [Fintype Ω] {κ : Type} {c : Ω → κ} {k : Ω → α} {k' : Ω → β} {b R} (h : Near c b R) (f : c.FactorsThrough k) (f' : c.FactorsThrough k')
    (e : ∀ s s', R s s' → c s = c s' → (k s = k s' ↔ k' s = k' s')) : gap k k' ≤ 2 * b :=
  (add_le_add (((h.trans ((given_eq_zero ..).2 f').le).and (.refl _)).given_le fun s s' x => (e s s' x.1 (f' x.2)).2 x.2)
    (((h.trans ((given_eq_zero ..).2 f).le).and (.refl _)).given_le fun s s' x => (e s s' x.1 (f x.2)).1 x.2)).trans_eq (by ring)

abbrev upper {X : Type} : Lens (Core X a W E E₀) (Reg a E × X) := .trans .fst (.prod .snd .id)

@[simps] def outer {X : Type} (l : Lens X A) : Lens (Core X a W E E₀) (A × Fin W) :=
  ⟨fun s => (l.get s.1.2, s.1.1.1), fun x s => (((x.2, s.1.1.2), l.set x.1 s.1.2), s.2), by simp, by simp, by simp⟩

def goals {X : Type} (d₀ d : Fin W → Unit → Coord a → ℤ) (s : Core X a W E E₀) := (goal d₀ (s.1.1.1, s.2), goal d s.1.1)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {G : Gauss P.c.C}

theorem d2_spill [Fintype Ω] [Fintype S] (M : Model G (Ω × S)) (l : Lens Ω (Core (Guarded D B q) a W E E₀)) (k : S → Guarded D B q) :
    d2 (M.gate (spill (l.trans upper) k) • ((M.restrict .fst).restrict l).neg (twinGoal d₀ d m (high q)))
      (((M.restrict .fst).restrict l).neg (twinGoal d₀ d m (high q))) ≤ √(2 * (2 * carry Unit (Fin D) 15)) := by
  simp only [Model.neg_restrict, M.gate_smul_neg]
  let x (s : Ω × S) (j) : ℤ := ((l.get s.1).1.2 j).val
  have n := (Near.refl (Prod.snd : Ω × S → S)).int (I := Unit) (B := 15) (fun s _ j => (x s j - (k s.2 j).val) / q - x s j / q) (by simp) fun s s' e _ j => by
    have this (s) := And.intro (cast_ediv (q := q) (x s j)) (cast_ediv (q := q) (x s j - (k s'.2 j).val))
    simp only [Int.cast_sub, sub_div] at this ⊢
    rw [e, abs_le]; constructor <;> linarith [(this s).1, (this s).2, (this s').1, (this s').2]
  refine d2_neg_le M (gap_le_of_near (n.mono (zero_add _).le) (fun s s' e => by simpa using congr($e.2)) (fun s s' e => by simpa using congr($e.2))
    fun s s' e f => ?_)
  have : high q ((l.get s.1).1.2 - k s.2) = high q ((l.get s'.1).1.2 - k s'.2) ↔ high q (l.get s.1).1.2 = high q (l.get s'.1).1.2 := by
    simp only [high_eq_iff]; refine forall_congr' fun j => ?_
    rw [cast_high (z := x s j - (k s.2 j).val), cast_high (z := x s' j - (k s'.2 j).val), cast_high (z := x s j), cast_high (z := x s' j)]
    · have := congrArg (Int.cast (R := ZMod B)) congr($(e.2) () j)
      rw [Int.cast_sub, Int.cast_sub] at this; grind
    all_goals simp [x]
  simp [twinGoal, topGoal, this]

variable [NeZero E] [NeZero E₀]

theorem IsShiftPair.d2_push (h : IsShiftPair ζ K E E₀ d₀ d) {l : Lens (Guarded D (4 ^ n) q) (Isolation.Box D n)} (get : ∀ x j, l.get x j = high q x j)
    {v : Fin D → ℝ} (size : ∀ j, |2 ^ n * v j| ≤ E ^ 2) {f : Reg a E → Fin D → ℤ} (near : ∀ s j, |f s j - coord (s.vec ()) origin * (-q * (2 ^ n * v j))| ≤ 2)
    (M : Model G (Core (Guarded D (4 ^ n) q) a W E E₀)) :
    d2 ((M.restrict upper).gate (record fun s j => f s j) • M.neg (twinGoal d₀ d m (high q))) (M.neg fun s => (goals d₀ d s, testVar m v ((outer l).get s))) ≤
      √(2 * (2 * (carry Unit (Coord a) K + carry Unit (Fin D) 15))) := by
  rw [M.gate_restrict_eq_gate_perm, M.gate_smul_neg]
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let x (s : Core (Guarded D (4 ^ n) q) a W E E₀) (j) : ℤ := (s.1.2 j).val
  have t := (h.shift.near_offset h.mild (fun s _ => s.2.trans_le h.up) (·.1.1) (.refl fun s : Core (Guarded D (4 ^ n) q) a W E E₀ => goal d s.1.1)
    fun _ _ e => e).int (I := Unit) (B := 15) (fun s _ j => (x s j - f s.1.1.2 j) / q - (x s j / q + _root_.round (2 ^ n * (s.1.1.1.1 * v j)))) (by simp)
    fun s s' e _ j => by
      have key (s : Core (Guarded D (4 ^ n) q) a W E E₀) : |(((x s j - f s.1.1.2 j) / q - (x s j / q + _root_.round (2 ^ n * (s.1.1.1.1 * v j))) : ℤ) : ℝ) -
          coord (offset ζ word s.1.1 ()) origin * (2 ^ n * v j)| ≤ 7 / 2 := by
        have b : |f s.1.1.2 j / q + coord (s.1.1.2.vec ()) origin * (2 ^ n * v j)| ≤ 2 :=
          le_of_eq_of_le (by rw [← Nat.abs_cast q, ← abs_div, Nat.abs_cast]; congr 1; field_simp; ring) ((div_le_self (abs_nonneg _) q1).trans (near s.1.1.2 j))
        have c := cast_ediv (q := q) (x s j - f s.1.1.2 j)
        simp only [offset, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, coord_monom, smul_eq_mul, Int.cast_sub, Int.cast_add, sub_div, word] at c ⊢
        rw [abs_le]; constructor <;> linarith [abs_le.1 b, cast_ediv (q := q) (x s j), abs_le.1 (abs_sub_round (2 ^ n * (s.1.1.1.1 * v j)))]
      have : |(coord (offset ζ word s.1.1 ()) origin - coord (offset ζ word s'.1.1 ()) origin) * (2 ^ n * v j)| ≤ 8 := by
        grw [abs_mul, coord_sub_le, e.2, size, div_mul_cancel₀ _ (by simp [NeZero.ne])]
      rw [abs_le]; constructor <;> linarith [abs_le.1 this, abs_le.1 (key s), abs_le.1 (key s')]
  refine d2_neg_le M (gap_le_of_near (t.mono (by simp)) (fun s s' e => congr($e.2.1)) (fun s s' e => congr($e.1.2)) fun s s' e _ => ?_)
  have : high q (s.1.2 - fun j => (f s.1.1.2 j : ZMod (4 ^ n * q))) = high q (s'.1.2 - fun j => (f s'.1.1.2 j : ZMod (4 ^ n * q))) ↔
      (l.get s.1.2).move ((s.1.1.1.1 : ℝ) • v) = (l.get s'.1.2).move ((s'.1.1.1.1 : ℝ) • v) := by
    rw [high_eq_iff, funext_iff]; refine forall_congr' fun j => ?_
    simp only [Isolation.Box.move, get, Pi.smul_apply, smul_eq_mul]
    rw [cast_high (z := x s j - f s.1.1.2 j), cast_high (z := x s' j - f s'.1.1.2 j), cast_high (z := x s j), cast_high (z := x s' j)]
    · have := congrArg (Int.cast (R := ZMod (4 ^ n))) congr($(e.2) () j)
      simp only [Int.cast_sub, Int.cast_add] at this
      exact ⟨fun h => by linear_combination h - this, fun h => by linear_combination h + this⟩
    all_goals simp [x]
  simp [twinGoal, topGoal, goals, testVar, this]; tauto

variable {X : Type} [Fintype X] [Nonempty X] [NeZero W]

theorem remove_goals (M : Model G (Core X a W E E₀)) (l : Lens X A) (k : A × Fin W → α) :
    (M.neg fun s => (goals d₀ d s, k ((outer l).get s))) + M.neg (outer .id).get + M.flag (outer l).rest = (M.restrict (outer l)).neg k := by
  have x : Modular (fun s : Core X a W E E₀ => (goals d₀ d s, k ((outer l).get s))) (outer .id).get (fun s => k ((outer l).get s)) id 0 := by
    refine ⟨((given_eq_zero ..).2 ?_).le, ((given_eq_zero ..).2 ?_).le, ((given_eq_zero ..).2 ?_).le, ((given_eq_zero ..).2 ?_).le, ?_⟩
    · exact fun _ _ e => congrArg Prod.snd e
    · exact fun _ _ e => congrArg (fun s : X × Fin W => k (l.get s.1, s.2)) e
    · rintro ⟨⟨⟨u, _⟩, _⟩, _⟩ ⟨⟨⟨u', _⟩, _⟩, _⟩ e
      obtain rfl : u = u' := congr($e.2.2)
      simp_all [goals, goal]
    · rintro s _ (rfl : s = _); rfl
    have b := (ent_pair_le (goals d₀ d) fun s : Core X a W E E₀ => k ((outer l).get s)).trans (add_le_add (ent_le_card _) le_rfl)
    have c : Fintype.card (Core X a W E E₀) = Nat.card (Reg a E₀ × Reg a E) * Fintype.card (X × Fin W) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod]; ring
    rw [ent_id, (outer .id).uniform.ent_self, c, Nat.cast_mul, logb_mul (by simp [NeZero.ne]) (by positivity)]; linarith
  have y : Modular (outer l).rest (fun s : Core X a W E E₀ => k ((outer l).get s)) (fun _ => ()) (fun s => ((outer l).rest s, k ((outer l).get s))) 0 :=
    ⟨((given_eq_zero ..).2 fun _ _ _ => rfl).le, ((given_eq_zero ..).2 fun _ _ _ => rfl).le, (given_self _).le, (given_self _).le, by
      have : Finite A := .of_surjective l.get fun a => ⟨l.set a (Classical.arbitrary _), l.get_set ..⟩
      have := Fintype.ofFinite A
      have : info (fun s : Core X a W E E₀ => k ((outer l).get s)) (outer l).rest ≤ 0 :=
        (info_mono (fun _ _ => congrArg k) fun _ _ e => e).trans_eq (outer l).info_rest
      rw [info_comm, info_eq] at this; rw [ent_const]; linarith⟩
  have x := M.d2_neg_add_neg x; have y := M.d2_flag_add_neg y
  rw [M.neg_of_injective injective_id] at x
  simp only [add_zero, M.flag_const, zero_add, sqrt_zero, mul_zero] at x y
  rw [d2_eq_zero.1 (x.antisymm (d2_nonneg ..)), add_comm, d2_eq_zero.1 (y.antisymm (d2_nonneg ..)), M.neg_restrict]
  exact M.neg_congr fun _ _ => by simp only [Prod.mk.injEq, and_comm]

theorem forgets_goals {l : Lens (Guarded D B q) (Fin D → ZMod B)} (get : ∀ x j, l.get x j = high q x j) :
    given id (fun s : Core (Guarded D B q) a W E E₀ => (goals 0 0 s, id ((outer l).get s))) ≤ given id (high q : Guarded D B q → _) := by
  refine le_trans (given_mono ?_ fun s s' e => high_eq_iff.2 fun j => ?_)
    ((Lens.trans .fst .snd : Lens (Core (Guarded D B q) a W E E₀) _).uniform.given_eq id (high q)).le
  · rintro ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩; simp +contextual [goals, goal]
  · rw [← get, ← get]; exact congr($e.2.1 j)

end FiniteCoverTheory.Generic.Tests
