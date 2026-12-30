import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.Part01

open Fintype Finset Matrix
noncomputable section
namespace PeriodBoundConeSystems.EG
open Classical HeightLimitLattices PeriodBoundGradedLattices.Ar
variable {Ω : Type} [Fintype Ω] {N q I : ℕ} [NeZero N] [NeZero q]

def dig (q n : ℕ) (x : ZMod N) : ZMod q := (x.val / q ^ n : ℕ)
omit [NeZero N] in
theorem low_iff (m) (x y : ZMod N) : x.val % q ^ m = y.val % q ^ m ↔ ∀ n < m, dig q n x = dig q n y := by
  simpa [dig, ZMod.natCast_eq_natCast_iff', Nat.mod_one] using gradedLattices_lemma1 one_pos (NeZero.pos q) x.val y.val m
theorem hi_iff (hN : N = q ^ I) {m} (hm : m ≤ I) (x y : ZMod N) :
    x.val / q ^ m = y.val / q ^ m ↔ ∀ n : Fin I, m ≤ n.1 → dig q n x = dig q n y := by
  have lt : ∀ x : ZMod N, x.val / q ^ m % (1 * q ^ (I - m)) = x.val / q ^ m := fun x => Nat.mod_eq_of_lt (by
    rw [one_mul, Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos q) _), ← pow_add, Nat.sub_add_cancel hm, ← hN]; exact x.val_lt)
  have := gradedLattices_lemma1 one_pos (NeZero.pos q) (x.val / q ^ m) (y.val / q ^ m) (I - m)
  rw [lt, lt] at this
  simp only [this, Nat.mod_one, true_and, Nat.div_one, Nat.div_div_eq_div_mul, ← pow_add, dig, ZMod.natCast_eq_natCast_iff']
  refine ⟨fun h n l => ?_, fun h i l => h ⟨m + i, by omega⟩ (by simp)⟩
  have := h (n - m) (by omega)
  rwa [Nat.add_sub_cancel' l] at this
theorem dig_add (hN : N = q ^ I) (hq : q ∣ N) {n} (hn : n < I) (x w : ZMod N) :
    dig q n (x + ((q ^ n : ℕ) : ZMod N) * w) = dig q n x + ZMod.castHom hq (ZMod q) w := by
  have e : x + (q ^ n : ℕ) * w = ((x.val + q ^ n * w.val : ℕ) : ZMod N) := by simp
  have hN' : N = q ^ n * (q * q ^ (I - n - 1)) := by rw [hN, ← pow_succ', ← pow_add]; congr 1; omega
  rw [e, dig, ZMod.val_natCast]
  generalize hy : x.val + q ^ n * w.val = y
  have : y % N / q ^ n = y / q ^ n % (q * q ^ (I - n - 1)) := by rw [hN', Nat.mod_mul_right_div_self]
  rw [this, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mul_right_mod _ _ _), ← hy,
    Nat.add_mul_div_left _ _ (pow_pos (NeZero.pos q) _), Nat.cast_add, dig, ZMod.castHom_apply, ZMod.natCast_val]
variable {R : Type} [Fintype R]
def FlZ (q : ℕ) (Z : Ω → R → ZMod N) (m : ℕ) : Setoid Ω := Setoid.ker fun ω r => (Z ω r).val % q ^ m
omit [Fintype Ω] [Fintype R] [NeZero q] in
theorem FlZ_iff (hN : N = q ^ I) {m} (hm : m ≤ I) (Z : Ω → R → ZMod N) (a b) :
    FlZ q Z m a b ↔ ∀ r, ((q ^ m : ℕ) : ZMod N) ∣ Z a r - Z b r :=
  funext_iff.trans (forall_congr' fun _ => mod_iff (hN ▸ pow_dvd_pow _ hm) _ _)
omit [Fintype Ω] in
theorem coneSystems_lemma7 (hN : N = q ^ I) (hq : q ∣ N) (n : Fin I) {Z : Ω → R → ZMod N} {a b} (h : FlZ q Z n a b) (f : R → ZMod N) :
    dig q n (f ⬝ᵥ Z a) = dig q n (f ⬝ᵥ Z b) ↔
      (ZMod.castHom hq (ZMod q) ∘ f) ⬝ᵥ (fun r => dig q n (Z a r)) = (ZMod.castHom hq (ZMod q) ∘ f) ⬝ᵥ fun r => dig q n (Z b r) := by
  choose w hw using (FlZ_iff hN n.2.le Z a b).1 h
  have e : ∀ r, Z a r = Z b r + (q ^ n.1 : ℕ) * w r := fun r => by rw [← hw]; ring
  have e' : f ⬝ᵥ Z a = f ⬝ᵥ Z b + (q ^ n.1 : ℕ) * (f ⬝ᵥ w) := by
    simp only [dotProduct, e, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e', dig_add hN hq n.2]
  simp only [e, dig_add hN hq n.2, dotProduct, mul_add, sum_add_distrib, add_eq_left, map_sum, map_mul, Function.comp]
omit [Fintype Ω] [NeZero q] in
theorem FlZ_lin [DecidableEq R] (hN : N = q ^ I) {m} (hm : m ≤ I) (Z : Ω → R → ZMod N) {u : Matrix R R (ZMod N)} (hu : IsUnit u) (a b) :
    FlZ q (fun ω => u *ᵥ Z ω) m a b ↔ FlZ q Z m a b := by
  have k : ∀ (Z : Ω → R → ZMod N) (u : Matrix R R (ZMod N)), FlZ q Z m a b → FlZ q (fun ω => u *ᵥ Z ω) m a b := fun Z u h =>
    (FlZ_iff hN hm _ _ _).2 fun r => by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact dvd_sum fun i _ => ((FlZ_iff hN hm _ _ _).1 h i).mul_left _
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨fun h => ?_, k _ _⟩
  have := k _ v h
  rwa [show (fun ω => v *ᵥ u *ᵥ Z ω) = Z from funext fun ω => by rw [mulVec_mulVec, hv, one_mulVec]] at this
theorem dg_one (hN : N = q ^ I) {Z : Ω → R → ZMod N} (h : Unif Z) : Dg (FlZ q Z) I fun ω n r => dig q n (Z ω r) := by
  refine ⟨h.compP (unif_equiv (.ofBijective (fun (x : R → ZMod N) (n : Fin I) r => dig q n (x r))
    ((bijective_iff_injective_and_card _).2 ⟨fun x y e => funext fun r => ?_, ?_⟩))), fun m hm a b => ?_⟩
  · simpa [ZMod.val_injective N |>.eq_iff] using (hi_iff hN (Nat.zero_le _) (x r) (y r)).2 fun n _ => congrFun (congrFun e n) r
  · simp only [card_fun, ZMod.card, Fintype.card_fin]; rw [hN, ← pow_mul, ← pow_mul, mul_comm]
  · refine funext_iff.trans ⟨fun x n l => funext fun r => (low_iff _ _ _).1 (x r) _ l,
      fun x r => (low_iff _ _ _).2 fun n l => congrFun (x ⟨n, by omega⟩ l) r⟩
theorem coneSystems_lemma6 [DecidableEq R] (hN : N = q ^ I) {Z : Ω → R → ZMod N} (h : Unif Z) {u : Matrix R R (ZMod N)} (hu : IsUnit u) :
    Dg (FlZ q Z) I fun ω n r => dig q n ((u *ᵥ Z ω) r) := by
  have := dg_one hN (h.compP (unif_equiv (.ofBijective u.mulVec (Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit hu)))))
  exact ⟨this.1, fun m hm a b => (FlZ_lin hN hm Z hu a b).symm.trans (this.2 m hm a b)⟩
theorem Dg.comp {Fl : ℕ → Setoid Ω} {K K' : Type} [Fintype K] {Γ : K → Type} [∀ k, Fintype (Γ k)] {Γ' : K' → Type} {z : Ω → Fin I → ∀ k, Γ k}
    (h : Dg Fl I z) (β : Fin I → (∀ k, Γ k) → ∀ k, Γ' k) (hβ : ∀ n, Function.Bijective (β n)) : Dg Fl I fun ω n => β n (z ω n) :=
  ⟨h.1.compP (unif_equiv (Equiv.piCongrRight fun n => .ofBijective _ (hβ n))),
    fun m hm a b => (h.2 m hm a b).trans (forall₂_congr fun n _ => (hβ n).1.eq_iff.symm)⟩

variable {G Y ι : Type} [AddCommGroup G] [AddCommGroup Y] (φ : Y →+ G)
def GK (φ : Y →+ G) : Option (Option ι) ⊕ ι → Type
  | .inl none => G ⧸ φ.range
  | .inl (some _) => φ.range
  | .inr _ => φ.ker
instance [Fintype G] [Fintype Y] : ∀ k : Option (Option ι) ⊕ ι, Fintype (GK φ k)
  | .inl none => show Fintype (G ⧸ φ.range) from .ofFinite _
  | .inl (some _) => show Fintype φ.range from .ofFinite _
  | .inr _ => show Fintype φ.ker from .ofFinite _
def sec (g : G) : φ.range := ⟨-(QuotientAddGroup.mk g : G ⧸ φ.range).out + g, QuotientAddGroup.eq.1 (Quotient.out_eq' _)⟩
def kp (y : Y) : φ.ker := ⟨y - Function.invFun φ (φ y), by
  rw [AddMonoidHom.mem_ker, map_sub, Function.invFun_eq (f := φ) ⟨y, rfl⟩, sub_self]⟩
theorem sec_iff {g g' : G} (h : (QuotientAddGroup.mk g : G ⧸ φ.range) = QuotientAddGroup.mk g') : sec φ g = sec φ g' ↔ g = g' := by
  simp [sec, h]
theorem mk_add (g y) : (QuotientAddGroup.mk (g + φ y) : G ⧸ φ.range) = QuotientAddGroup.mk g :=
  Eq.symm (QuotientAddGroup.eq.2 (AddMonoidHom.mem_range.2 ⟨y, by simp⟩))
theorem kp_iff {y y' : Y} (h : φ y = φ y') : kp φ y = kp φ y' ↔ y = y' := by simp [kp, h]
def bet (ε : ℕ) (x : G × (ι → Y)) : ∀ k : Option (Option ι) ⊕ ι, GK φ k
  | .inl none => (QuotientAddGroup.mk x.1 : G ⧸ φ.range)
  | .inl (some none) => sec φ x.1
  | .inl (some (some i)) => sec φ (ε • x.1 + φ (x.2 i))
  | .inr i => kp φ (x.2 i)
theorem coneSystems_lemma5 {ε} {x x' : G × (ι → Y)} (h : ε • x.1 = ε • x'.1) (i) : x.2 i = x'.2 i ↔
    bet φ ε x (.inl (some (some i))) = bet φ ε x' (.inl (some (some i))) ∧ bet φ ε x (.inr i) = bet φ ε x' (.inr i) := by
  refine ⟨fun e => ⟨congrArg (sec φ) (by rw [h, e]), congrArg (kp φ) e⟩, fun ⟨a, b⟩ => (kp_iff φ ?_).1 b⟩
  have := (sec_iff φ (by rw [mk_add, mk_add, h])).1 a
  rwa [h, add_right_inj] at this
theorem coneSystems_lemma4 {x x' : G × (ι → Y)} (i) : x.1 + φ (x.2 i) = x'.1 + φ (x'.2 i) ↔
    bet φ 1 x (.inl none) = bet φ 1 x' (.inl none) ∧ bet φ 1 x (.inl (some (some i))) = bet φ 1 x' (.inl (some (some i))) := by
  simp only [bet, one_smul]
  refine ⟨fun e => ⟨(mk_add φ _ _).symm.trans ((congrArg _ e).trans (mk_add φ _ _)), by rw [e]⟩, fun ⟨a, b⟩ => (sec_iff φ ?_).1 b⟩
  rw [mk_add, mk_add]; exact a
theorem coneSystems_lemma3 (ε) : Function.Bijective (bet (ι := ι) φ ε) := by
  refine ⟨fun x x' e => ?_, fun c => ?_⟩
  · have a : x.1 = x'.1 := (sec_iff φ (congrFun e (.inl none))).1 (congrFun e (.inl (some none)))
    exact Prod.ext a (funext fun i => (coneSystems_lemma5 φ (by rw [a]) i).2 ⟨congrFun e _, congrFun e _⟩)
  · let c₀ : G ⧸ φ.range := c (.inl none)
    let s : Option ι → φ.range := fun i => c (.inl (some i))
    let k : ι → φ.ker := fun i => c (.inr i)
    let θ : G := c₀.out + s none
    have m : (QuotientAddGroup.mk θ : G ⧸ φ.range) = c₀ := by
      obtain ⟨y, hy⟩ := (s none).2
      simp only [θ, ← hy, mk_add]; exact Quotient.out_eq' _
    let v : ι → φ.range := fun i => s (some i) - sec φ (ε • θ)
    have hv : ∀ i, φ (k i + Function.invFun φ (v i)) = v i := fun i => by
      rw [map_add, (k i).2, zero_add, Function.invFun_eq (f := φ) (v i).2]
    refine ⟨(θ, fun i => k i + Function.invFun φ (v i)), funext fun x => ?_⟩
    rcases x with (_ | _ | i) | i
    · exact m
    · exact Subtype.ext (show -_ + θ = (s none).1 by rw [m]; simp [θ])
    · refine Subtype.ext (show -_ + _ = (s (some i)).1 from ?_)
      rw [mk_add, hv]; simp [v, sec]; abel
    · exact Subtype.ext (show _ - _ = (k i).1 by rw [hv]; simp)
omit [NeZero N] in
theorem card_quot {l b : ℕ} (hl : 0 < l) (H : AddSubgroup (R → ZMod q)) (h : ∀ y, l ^ b • y ∈ H) :
    Nat.card ((R → ZMod q) ⧸ H) ≤ (l ^ b) ^ card R := by
  have := Nat.card_le_card_of_surjective (fun x : R → Fin (l ^ b) => (QuotientAddGroup.mk fun r => ((x r).1 : ZMod q) : _ ⧸ H)) fun c => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨fun r => ⟨(y r).val % l ^ b, Nat.mod_lt _ (pow_pos hl _)⟩, QuotientAddGroup.eq.2 ?_⟩
    convert h fun r => ((y r).val / l ^ b : ℕ) using 1
    funext r
    have := congrArg (Nat.cast : ℕ → ZMod q) (Nat.mod_add_div (y r).val (l ^ b))
    rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at this
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
    linear_combination -this
  simpa using this

end PeriodBoundConeSystems.EG
