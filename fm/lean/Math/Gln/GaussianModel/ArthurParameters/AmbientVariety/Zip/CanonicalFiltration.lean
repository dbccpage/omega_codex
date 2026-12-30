import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.HodgePosition
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.Automaton

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset Filter

variable {R S : Type} [CommRing R] [CommRing S]

section

variable {N p e q : ℕ} {C J : Finset (Fin N)} {X Y X' Y' : Matrix (Fin N) (Fin N) R}

def levi (C : Finset (Fin N)) (X : Matrix (Fin N) (Fin N) R) : Matrix (Fin N) (Fin N) R := .of fun i j => if i ∈ C ↔ j ∈ C then X i j else 0

theorem levi_apply (i j) : levi C X i j = if i ∈ C ↔ j ∈ C then X i j else 0 := rfl

@[simp] theorem levi_compl : levi Cᶜ X = levi C X := by simp [levi, not_iff_not]

@[simp] theorem levi_one : levi C (1 : Matrix _ _ R) = 1 := by ext i j; simp only [levi_apply, one_apply]; grind

theorem Sends.levi_mul (a : Sends X C C) (b : Sends Y C C) : levi C (X * Y) = levi C X * levi C Y := by
  ext i j; simp only [levi_apply, mul_apply, ite_sum_zero]
  refine sum_congr rfl fun k _ => ?_
  by_cases i ∈ C <;> by_cases j ∈ C <;> by_cases k ∈ C <;> simp_all [Sends]

structure Link (C : Finset (Fin N)) (q : ℕ) (X Y : Matrix (Fin N) (Fin N) R) : Prop where
  left : Sends X C C
  right : Sends Y Cᶜ Cᶜ
  eq (i j) : (i ∈ C ↔ j ∈ C) → Y i j = X i j ^ q

theorem Link.map (h : Link C q X Y) (f : R →+* S) : Link C q (X.map f) (Y.map f) := ⟨h.left.map f, h.right.map f, fun i j e => by simp [h.eq i j e]⟩

variable [hp : Fact p.Prime]

theorem link_iff : Link C (p ^ e) X Y ↔ Sends X C C ∧ Sends Y Cᶜ Cᶜ ∧ levi C Y = (levi C X).map (· ^ p ^ e) :=
  ⟨fun h => ⟨h.1, h.2, by ext i j; simp +contextual [levi_apply, h.eq i j, hp.out.ne_zero]⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun i j e => by simpa [levi_apply, e] using congr($c i j)⟩⟩

theorem Sends.link (a : Sends X C C) : Link C (p ^ e) X ((levi C X).map (· ^ p ^ e)) :=
  ⟨a, by simp +contextual [Sends, levi_apply, hp.out.ne_zero], by simp +contextual [levi_apply]⟩

theorem Link.sends (h : Link C (p ^ e) X Y) {b} (s : Sends X (cut C (!b) J) (cut C (!b) J)) : Sends Y (cut Cᶜ b J) (cut Cᶜ b J) := fun i n j m => by
  by_cases e : i ∈ C ↔ j ∈ C
  · rw [h.eq i j e, s i _ j _, zero_pow (by simp [hp.out.ne_zero])] <;> cases b <;> simp_all
  · apply h.right <;> cases b <;> simp_all

variable [CharP R p]

theorem map_pow_mul : (X * Y).map (· ^ p ^ e) = X.map (· ^ p ^ e) * Y.map (· ^ p ^ e) := Matrix.map_mul (f := iterateFrobenius R p e)

theorem map_pow_one : (1 : Matrix (Fin N) (Fin N) R).map (· ^ p ^ e) = 1 := (iterateFrobenius R p e).mapMatrix.map_one

theorem Sends.levi_inv {g : GL (Fin N) R} (a : Sends g.1 C C) : (levi C g.1).map (· ^ p ^ e) * (levi C g⁻¹.1).map (· ^ p ^ e) = 1 := by
  rw [← map_pow_mul, ← a.levi_mul a.inv, g.mul_inv, levi_one, map_pow_one]

theorem Link.mul (h : Link C (p ^ e) X Y) (h' : Link C (p ^ e) X' Y') : Link C (p ^ e) (X * X') (Y * Y') :=
  link_iff.2 ⟨h.1.mul h'.1, h.2.mul h'.2, by
    rw [h.1.levi_mul h'.1, map_pow_mul, ← (link_iff.1 h).2.2, ← (link_iff.1 h').2.2]; simpa using h.2.levi_mul h'.2⟩

theorem Link.inv {g Φ : GL (Fin N) R} (h : Link C (p ^ e) g.1 Φ.1) : Link C (p ^ e) g⁻¹.1 Φ⁻¹.1 := by
  refine link_iff.2 ⟨h.1.inv, h.2.inv, left_inv_eq_right_inv ?_ h.1.levi_inv⟩
  have := h.2.inv.levi_mul h.2
  rw [Φ.inv_mul, levi_one, levi_compl, levi_compl, (link_iff.1 h).2.2] at this; exact this.symm

end

structure Shape where
  (p N : ℕ)
  [prime : Fact p.Prime]
  C : Bool → Finset (Fin N)
  e : Bool → ℕ
  two_lt (l) : 2 < p ^ e l

attribute [instance] Shape.prime

namespace Shape

variable (𝔗 : Shape)

@[irreducible] def M : Machine (Bool → Finset (Fin 𝔗.N)) (𝔗.p ^ 𝔗.e ·) := (nonempty_machine _ 𝔗.two_lt).some

variable (R) in
abbrev Point : Type := Bool → GL (Fin 𝔗.N) R

variable {𝔗} in
def Point.map (f : R →+* S) (x : 𝔗.Point R) : 𝔗.Point S := fun l => .map f (x l)

structure Iso (x y : 𝔗.Point R) where
  (h Φ : Bool → GL (Fin 𝔗.N) R)
  link (l) : Link (𝔗.C l) (𝔗.p ^ 𝔗.e l) (h l).1 (Φ (!l)).1
  eq (l) : y l * Φ l = h l * x l

@[ext] structure Kind where
  (A J : Bool → 𝔗.M.Q → Finset (Fin 𝔗.N))
  start (l) : A l 𝔗.M.start = ∅
  next (l b s) : A (!l) (𝔗.M.next b s) = cut (𝔗.C l)ᶜ b (J l s)
  std (l s) : Std (𝔗.C l) (J l s)
  mono {l s t} : A l s ⊆ A l t → J l s ⊆ J l t
  card (l s) : #(J l s) = #(A l s)

variable {𝔗} {x y z : 𝔗.Point R}

namespace Iso

def char (γ : 𝔗.Iso x y) : R := ∏ l, principalMinor (γ.h l).1 (𝔗.C l)ᶜ

def map (γ : 𝔗.Iso x y) (f : R →+* S) : 𝔗.Iso (x.map f) (y.map f) :=
  ⟨Point.map f γ.h, Point.map f γ.Φ, fun l => (γ.link l).map f, fun l => by simp only [Point.map, ← map_mul, γ.eq]⟩

theorem char_map (γ : 𝔗.Iso x y) (f : R →+* S) : (γ.map f).char = f γ.char := (prod_congr rfl fun _ _ => principalMinor_map f).trans (map_prod ..).symm

variable [CharP R 𝔗.p]

def symm (γ : 𝔗.Iso x y) : 𝔗.Iso y x :=
  ⟨γ.h⁻¹, γ.Φ⁻¹, fun l => (γ.link l).inv, fun l => by simp [eq_mul_inv_of_mul_eq (γ.eq l), mul_assoc]⟩

def trans (γ : 𝔗.Iso x y) (δ : 𝔗.Iso y z) : 𝔗.Iso x z :=
  ⟨δ.h * γ.h, δ.Φ * γ.Φ, fun l => (δ.link l).mul (γ.link l), fun l => by
    rw [Pi.mul_apply, ← mul_assoc, δ.eq, mul_assoc, γ.eq, ← mul_assoc]; rfl⟩

theorem char_trans (γ : 𝔗.Iso x y) (δ : 𝔗.Iso y z) : (γ.trans δ).char = γ.char * δ.char := by
  simp only [char, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  simpa only [← transpose_mul, principalMinor_transpose₂] using! (δ.link l).left.transpose.principalMinor_mul_of_sends (X := (γ.h l).1ᵀ)

theorem char_symm (γ : 𝔗.Iso x y) : γ.char * γ.symm.char = 1 := by rw [← char_trans]; simp [char, trans, symm]

end Iso

theorem exists_iso [CharP R 𝔗.p] (x : 𝔗.Point R) {h : Bool → GL (Fin 𝔗.N) R} (s : ∀ l, Sends (h l).1 (𝔗.C l) (𝔗.C l)) :
    ∃ y, ∃ γ : 𝔗.Iso x y, γ.h = h := by
  let Φ (l) : GL (Fin 𝔗.N) R := ⟨_, _, (s l).levi_inv (p := 𝔗.p) (e := 𝔗.e l), (s l).inv.levi_inv⟩
  exact ⟨fun l => h l * x l * (Φ (!l))⁻¹, ⟨h, fun l => Φ (!l), fun l => by rw [Bool.not_not]; exact (s l).link, by simp⟩, rfl⟩

namespace Kind

variable (τ : 𝔗.Kind)

def Has (x : 𝔗.Point R) : Prop := ∀ l s, Weak (𝔗.C l) (x l) (τ.A l s) (τ.J l s)

def hasse (x : 𝔗.Point R) : R := ∏ l, ∏ s, signedMinor (x l).1 (τ.J l s) (τ.A l s) ^ (𝔗.p ^ 𝔗.e l * 𝔗.M.w l s)

theorem hasse_map (f : R →+* S) : τ.hasse (x.map f) = f (τ.hasse x) := by simp only [hasse, map_prod, map_pow, ← minor_map₂]; rfl

theorem hasse_ne [IsDomain R] : τ.hasse x ≠ 0 ↔ ∀ l s, signedMinor (x l).1 (τ.J l s) (τ.A l s) ≠ 0 := by
  simp only [hasse, prod_ne_zero_iff]; simp [𝔗.prime.out.ne_zero, (𝔗.M.w_pos ..).ne', -Bool.forall_bool]

theorem J_start (l) : τ.J l 𝔗.M.start = ∅ := by simpa [τ.start] using τ.card l 𝔗.M.start

theorem lower (l s) : Lower (𝔗.C (!l))ᶜ (τ.A l s) :=
  𝔗.M.induction (P := (Lower _ <| τ.A l ·)) (by simp [τ.start, Lower]) (fun b s _ => by simpa [← τ.next] using (τ.std (!l) s).compl.lower b) s

end Kind

def Good (y : 𝔗.Point R) : ℕ → Bool → Finset (Fin 𝔗.N) → Prop
  | 0, _, _ => True
  | n + 1, l, A => ∃ J, Meets (𝔗.C l) (y l) A J ∧ ∀ b, Good y n (!l) (cut (𝔗.C l)ᶜ b J)

variable [IsDomain R] [ValuationRing R] [CharP R 𝔗.p]

theorem exists_good (x : 𝔗.Point R) (n : ℕ) : ∃ y, Nonempty (𝔗.Iso x y) ∧ ∀ l, Good y n l ∅ := by
  induction n with
  | zero => obtain ⟨y, γ, -⟩ := exists_iso x (h := 1) fun _ => sends_one subset_rfl; exact ⟨y, ⟨γ⟩, fun _ => trivial⟩
  | succ n ih =>
  obtain ⟨y, ⟨δ⟩, ih⟩ := ih
  choose h c meets using fun l => exists_meets (𝔗.C l) (𝔗.C (!l))ᶜ (y l)
  obtain ⟨z, γ, rfl⟩ := exists_iso y c
  suffices ∀ n l A, Lower (𝔗.C (!l))ᶜ A → Sends (γ.Φ l).1 A A → Good y n l A → Good z (n + 1) l A from
    ⟨z, ⟨δ.trans γ⟩, fun l => this n l ∅ (by simp [Lower]) sends_empty (ih l)⟩
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro l A low s g
  obtain ⟨J, m⟩ := meets l A low
  replace m : Meets (𝔗.C l) (z l) A J := eq_mul_inv_of_mul_eq (γ.eq l) ▸ m.mul_right s.inv
  refine ⟨J, m, fun b => ?_⟩
  obtain _ | n := n
  · trivial
  obtain ⟨J', m', g⟩ := g
  obtain rfl : J' = J := eq_of_subset_of_card_le (m'.subset m (γ.eq l) (c l) s) (m.card.trans m'.card.symm).le
  exact ih n n.lt_succ_self _ _ (by simpa using m.std.compl.lower b) ((γ.link l).sends (m'.sends m (γ.eq l) (c l) s _)) (g b)

theorem exists_kind (x : 𝔗.Point R) : ∃ y, Nonempty (𝔗.Iso x y) ∧ ∃ τ : 𝔗.Kind, τ.Has y ∧ τ.hasse y ≠ 0 := by
  let J (y : 𝔗.Point R) (l A) := Classical.epsilon (Meets (𝔗.C l) (y l) A)
  let A (y : 𝔗.Point R) (l s) := 𝔗.M.run (fun _ => ∅) (fun b A l => cut (𝔗.C (!l))ᶜ b (J y (!l) (A (!l)))) s l
  have start (y l) : A y l 𝔗.M.start = ∅ := by simp [A, 𝔗.M.run_start]
  have next (y l b s) : A y (!l) (𝔗.M.next b s) = cut (𝔗.C l)ᶜ b (J y l (A y l s)) := by simp [A, 𝔗.M.run_next]
  have all : ∀ s n, ∀ᶠ m in atTop, ∀ y, (∀ l, Good y m l ∅) → ∀ l, ∃ i ≥ n, Good y i l (A y l s) := by
    refine 𝔗.M.induction (fun n => (eventually_ge_atTop n).mono fun m k y g l => ⟨m, k, start y l ▸ g l⟩) fun b s ih n => ?_
    refine (ih (n + 1)).mono fun m k y g => Bool.involutive_not.surjective.forall.2 fun l => ?_
    obtain ⟨_ | i, le, g⟩ := k y g l
    · omega
    obtain ⟨J', m, g⟩ := g
    have m' := Classical.epsilon_spec ⟨J', m⟩
    exact ⟨i, by omega, by rw [next, show J y l _ = J' from (m'.mono m subset_rfl).antisymm (m.mono m' subset_rfl)]; exact g b⟩
  obtain ⟨n, all⟩ := (eventually_all.2 (all · 1)).exists
  obtain ⟨y, γ, g⟩ := exists_good x n
  have m (l s) : Meets (𝔗.C l) (y l) (A y l s) (J y l (A y l s)) := by
    obtain ⟨_ | i, le, g⟩ := all s y g l
    exacts [by omega, Classical.epsilon_spec (g.imp fun _ => And.left)]
  let τ : 𝔗.Kind := ⟨A y, fun l s => J y l (A y l s), start y, next y, (m · · |>.std), (m ..).mono (m ..), (m · · |>.card)⟩
  exact ⟨y, γ, τ, (m · · |>.toWeak), τ.hasse_ne.2 (m · · |>.ne)⟩

end Shape

end ArthurParameters.Ambient.Zip
