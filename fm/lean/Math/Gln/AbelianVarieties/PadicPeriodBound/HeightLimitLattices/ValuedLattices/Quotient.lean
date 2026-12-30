import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic

open Filter Topology
noncomputable section
namespace HeightLimitLattices
open AbcFoundations
universe u

structure PreLat (X : Type u) where
  R : X → X → Prop
  add : X → X → X
  meet : X → X → X
  top : X
  bot : X
  L : X → ℝ
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  inl : ∀ x y, R x (add x y)
  inr : ∀ x y, R y (add x y)
  sup : ∀ {x y z}, R x z → R y z → R (add x y) z
  fst : ∀ x y, R (meet x y) x
  snd : ∀ x y, R (meet x y) y
  inf : ∀ {x y z}, R z x → R z y → R z (meet x y)
  le_top : ∀ x, R x top
  bot_le : ∀ x, R bot x
  mono : ∀ {x y}, R x y → L x ≤ L y
  modular : ∀ x y, L (add x y) + L (meet x y) = L x + L y
  L_bot : L bot = 0
  up : ∀ a : ℕ → X, (∀ m n, m ≤ n → L (add (a m) (a n)) ≤ L (a n)) → ∀ c, Tendsto (fun n => L (a n)) atTop (𝓝 c) →
    ∃ b, (∀ n, L (add (a n) b) ≤ L b) ∧ L b = c
  down : ∀ a : ℕ → X, (∀ m n, m ≤ n → L (add (a n) (a m)) ≤ L (a m)) → ∀ c, Tendsto (fun n => L (a n)) atTop (𝓝 c) →
    ∃ b, (∀ n, L (add b (a n)) ≤ L (a n)) ∧ L b = c

namespace PreLat
variable {X : Type u} (P : PreLat X)

def le (x y : X) : Prop := P.L (P.add x y) ≤ P.L y
theorem le_of_R {x y} (h : P.R x y) : P.le x y := P.mono (P.sup h (P.refl y))
theorem anti (x) {z z'} (h : P.R z z') : P.L (P.add x z') - P.L z' ≤ P.L (P.add x z) - P.L z := by
  have := P.mono (P.inf (P.fst x z) (P.trans (P.snd x z) h))
  linarith [P.modular x z, P.modular x z']
theorem le_trans' {x y z} (h : P.le x y) (h' : P.le y z) : P.le x z := by
  have h₁ := P.anti x (P.inl y z)
  have h₂ := P.mono (P.sup (P.inl x (P.add y z)) (P.trans (P.inr y z) (P.inr x _)))
  unfold le at *
  linarith
theorem add_le {x y z} (h : P.le x z) (h' : P.le y z) : P.le (P.add x y) z := by
  have h₁ := P.anti x (P.inr y z)
  have h₂ := P.mono (P.sup (P.sup (P.inl x (P.add y z)) (P.trans (P.inl y z) (P.inr x _)))
    (P.trans (P.inr y z) (P.inr x _)))
  unfold le at *
  linarith
theorem le_meet {x y z} (h : P.le z x) (h' : P.le z y) : P.le z (P.meet x y) := by
  have h₁ := P.le_trans' (P.le_of_R (P.fst z x)) h'
  have h₂ := P.mono (P.inf (P.trans (P.fst (P.meet z x) y) (P.fst z x))
    (P.inf (P.trans (P.fst (P.meet z x) y) (P.snd z x)) (P.snd (P.meet z x) y)))
  unfold le at *
  linarith [P.modular z x, P.modular (P.meet z x) y, P.modular z (P.meet x y)]
theorem L_le {x y} (h : P.le x y) : P.L x ≤ P.L y := (P.mono (P.inl x y)).trans h

instance isPre : IsPreorder X P.le where
  refl x := P.le_of_R (P.refl x)
  trans _ _ _ := P.le_trans'

def setoid : Setoid X where
  r x y := P.le x y ∧ P.le y x
  iseqv := ⟨fun x => ⟨P.le_of_R (P.refl x), P.le_of_R (P.refl x)⟩, fun h => h.symm,
    fun h h' => ⟨P.le_trans' h.1 h'.1, P.le_trans' h'.2 h.2⟩⟩
def W : Type u := Quotient P.setoid
def cl (x : X) : P.W := Quotient.mk _ x
def out (a : P.W) : X := Quotient.out a
theorem mk_out (a : P.W) : P.cl (P.out a) = a := Quotient.out_eq a
theorem out_mk (x : X) : P.le (P.out (P.cl x)) x ∧ P.le x (P.out (P.cl x)) := Quotient.mk_out (s := P.setoid) x

instance lattice : Lattice P.W where
  le a b := P.le (P.out a) (P.out b)
  le_refl _ := P.le_of_R (P.refl _)
  le_trans _ _ _ := P.le_trans'
  le_antisymm a b h h' := by
    rw [← P.mk_out a, ← P.mk_out b]; exact Quotient.sound ⟨h, h'⟩
  sup a b := P.cl (P.add (P.out a) (P.out b))
  inf a b := P.cl (P.meet (P.out a) (P.out b))
  le_sup_left _ _ := P.le_trans' (P.le_of_R (P.inl _ _)) (P.out_mk _).2
  le_sup_right _ _ := P.le_trans' (P.le_of_R (P.inr _ _)) (P.out_mk _).2
  sup_le _ _ _ h h' := P.le_trans' (P.out_mk _).1 (P.add_le h h')
  inf_le_left _ _ := P.le_trans' (P.out_mk _).1 (P.le_of_R (P.fst _ _))
  inf_le_right _ _ := P.le_trans' (P.out_mk _).1 (P.le_of_R (P.snd _ _))
  le_inf _ _ _ h h' := P.le_trans' (P.le_meet h h') (P.out_mk _).2
theorem le_def (a b : P.W) : a ≤ b ↔ P.le (P.out a) (P.out b) := Iff.rfl
theorem mk_le {x y} (h : P.le x y) : P.cl x ≤ P.cl y :=
  P.le_trans' (P.out_mk x).1 (P.le_trans' h (P.out_mk y).2)
instance bounded : BoundedOrder P.W where
  top := P.cl P.top
  le_top _ := P.le_trans' (P.le_of_R (P.le_top _)) (P.out_mk _).2
  bot := P.cl P.bot
  bot_le _ := P.le_trans' (P.out_mk _).1 (P.le_of_R (P.bot_le _))
theorem L_out (x) : P.L (P.out (P.cl x)) = P.L x := le_antisymm (P.L_le (P.out_mk x).1) (P.L_le (P.out_mk x).2)

instance valLat : ValLat P.W where
  val a := P.L (P.out a)
  modular a b := (congrArg₂ (· + ·) (P.L_out _) (P.L_out _)).trans (P.modular _ _)
  strict a b h := by
    refine lt_of_not_ge fun h' => h.not_ge ?_
    have h₁ : P.L (P.add (P.out a) (P.out b)) ≤ P.L (P.out b) := h.le
    exact ((P.mono (P.sup (P.inr _ _) (P.inl _ _))).trans h₁).trans h'
  up a h hb := by
    have ht := tendsto_atTop_ciSup (f := fun n => P.L (P.out (a n))) (fun m n l => P.L_le (h l)) hb
    obtain ⟨b, h₁, h₂⟩ := P.up (fun n => P.out (a n)) (fun m n l => h l) _ ht
    exact ⟨P.cl b, fun n => P.le_trans' (h₁ n) (P.out_mk b).2, by rw [L_out, h₂]; exact ht⟩
  down a h hb := by
    have ht := tendsto_atTop_ciInf (f := fun n => P.L (P.out (a n))) (fun m n l => P.L_le (h l)) hb
    obtain ⟨b, h₁, h₂⟩ := P.down (fun n => P.out (a n)) (fun m n l => h l) _ ht
    exact ⟨P.cl b, fun n => P.le_trans' (P.out_mk b).1 (h₁ n), by rw [L_out, h₂]; exact ht⟩

theorem mk_add (x y) : P.cl (P.add x y) = P.cl x ⊔ P.cl y :=
  le_antisymm (P.mk_le (P.add_le (P.le_trans' (P.out_mk x).2 (P.le_of_R (P.inl _ _)))
      (P.le_trans' (P.out_mk y).2 (P.le_of_R (P.inr _ _)))))
    (sup_le (P.mk_le (P.le_of_R (P.inl _ _))) (P.mk_le (P.le_of_R (P.inr _ _))))
theorem mk_meet (x y) : P.cl (P.meet x y) = P.cl x ⊓ P.cl y :=
  le_antisymm (le_inf (P.mk_le (P.le_of_R (P.fst _ _))) (P.mk_le (P.le_of_R (P.snd _ _))))
    (P.mk_le (P.le_meet (P.le_trans' (P.le_of_R (P.fst _ _)) (P.out_mk x).1)
      (P.le_trans' (P.le_of_R (P.snd _ _)) (P.out_mk y).1)))

theorem exists_rkLat : ∃ (W : Type u) (_ : RkLat W) (cls : X → W), Function.Surjective cls ∧
    (∀ x, val (cls x) = P.L x) ∧ (∀ x y, P.R x y → cls x ≤ cls y) ∧ (∀ x y, cls (P.add x y) = cls x ⊔ cls y) ∧
    (∀ x y, cls (P.meet x y) = cls x ⊓ cls y) ∧ cls P.top = ⊤ ∧ cls P.bot = ⊥ :=
  ⟨P.W, RkLat.ofValLat P.W ((P.L_out _).trans P.L_bot), P.cl, fun a => ⟨_, P.mk_out a⟩, P.L_out,
    fun _ _ h => P.mk_le (P.le_of_R h), P.mk_add, P.mk_meet, rfl, rfl⟩

end PreLat
end HeightLimitLattices
