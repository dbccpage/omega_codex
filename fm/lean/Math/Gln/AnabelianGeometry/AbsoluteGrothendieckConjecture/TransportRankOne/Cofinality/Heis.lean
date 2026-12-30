import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.TransportRankOne.Cof

@[ext] structure cf_H (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

variable {N : ℕ}

instance cofinalityInstance4 : Mul (cf_H N) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩
instance cofinalityInstance5 : One (cf_H N) := ⟨⟨0, 0, 0⟩⟩
instance cofinalityInstance3 : Inv (cf_H N) := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

@[simp] theorem cofinality_lemma9 (a b : cf_H N) : (a * b).x = a.x + b.x := rfl
@[simp] theorem cofinality_lemma10 (a b : cf_H N) : (a * b).y = a.y + b.y := rfl
@[simp] theorem cofinality_lemma11 (a b : cf_H N) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem cofinality_lemma12 : (1 : cf_H N).x = 0 := rfl
@[simp] theorem cofinality_lemma13 : (1 : cf_H N).y = 0 := rfl
@[simp] theorem cofinality_lemma14 : (1 : cf_H N).z = 0 := rfl
@[simp] theorem cofinality_lemma6 (a : cf_H N) : (a⁻¹).x = -a.x := rfl
@[simp] theorem cofinality_lemma7 (a : cf_H N) : (a⁻¹).y = -a.y := rfl
@[simp] theorem cofinality_lemma8 (a : cf_H N) : (a⁻¹).z = -a.z + a.x * a.y := rfl

instance cofinalityInstance2 : Group (cf_H N) :=
  Group.ofLeftAxioms (fun a b c => by ext <;> simp <;> ring) (fun a => by ext <;> simp)
    (fun a => by ext <;> simp <;> ring)

theorem cofinality_lemma2 (a b : cf_H N) : a * b * a⁻¹ * b⁻¹ = ⟨0, 0, a.x * b.y - b.x * a.y⟩ := by
  ext <;> simp <;> ring

theorem cofinality_lemma3 (g w : cf_H N) (hx : w.x = 0) (hy : w.y = 0) : g * w * g⁻¹ = w := by
  ext <;> simp [hx, hy] <;> ring

def cofinalityDef2 : cf_H N →* Multiplicative (ZMod N) where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def cofinalityDef3 : cf_H N →* Multiplicative (ZMod N) where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

def cofinalityDef1 : cf_H N ≃ ZMod N × ZMod N × ZMod N where
  toFun a := (a.x, a.y, a.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance cofinalityInstance1 (p k : ℕ) [Fact p.Prime] : Finite (cf_H (p ^ k)) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ cofinalityDef1.symm

theorem cofinality_lemma1 : Nat.card (cf_H N) = N ^ 3 := by
  rw [Nat.card_congr cofinalityDef1, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

theorem cofinality_lemma4 (p k : ℕ) [Fact p.Prime] : IsPGroup p (cf_H (p ^ k)) :=
  IsPGroup.of_card (n := 3 * k) (by rw [cofinality_lemma1, ← pow_mul, mul_comm])

theorem cofinality_lemma5 (p k : ℕ) (g : cf_H (p ^ k)) : g ^ (p ^ (3 * k)) = 1 := by
  have h := pow_card_eq_one' (G := cf_H (p ^ k)) (x := g)
  rwa [cofinality_lemma1, ← pow_mul, mul_comm] at h

end AbsoluteGrothendieck.TransportRankOne.Cof
