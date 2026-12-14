import WolandErasure.Support
import WolandErasure.Search
namespace Erasure.Prices
abbrev Mask := Bool × Bool × Bool
local instance (P : Mask → Prop) [∀ m, Decidable (P m)] : Decidable (∀ m, P m) :=
  decidable_of_iff (∀ i j k : Bool, P (i,j,k))
    ⟨fun h ⟨i,j,k⟩ => h i j k,fun h i j k => h (i,j,k)⟩
def a : Mask := (true,false,false)
def bc : Mask := (false,true,true)
def ac : Mask := (true,false,true)
def free : Mask := (false,false,false)
def masks : List Mask :=
  [free,a,(false,true,false),(false,false,true),(true,true,false),ac,bc,(true,true,true)]
theorem exhaustive : ∀ m : Mask, m ∈ masks := by decide
def size (m : Mask) := m.1.toNat + m.2.1.toNat + m.2.2.toNat
def price (m : Mask) := 4*m.1.toNat + m.2.1.toNat + m.2.2.toNat
def subset (x y : Mask) :=
  (!x.1 || y.1) && (!x.2.1 || y.2.1) && (!x.2.2 || y.2.2)
def source (m : Mask) := (m.1 || m.2.1) && m.2.2
theorem sourceMin :
    (∀ m : Mask, source m = true → 2 ≤ size m) ∧
    (∀ m : Mask, (source m = true ∧ size m = 2) ↔ m = ac ∨ m = bc) ∧
    (∀ m : Mask, source m = true → m.2.2 = true) ∧
    best source size masks = some ac ∧ best source size masks.reverse = some bc := by
  decide
def clean (m : Mask) := (m.1 || m.2.1) && (m.1 || m.2.2)
def protectA (m : Mask) := clean m && !m.1
def protectAB (m : Mask) := clean m && !m.1 && !m.2.1
def alternative (m : Mask) := clean m && (!m.1 || !m.2.1)
theorem tradeoff :
    (∀ m : Mask, clean m = true → subset a m = true ∨ subset bc m = true) ∧
    (∀ m : Mask, clean m = true → subset m bc = true → m = bc) ∧
    (∀ m : Mask, clean m = true → size m ≤ 1 → m = a) ∧
    (∀ m : Mask, clean m = true → price m ≤ 2 → m = bc) ∧
    (∀ m : Mask, protectA m = true ↔ m = bc) ∧
    best clean size masks = some a ∧ best clean price masks = some bc ∧
    best protectA size masks = some bc ∧ best protectAB size masks = none ∧
    best alternative size masks = some a := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem impossible : ∀ m, protectAB m ≠ true :=
  refused (price := size) exhaustive (by decide)
inductive Atom where | A | B | C | X
open Atom
def sys : Rules Atom Bool where
  arity _ := 2
  premise r i := if i.val = 0 then A else if r then C else B
  output _ := X
def stock (m : Mask) (on : Bool → Bool) : Sum Atom Bool → Prop
  | .inl A => m.1 = false
  | .inl B => m.2.1 = false
  | .inl C => m.2.2 = false
  | .inl X => False
  | .inr r => on r = true
def blocked (m : Mask) (on : Bool → Bool) :=
  (!on false || m.1 || m.2.1) && (!on true || m.1 || m.2.2)
theorem exact (m : Mask) (on : Bool → Bool) :
    (¬ Cl sys (stock m on) X) ↔ blocked m on = true := by
  have hit : ∀ r, on r = true → m.1 = false →
      (if r then m.2.2 else m.2.1) = false → Cl sys (stock m on) X := by
    intro r hr ha h
    apply Cl.fire r hr
    intro i
    apply Cl.base
    change Fin 2 at i
    by_cases e : i.val = 0
    · simpa [sys,e,stock] using ha
    · cases r <;> simpa [sys,e,stock] using h
  constructor
  · intro no
    have l := fun ha hb hc => no (hit false ha hb hc)
    have r := fun ha hb hc => no (hit true ha hb hc)
    have test : ∀ u v w : Bool, (u = true → v = false → w = false → False) →
        (!u || v || w) = true := by decide
    exact Bool.and_eq_true _ _ |>.mpr ⟨test _ _ _ l, test _ _ _ r⟩
  · intro ok h
    have model : Model sys (stock m on) (fun y => stock m on (.inl y)) := by
      refine ⟨fun _ => id,?_⟩
      intro r hr hp
      have ha : m.1 = false := hp ⟨0,by change 0 < 2; decide⟩
      have hs := hp ⟨1,by change 1 < 2; decide⟩
      change on r = true at hr
      cases r
      · change m.2.1 = false at hs
        simp [blocked,hr,ha,hs] at ok
      · change m.2.2 = false at hs
        simp [blocked,hr,ha,hs] at ok
    exact least model h
theorem link (m : Mask) :
    (¬ Cl sys (stock m (fun _ => true)) X) ↔ clean m = true :=
  exact m _
theorem ruleOnly :
    (¬ Cl sys (stock free (fun _ => false)) X) ∧
    (¬ Cl sys (stock (false,false,true) (fun r => r)) X) :=
  ⟨(exact _ _).mpr (by decide),(exact _ _).mpr (by decide)⟩
end Erasure.Prices
