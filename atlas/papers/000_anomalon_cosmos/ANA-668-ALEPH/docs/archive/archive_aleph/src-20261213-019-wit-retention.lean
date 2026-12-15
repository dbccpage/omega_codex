import WolandErasure.Support
namespace Erasure
variable {X R : Type} {F : Rules X R} {A D B C : Sum X R → Prop} {N K : X → Prop}
structure Feasible (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop)
    (B : Sum X R → Prop) : Prop where
  required : Sub D B
  old : Sub B A
  fixed : ∀ r, A (.inr r) → B (.inr r)
  safe : Safe (Cl F B) N
  positive : Sub K (Cl F B)
def Maximal (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop)
    (B : Sum X R → Prop) :=
  Feasible F A D N K B ∧
  ∀ C, Feasible F A D N K C → Sub B C → Sub C B
def saturate (F : Rules X R) (A B : Sum X R → Prop) : Sum X R → Prop
  | .inl x => A (.inl x) ∧ Cl F B x
  | .inr r => A (.inr r)
theorem restoration (h : Feasible F A D N K B) :
    Sub B (saturate F A B) ∧ Sub (Cl F (saturate F A B)) (Cl F B) ∧
    Feasible F A D N K (saturate F A B) := by
  have add : Sub B (saturate F A B) := by
    rintro (x|r) hz
    · exact ⟨h.old _ hz,Cl.base x hz⟩
    · exact h.old _ hz
  have back : Sub (Cl F (saturate F A B)) (Cl F B) :=
    fun _ p => least (A := saturate F A B) ⟨fun _ hz => hz.2,fun r hr => Cl.fire r (h.fixed r hr)⟩ p
  refine ⟨add,back,⟨fun z d => add z (h.required z d),?_,fun _ => id,
    fun x n p => h.safe x n (back x p),fun x k => mono add x (h.positive x k)⟩⟩
  rintro (x|r) h'
  · exact h'.1
  · exact h'
theorem retainedExactly (h : Maximal F A D N K B) (x : X) :
    B (.inl x) ↔ A (.inl x) ∧ Cl F B x := by
  obtain ⟨add,_,feas⟩ := restoration h.1
  exact ⟨add _,h.2 _ feas add (.inl x)⟩
theorem uniqueFromClosure (h : Maximal F A D N K B) (k : Maximal F A D N K C) :
    (∀ x, Cl F B x ↔ Cl F C x) ↔ (∀ z, B z ↔ C z) := by
  constructor
  · intro eq z
    cases z with
    | inl x => rw [retainedExactly h,retainedExactly k,eq x]
    | inr r => exact ⟨fun b => k.1.fixed r (h.1.old _ b),fun c => h.1.fixed r (k.1.old _ c)⟩
  · intro eq x
    exact ⟨mono (fun z => (eq z).mp) x,mono (fun z => (eq z).mpr) x⟩
def possible (F : Rules X R) (A D : Sum X R → Prop) (N K : X → Prop) (z : Sum X R) :=
  ∃ B, Feasible F A D N K B ∧ B z
theorem greatestTest (h : Feasible F A D N K B) :
    (∃ G, Feasible F A D N K G ∧ ∀ C, Feasible F A D N K C → Sub C G) ↔
    Safe (Cl F (possible F A D N K)) N := by
  constructor
  · rintro ⟨G,hg,top⟩
    have inc : Sub (possible F A D N K) G := by
      rintro z ⟨C,hc,c⟩
      exact top C hc z c
    exact fun y n cy => hg.safe y n (mono inc y cy)
  · intro safe
    have inc : ∀ C, Feasible F A D N K C → Sub C (possible F A D N K) :=
      fun C hc _ c => ⟨C,hc,c⟩
    refine ⟨_,⟨fun z hz => inc B h z (h.required z hz),?_,
      fun r hr => inc B h _ (h.fixed r hr),safe,
      fun x k => mono (inc B h) x (h.positive x k)⟩,inc⟩
    rintro z ⟨_,hc,c⟩
    exact hc.old z c
end Erasure
