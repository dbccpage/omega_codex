import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration

variable {G B : Type} [Group G]

def conjugate (x : G) (H : Subgroup G) : Subgroup G := H.comap (MulAut.conj x⁻¹).toMonoidHom

@[simp] theorem mem_conjugate {x y : G} {H : Subgroup G} : y ∈ conjugate x H ↔ x⁻¹ * y * x ∈ H := by
  simp [conjugate]

def conjugates (D : Subgroup G) (I : B → Subgroup G) : Set G :=
  {x | ∃ b, ∃ d ∈ D, x ∈ conjugate d (I b)}

def cusps (U D : Subgroup G) (I : B → Subgroup G) : Set (B × Set G) :=
  {c | ∃ d ∈ D, c.2 = DoubleCoset.doubleCoset d U (I c.1)}

def fixedCosets (U P H : Subgroup G) (g : G) : ℕ :=
  {s : Set G | ∃ x ∈ P, s = DoubleCoset.doubleCoset x U H ∧ g * x ∈ s}.ncard

variable [TopologicalSpace G]

structure IsOpenIn (U D : Subgroup G) : Prop where
  le : U ≤ D
  isOpen : IsOpen (U.subgroupOf D : Set D)

def IsPrimeTo (q : ℕ) (P : Subgroup G) : Prop := ∀ U, IsOpenIn U P → ¬ q ∣ U.relIndex P

def homs (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (U : Subgroup G)
    (S : Set G) : Submodule A (G → A) where
  carrier := {f | ContinuousOn f U ∧ (∀ x ∈ U, ∀ y ∈ U, f (x * y) = f x + f y) ∧
    (∀ x ∉ U, f x = 0) ∧ ∀ x ∈ S, f x = 0}
  zero_mem' := ⟨continuousOn_const, by simp, by simp, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,
    fun x hx y hy => by simp [hf.2.1 x hx y hy, hg.2.1 x hx y hy, add_add_add_comm],
    fun x h => by simp [hf.2.2.1 x h, hg.2.2.1 x h], fun x h => by simp [hf.2.2.2 x h, hg.2.2.2 x h]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, fun x hx y hy => by simp [hf.2.1 x hx y hy, mul_add],
    fun x h => by simp [hf.2.2.1 x h], fun x h => by simp [hf.2.2.2 x h]⟩

def squares [IsTopologicalGroup G] (U : Subgroup G) : Subgroup G :=
  (Subgroup.closure ((· ^ 2) '' (U : Set G))).topologicalClosure

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
