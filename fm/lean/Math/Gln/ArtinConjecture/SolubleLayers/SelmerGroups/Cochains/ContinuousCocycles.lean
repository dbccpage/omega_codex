import Mathlib

open Topology

namespace ArtinSoluble

section Cont

variable (A : Type) [CommRing A] {T T' X Y : Type} [TopologicalSpace T] [TopologicalSpace T']
  [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

def IsCont (h : T → X) : Prop :=
  ∃ N : Submodule A X, N.FG ∧ (∀ t, h t ∈ N) ∧ ∀ (n : ℕ) (t : T), ∀ᶠ t' in 𝓝 t, h t' - h t ∈ Ring.jacobson A ^ n • N

variable {A} {h h' : T → X}

theorem IsCont.const (x : X) : IsCont A fun _ : T => x :=
  ⟨A ∙ x, Submodule.fg_span_singleton x, fun _ => Submodule.mem_span_singleton_self x, by simp⟩

theorem IsCont.add (a : IsCont A h) (b : IsCont A h') : IsCont A fun t => h t + h' t := by
  obtain ⟨N, f, m, c⟩ := a
  obtain ⟨N', f', m', c'⟩ := b
  refine ⟨N ⊔ N', f.sup f', fun t => Submodule.add_mem_sup (m t) (m' t), fun n t => ?_⟩
  filter_upwards [c n t, c' n t] with s a b
  rw [add_sub_add_comm, Submodule.smul_sup]
  exact Submodule.add_mem_sup a b

theorem IsCont.map (a : IsCont A h) (f : X →ₗ[A] Y) : IsCont A fun t => f (h t) := by
  obtain ⟨N, g, m, c⟩ := a
  refine ⟨N.map f, g.map f, fun t => Submodule.mem_map_of_mem (m t), fun n t => ?_⟩
  filter_upwards [c n t] with s a
  rw [← map_sub, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem a

theorem IsCont.const_smul {R : Type} [Monoid R] [DistribMulAction R X] [SMulCommClass A R X] (a : IsCont A h) (r : R) :
    IsCont A fun t => r • h t := a.map (r • LinearMap.id : X →ₗ[A] X)

theorem IsCont.comp (a : IsCont A h) {f : T' → T} (hf : Continuous f) : IsCont A fun t => h (f t) := by
  obtain ⟨N, g, m, c⟩ := a
  exact ⟨N, g, fun t => m _, fun n t => (hf.tendsto t).eventually (c n (f t))⟩

end Cont

variable (A : Type) [CommRing A] {R G X Ω : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [AddCommGroup X] [Module R X] [Module A X] [MulAction G Ω] (π : Representation R G X)

def cobd : X →ₗ[R] G → X := LinearMap.pi fun g => π g - 1

omit [TopologicalSpace G] in
@[simp] theorem cobd_apply (x : X) (g : G) : cobd π x g = π g x - x := rfl

structure IsContCocycle (J : Set G) (h : G → X) : Prop where
  mul : ∀ g g', h (g * g') = h g + π g (h g')
  cont : IsCont A h
  unr : ∀ g ∈ J, h g = 0

structure IsSymbol (J : Set G) (Z : Set Ω) (b : Ω × Ω → X) : Prop where
  zero : ∀ z z', ¬ (z ∈ Z ∧ z' ∈ Z) → b (z, z') = 0
  add : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ z'' ∈ Z, b (z, z') + b (z', z'') = b (z, z'')
  equiv : ∀ (g : G) z z', b (g • z, g • z') = π g (b (z, z'))
  unr : ∀ z ∈ Z, ∀ g ∈ J, b (z, g • z) = 0
  cont : ∀ z ∈ Z, IsCont A fun g : G => b (z, g • z)

variable [SMulCommClass A R X]

def contCocycles (J : Set G) : Submodule R (G → X) where
  carrier := {h | IsContCocycle A π J h}
  zero_mem' := ⟨by simp, .const 0, by simp⟩
  add_mem' a b := ⟨fun g g' => by simp only [Pi.add_apply, a.mul, b.mul, map_add]; abel, a.cont.add b.cont,
    fun g hg => by simp [a.unr g hg, b.unr g hg]⟩
  smul_mem' r _ a := ⟨fun g g' => by simp [a.mul], a.cont.const_smul r, fun g hg => by simp [a.unr g hg]⟩

def symbols (J : Set G) (Z : Set Ω) : Submodule R (Ω × Ω → X) where
  carrier := {b | IsSymbol A π J Z b}
  zero_mem' := ⟨by simp, by simp, by simp, by simp, fun _ _ => .const 0⟩
  add_mem' a b := ⟨fun z z' h => by simp [a.zero z z' h, b.zero z z' h],
    fun z h z' h' z'' h'' => by
      simp only [Pi.add_apply, ← a.add z h z' h' z'' h'', ← b.add z h z' h' z'' h'']; abel,
    fun g z z' => by simp [a.equiv, b.equiv], fun z h g hg => by simp [a.unr z h g hg, b.unr z h g hg],
    fun z h => (a.cont z h).add (b.cont z h)⟩
  smul_mem' r _ a := ⟨fun z z' h => by simp [a.zero z z' h],
    fun z h z' h' z'' h'' => by simp [← a.add z h z' h' z'' h''],
    fun g z z' => by simp [a.equiv], fun z h g hg => by simp [a.unr z h g hg], fun z h => (a.cont z h).const_smul r⟩

def trivialOn (Z : Set Ω) : Submodule R (G → X) where
  carrier := {h | ∀ z ∈ Z, ∃ x, ∀ g : G, g • z = z → h g = π g x - x}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' a b z hz := by
    obtain ⟨x, hx⟩ := a z hz
    obtain ⟨y, hy⟩ := b z hz
    exact ⟨x + y, fun g hg => by simp only [Pi.add_apply, hx g hg, hy g hg, map_add]; abel⟩
  smul_mem' r _ a z hz := by
    obtain ⟨x, hx⟩ := a z hz
    exact ⟨r • x, fun g hg => by simp [hx g hg, smul_sub]⟩

def localInv (z : Ω) : Submodule R X where
  carrier := {x | ∀ g : G, g • z = z → π g x = x}
  zero_mem' := by simp
  add_mem' a b g hg := by simp [a g hg, b g hg]
  smul_mem' r _ a g hg := by simp [a g hg]

def classes (C : Submodule R (G → X)) : Submodule R ((G → X) ⧸ LinearMap.range (cobd π)) :=
  C.map (LinearMap.range (cobd π)).mkQ

variable {A π}

theorem mem_contCocycles {J : Set G} {h : G → X} : h ∈ contCocycles A π J ↔ IsContCocycle A π J h := Iff.rfl

theorem mem_symbols {J : Set G} {Z : Set Ω} {b : Ω × Ω → X} : b ∈ symbols A π J Z ↔ IsSymbol A π J Z b := Iff.rfl

omit [TopologicalSpace G] in
theorem mem_trivialOn {Z : Set Ω} {h : G → X} :
    h ∈ trivialOn π Z ↔ ∀ z ∈ Z, ∃ x, ∀ g : G, g • z = z → h g = π g x - x := Iff.rfl

omit [TopologicalSpace G] in
theorem mem_localInv {z : Ω} {x : X} : x ∈ localInv π z ↔ ∀ g : G, g • z = z → π g x = x := Iff.rfl

end ArtinSoluble
