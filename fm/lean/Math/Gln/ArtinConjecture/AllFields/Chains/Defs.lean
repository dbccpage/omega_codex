import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open scoped Classical
namespace ArtinAllFields.Ch
export ArtinSoluble.Z.K (cob)

class DifferentialGrading (M : Type) [AddCommGroup M] where
  d : M →+ M
  X : ℤ → AddSubgroup M

export DifferentialGrading (d)

section
variable (R M : Type) {N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

structure IsDifferentialGraded : Prop where
  d_smul : ∀ (r : R) (x : M), d (r • x) = r • d x
  smul_mem : ∀ (r : R) {n} {x : M}, x ∈ DifferentialGrading.X n → r • x ∈ DifferentialGrading.X n
  dd : ∀ x : M, d (d x) = 0
  d_mem : ∀ {n} {x : M}, x ∈ DifferentialGrading.X n → d x ∈ DifferentialGrading.X (n - 1)
  internal : DirectSum.IsInternal (DifferentialGrading.X (M := M))
  neg : ∀ n < 0, DifferentialGrading.X (M := M) n = ⊥

def ExactAt (n : ℤ) : Prop := ∀ x : M, x ∈ DifferentialGrading.X n → d x = 0 → ∃ y, d y = x

variable {M}

def Deg (e : ℤ) (f : M → N) : Prop := ∀ ⦃n x⦄, x ∈ DifferentialGrading.X n → f x ∈ DifferentialGrading.X (n + e)

structure IsHom (e : ℤ) (f : M → N) : Prop where
  deg : Deg e f
  comm : ∀ x, d (f x) = f (d x)

def Htpy (e : ℤ) (f g : M → N) : Prop := ∃ h : M →ₗ[R] N, Deg (e + 1) h ∧ ∀ x, f x - g x = d (h x) + h (d x)

structure IsQuasiIsomorphism (f : M → N) : Prop where
  inj : ∀ x y, d x = 0 → d y = f x → ∃ z, d z = x
  surj : ∀ y, d y = 0 → ∃ x z, d x = 0 ∧ f x = y + d z

structure IsEquiv (e : ℤ) (f : M → N) : Prop extends IsHom e f where
  inv : ∃ g : N →ₗ[R] M, IsHom (-e) g ∧ Htpy R 0 (g ∘ f) id ∧ Htpy R 0 (f ∘ g) id

end

structure Sys (R Γ I A : Type) [CommRing R] [AddCommGroup A] [Module R A] where
  act : Γ → I → I
  ρ : Γ → A → A
  sub : List I → Submodule R A
  null : List I → Submodule R A

variable {R Γ Γ' I J A B M : Type} [CommRing R] [AddCommGroup M]

def cup (g : ℕ) (η : List I → B → M) (c : List I → A → B) (s : List I) (a : A) : M :=
  η (s.take (s.length - g)) (c (s.drop (s.length - (g + 1))) a)

def ez (c : List (I × J) → M) : List I → List J → M
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: s, y :: t => (if s.isEmpty ∧ t.isEmpty then c [(x, y)] else 0) + ez (fun r => c ((x, y) :: r)) s (y :: t) +
      (-1 : ℤ) ^ s.length • ez (fun r => c ((x, y) :: r)) (x :: s) t
termination_by s t => s.length + t.length

def Normal (c : List I → M) : Prop := ∀ s x t, c (s ++ x :: x :: t) = 0

variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module R M]

structure LinOn (S : Submodule R A) (f : A → M) : Prop where
  add : ∀ a ∈ S, ∀ b ∈ S, f (a + b) = f a + f b
  smul : ∀ r : R, ∀ a ∈ S, f (r • a) = r • f a

namespace Sys
variable (Φ : Sys R Γ I A) (Ψ : Sys R Γ' J B)

structure Valid [Group Γ] : Prop where
  act_one : ∀ i, Φ.act 1 i = i
  act_mul : ∀ γ γ' i, Φ.act (γ * γ') i = Φ.act γ (Φ.act γ' i)
  free : ∀ γ i, Φ.act γ i = i → γ = 1
  lin : ∀ γ, IsLinearMap R (Φ.ρ γ)
  ρ_one : ∀ a, Φ.ρ 1 a = a
  ρ_mul : ∀ γ γ' a, Φ.ρ (γ * γ') a = Φ.ρ γ (Φ.ρ γ' a)
  sub_anti : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → Φ.sub s ≤ Φ.sub t
  null_anti : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → Φ.null s ≤ Φ.null t
  sub_act : ∀ γ s, ∀ a ∈ Φ.sub s, Φ.ρ γ a ∈ Φ.sub (s.map (Φ.act γ))
  null_act : ∀ γ s, ∀ a ∈ Φ.null s, Φ.ρ γ a ∈ Φ.null (s.map (Φ.act γ))

structure IsCo (η : List I → A → M) : Prop where
  nil : ∀ a, η [] a = 0
  lin : ∀ s, LinOn (Φ.sub s) (η s)
  null : ∀ s, ∀ a ∈ Φ.sub s, a ∈ Φ.null s → η s a = 0
  inv : ∀ γ s, ∀ a ∈ Φ.sub s, Φ.ρ γ a ∈ Φ.sub (s.map (Φ.act γ)) → η (s.map (Φ.act γ)) (Φ.ρ γ a) = η s a

inductive Rel : (List I × A →₀ R) → Prop
  | zero (s a) : s = [] ∨ a ∉ Φ.sub s ∨ a ∈ Φ.null s → Rel (.single (s, a) 1)
  | add (s a b) : a ∈ Φ.sub s → b ∈ Φ.sub s → Rel (.single (s, a + b) 1 - (.single (s, a) 1 + .single (s, b) 1))
  | smul (s a) (r : R) : a ∈ Φ.sub s → Rel (.single (s, r • a) 1 - r • .single (s, a) 1)
  | inv (γ s a) : a ∈ Φ.sub s → Φ.ρ γ a ∈ Φ.sub (s.map (Φ.act γ)) → Rel (.single (s.map (Φ.act γ), Φ.ρ γ a) 1 - .single (s, a) 1)

def Ch : Type := (List I × A →₀ R) ⧸ Submodule.span R {z | Φ.Rel z}

instance : AddCommGroup Φ.Ch := inferInstanceAs (AddCommGroup (_ ⧸ Submodule.span R {z | Φ.Rel z}))
instance : Module R Φ.Ch := inferInstanceAs (Module R (_ ⧸ Submodule.span R {z | Φ.Rel z}))

def of (s : List I) (a : A) : Φ.Ch := Submodule.Quotient.mk (.single (s, a) 1)

def desc (η : List I → A → M) : Φ.Ch →ₗ[R] M :=
  if h : ∃ f : Φ.Ch →ₗ[R] M, ∀ s, ∀ a ∈ Φ.sub s, f (Φ.of s a) = η s a then h.choose else 0

instance : DifferentialGrading Φ.Ch where
  d := (Φ.desc fun s a => cob (Φ.of · a) s).toAddMonoidHom
  X n := .closure {x | ∃ s, ∃ a ∈ Φ.sub s, (s.length : ℤ) = n + 1 ∧ Φ.of s a = x}

abbrev Stalk (s : List I) : Type := Φ.sub s ⧸ (Φ.null s).comap (Φ.sub s).subtype

@[simps] def res (ι : Γ' → Γ) : Sys R Γ' I A := ⟨fun γ => Φ.act (ι γ), fun γ => Φ.ρ (ι γ), Φ.sub, Φ.null⟩

@[simps] def const (S Z : Submodule R A) : Sys R Γ I A := ⟨Φ.act, Φ.ρ, fun _ => S, fun _ => Z⟩

structure IsMap (q : Γ → Γ') (π : I → J) (f : A → B) : Prop where
  act : ∀ γ i, π (Φ.act γ i) = Ψ.act (q γ) (π i)
  lin : ∀ s, s ≠ [] → LinOn (Φ.sub s) f
  eqv : ∀ γ s, s ≠ [] → ∀ a ∈ Φ.sub s, f (Φ.ρ γ a) = Ψ.ρ (q γ) (f a)
  sub : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f a ∈ Ψ.sub (s.map π)
  null : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, a ∈ Φ.null s → f a ∈ Ψ.null (s.map π)

def map (π : I → J) (f : A → B) : Φ.Ch →ₗ[R] Ψ.Ch := Φ.desc fun s a => Ψ.of (s.map π) (f a)

def deck (ι : Γ' → Γ) (γ : Γ) : (Φ.res ι).Ch →ₗ[R] (Φ.res ι).Ch := map _ _ (Φ.act γ) (Φ.ρ γ)

structure IsCap (q : Γ → Γ') (π : I → J) (g : ℕ) (c : List I → A → B) : Prop where
  act : ∀ γ i, π (Φ.act γ i) = Ψ.act (q γ) (π i)
  lin : ∀ t, t.length = g + 1 → LinOn (Φ.sub t) (c t)
  eqv : ∀ γ t, t.length = g + 1 → ∀ a ∈ Φ.sub t, c (t.map (Φ.act γ)) (Φ.ρ γ a) = Ψ.ρ (q γ) (c t a)
  sub : ∀ s, ∀ t ⊆ s, t.length = g + 1 → ∀ a ∈ Φ.sub s, c t a ∈ Ψ.sub (s.map π)
  null : ∀ s, ∀ t ⊆ s, t.length = g + 1 → ∀ a ∈ Φ.sub s, a ∈ Φ.null s → c t a ∈ Ψ.null (s.map π)

structure IsCocycle (q : Γ → Γ') (π : I → J) (g : ℕ) (c : List I → A → B) : Prop extends Φ.IsCap Ψ q π g c where
  closed : ∀ s, ∀ t ⊆ s, t.length = g + 2 → ∀ a ∈ Φ.sub s, cob (c · a) t ∈ Ψ.null (s.map π)

def cap (π : I → J) (g : ℕ) (c : List I → A → B) : Φ.Ch →ₗ[R] Ψ.Ch := Φ.desc (cup g (fun s => Ψ.of (s.map π)) c)

def chainsOnVertices (V : Set I) : Submodule R Φ.Ch := .span R {x | ∃ s a, (∀ i ∈ s, i ∈ V) ∧ Φ.of s a = x}

structure IsTrace (g : ℕ) (c : List I → A → M) (S : Submodule R M) : Prop extends Φ.IsCo c where
  deg : ∀ s, s.length ≠ g + 1 → ∀ a ∈ Φ.sub s, c s a = 0
  mem : ∀ s, ∀ a ∈ Φ.sub s, c s a ∈ S
  closed : ∀ s, ∀ a ∈ Φ.sub s, cob (c · a) s = 0
  inj : ∀ x : Φ.Ch, d x = 0 → Φ.desc c x = 0 → ∃ y, d y = x
  surj : ∀ m ∈ S, ∃ x : Φ.Ch, d x = 0 ∧ Φ.desc c x = m

end Sys

variable (R M) in
def vanish {Y : Type} (Z : Set Y) : Submodule R (Y → M) := .pi Z fun _ => ⊥

@[simp] theorem mem_vanish {Y : Type} {Z : Set Y} {f : Y → M} : f ∈ vanish R M Z ↔ ∀ y ∈ Z, f y = 0 := Iff.rfl

@[ext] structure Vx (G L : Type) [Preorder L] where
  g : G
  fl : Set L
  chain : IsChain (· ≤ ·) fl

variable {G G' L L' : Type} [Preorder L] [Preorder L']

@[simps] def Vx.map (f : G → G') (φ : L →o L') (v : Vx G L) : Vx G' L' :=
  ⟨f v.g, φ '' v.fl, by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -; exact (v.chain.total ha hb).imp (φ.mono ·) (φ.mono ·)⟩

@[simps] def Vx.plain (g : G) : Vx G L := ⟨g, ∅, .empty⟩

instance [One G] : Inhabited (Vx G L) := ⟨.plain 1⟩

def Shares (s : List (Vx G L)) (F : L) : Prop := ∀ v ∈ s, F ∈ v.fl

end ArtinAllFields.Ch
