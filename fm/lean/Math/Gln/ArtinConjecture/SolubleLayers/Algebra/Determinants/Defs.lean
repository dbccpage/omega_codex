import Mathlib

namespace ArtinSoluble

open Polynomial

@[ext] structure Det (G : Type) [Group G] (n : Type) [Fintype n] [DecidableEq n] (A : Type) [CommRing A] where
  poly : G → A[X]
  exists_rep : ∃ (A₀ B : Type) (_ : CommRing A₀) (_ : CommRing B) (i : A₀ →+* B) (f : A₀ →+* A)
    (r : G →* Matrix n n B) (P : G → A₀[X]),
    Function.Injective i ∧ (∀ g, (P g).map i = (r g).charpolyRev) ∧ ∀ g, (P g).map f = poly g

namespace Det

variable {G H : Type} [Group G] [Group H] {n : Type} [Fintype n] [DecidableEq n] {A B : Type} [CommRing A] [CommRing B]

@[simps] noncomputable def of (r : G →* Matrix n n A) : Det G n A where
  poly g := (r g).charpolyRev
  exists_rep := ⟨A, A, _, _, .id A, .id A, r, fun g => (r g).charpolyRev, Function.injective_id, by simp, by simp⟩

@[simps] noncomputable def map (ρ : Det G n A) (φ : A →+* B) : Det G n B where
  poly g := (ρ.poly g).map φ
  exists_rep := by
    obtain ⟨A₀, C, _, _, i, f, r, P, h1, h2, h3⟩ := ρ.exists_rep
    exact ⟨A₀, C, _, _, i, φ.comp f, r, P, h1, h2, fun g => by rw [← h3, map_map]⟩

@[simps] def comp (ρ : Det G n A) (φ : H →* G) : Det H n A where
  poly g := ρ.poly (φ g)
  exists_rep := by
    obtain ⟨A₀, C, _, _, i, f, r, P, h1, h2, h3⟩ := ρ.exists_rep
    exact ⟨A₀, C, _, _, i, f, r.comp φ, P ∘ φ, h1, fun _ => h2 _, fun _ => h3 _⟩

@[simps] def dual (ρ : Det G n A) : Det G n A where
  poly g := ρ.poly g⁻¹
  exists_rep := by
    obtain ⟨A₀, C, _, _, i, f, r, P, h1, h2, h3⟩ := ρ.exists_rep
    refine ⟨A₀, C, _, _, i, f, ⟨⟨fun g => (r g⁻¹).transpose, by simp⟩, by simp⟩, fun g => P g⁻¹, h1,
      fun g => (h2 _).trans ?_, fun _ => h3 _⟩
    rw [Matrix.charpolyRev, ← Matrix.det_transpose]
    simp [Matrix.charpolyRev, Matrix.transpose_map]

def trace (ρ : Det G n A) (g : G) : A := -(ρ.poly g).coeff 1

def det (ρ : Det G n A) (g : G) : A := (-1) ^ Fintype.card n * (ρ.poly g).coeff (Fintype.card n)

def gram (ρ : Det G n A) (e : n × n → G) : Matrix (n × n) (n × n) A := .of fun i k => ρ.trace (e i * e k)

def IrreducibleAt (ρ : Det G n A) (G₀ : Subgroup G) (𝔭 : Ideal A) : Prop :=
  ∃ e : n × n → G, (∀ i, e i ∈ G₀) ∧ (ρ.gram e).det ∉ 𝔭

def Faithful (ρ : Det G n A) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (r : G →* Matrix n n B), Function.Injective i ∧ ρ.map i = of r

def Irreducible (ρ : Det G n A) : Prop := ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → ρ.IrreducibleAt ⊤ 𝔪

end Det

end ArtinSoluble
