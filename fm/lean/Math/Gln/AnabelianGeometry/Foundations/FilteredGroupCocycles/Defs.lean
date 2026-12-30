import Mathlib

universe u v' w'

namespace PadicSections

abbrev W (p : ℕ) := ZMod p × ZMod p

structure LinData (p : ℕ) (L : Type u) [AddCommGroup L] [Module (ZMod p) L] where
  pr : ℕ → L →ₗ[ZMod p] L
  Lie : Submodule (ZMod p) L
  ι : W p →ₗ[ZMod p] L
  ad : W p →ₗ[ZMod p] L →ₗ[ZMod p] L
  projProj : ∀ m n f, pr m (pr n f) = if m = n then pr n f else 0
  ext : ∀ n f, (∀ i, n < i → pr i f = 0) → f = ∑ i ∈ Finset.range (n + 1), pr i f
  bdd : ∀ f, ∃ n, ∀ i, n < i → pr i f = 0
  proj_mem₂ : ∀ n, ∀ f ∈ Lie, pr n f ∈ Lie
  projZeroOfMemLie : ∀ f ∈ Lie, pr 0 f = 0
  ι_mem : ∀ x, ι x ∈ Lie
  ι_inj : Function.Injective ι
  ι_deg : ∀ x, pr 1 (ι x) = ι x
  ad_zero : ∀ x f, pr 0 (ad x f) = 0
  ad_deg : ∀ x n f, pr (n + 1) (ad x f) = ad x (pr n f)
  A0 : ∀ x, ad x (ι x) = 0
  A1 : ∀ x, x ≠ 0 → ∀ f ∈ Lie, ad x (pr 1 f) = 0 → ∃ t : ZMod p, pr 1 f = t • ι x
  A1' : ∀ x, x ≠ 0 → ∀ n, 2 ≤ n → ∀ f ∈ Lie, ad x (pr n f) = 0 → pr n f = 0
  A2 : ∀ x y : W p, x.1 * y.2 - x.2 * y.1 ≠ 0 → ∀ f ∈ Lie, ∀ f' ∈ Lie,
    ad x (pr 1 f) = ad y (pr 1 f') → ∃ z, pr 1 f = ι z
  A4 : ∀ n, 2 ≤ n → ∀ z : L,
    (∀ x : W p, x.1 + x.2 ≠ 0 → ∃ c ∈ Lie, z = ad x (pr n c)) → z = 0

def LinData.le {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (n : ℕ) (f : L) : Prop := ∀ i, n < i → Λ.pr i f = 0

structure Filt {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (F : Type v') [Group F] (w : ℕ) where
  S : ℕ → Subgroup F
  σ : ℕ → F → L
  top : S w = ⊤
  anti : Antitone S
  comm : ∀ a b, ⁅S a, S b⁆ ≤ S (a + b)
  σ_mul : ∀ m, ∀ f ∈ S m, ∀ f' ∈ S m, σ m (f * f') = σ m f + σ m f'
  σ_ker : ∀ m, ∀ f ∈ S m, σ m f = 0 ↔ f ∈ S (m + 1)
  σ_mem : ∀ m, ∀ f ∈ S m, σ m f ∈ Λ.Lie
  σ_bdd : ∀ m, ∃ n, ∀ f ∈ S m, Λ.le n (σ m f)
  σ_plane : ∀ x, ∃ f, σ w f = Λ.ι x
  σ_pow : ∀ m, ∀ f ∈ S m, σ (m + 1) (f ^ p) = σ m f

section Cocycle
variable {F : Type v'} [Group F] {G : Type w'} [Group G]

def dev (α : G →* MulAut F) (g : G) (f : F) : F := f⁻¹ * α g f

def IsCocycle (α : G →* MulAut F) (c : G → F) : Prop :=
  ∀ g h, c (g * h) = c g * α g (c h)

def tw (α : G →* MulAut F) (c : G → F) (f : F) (g : G) : F := f⁻¹ * c g * α g f

def Contact (α : G →* MulAut F) (c : G → F) (g : G) : Prop := ∃ f, c g = dev α g f

def Small (α : G →* MulAut F) (c : G → F) (U : Subgroup F) (g : G) : Prop :=
  c g ∈ U ∧ ∀ f, dev α g f ∈ U

def Covers (α : G →* MulAut F) (c : G → F) (q : ℕ) (U : Subgroup F) : Prop :=
  ∀ H : Subgroup G, (∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ H) → (∀ g : G, g ^ q ∈ H) →
    (∀ g, Small α c U g → g ∈ H) → ∀ g, ∃ g', Contact α c g' ∧ g'⁻¹ * g ∈ H

end Cocycle

structure Shadow {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (G : Type w') [Group G] where
  u : G → W p
  a : G → ZMod p
  A : G → L →ₗ[ZMod p] L
  u_mul : ∀ g h, u (g * h) = u g + u h
  a_mul : ∀ g h, a (g * h) = a g + a h
  A_deg : ∀ g n f, Λ.pr n (A g f) = A g (Λ.pr n f)
  A_plane : ∀ g x, A g (Λ.ι x) = a g • Λ.ι x

namespace Shadow
variable {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L] {Λ : LinData p L}
  {G : Type w'} [Group G]

def d (s : Shadow Λ G) (g : G) (f : L) : L := s.A g f + Λ.ad (s.u g) f

def Test (s : Shadow Λ G) (g : G) : Prop := s.u g ≠ 0 ∧ s.a g ≠ 0

def Acts (s : Shadow Λ G) {F : Type v'} [Group F] {w : ℕ} (Φ : Filt Λ F w)
    (α : G →* MulAut F) (v : ℕ) : Prop :=
  ∀ g m, ∀ f ∈ Φ.S m, dev α g f ∈ Φ.S (m + v) ∧ Φ.σ (m + v) (dev α g f) = s.d g (Φ.σ m f)

end Shadow

structure Fine {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L] {Λ : LinData p L}
    {G : Type w'} [Group G] (s : Shadow Λ G) {F : Type v'} [Group F] {w : ℕ} (Φ : Filt Λ F w)
    (α : G →* MulAut F) (v r : ℕ) where
  b : G → ZMod p
  b_mul : ∀ g h, b (g * h) = b g + b h
  onto : ∀ u₀ a₀ b₀, ∃ g, s.u g = u₀ ∧ s.a g = a₀ ∧ b g = b₀
  ε : ℕ
  D : W p →ₗ[ZMod p] L
  ε_pos : 1 ≤ ε
  D_deg : ∀ x, Λ.pr ε (D x) = D x
  nd : ∃ x, x ≠ 0 ∧ ∀ (t : ZMod p), ∀ f ∈ Λ.Lie, D x ≠ t • Λ.ι x + Λ.ad x f
  e : G → F
  e_mem : ∀ g, e g ∈ Φ.S v ∧ Φ.σ v (e g) = Λ.ι (s.u g)
  e_mul : ∀ g h, (e g * e h)⁻¹ * e (g * h) ∈ Φ.S (v + r)
  fine : ∀ g, ∃ n : ℕ, (n : ZMod p) = s.a g ∧
    dev α g (e g) * (e g ^ (n * p ^ v))⁻¹ ∈ Φ.S (2 * v + r - 1) ∧
    Φ.σ (2 * v + r - 1) (dev α g (e g) * (e g ^ (n * p ^ v))⁻¹) = b g • D (s.u g)

def AddModSq (p : ℕ) (c : FreeAlgebra ℤ Bool) : Prop :=
  ∀ (R : Type) [Ring R], ((p : R) ^ 2 = 0) → ∀ s t : Bool → R, (∀ i j, Commute (s i) (t j)) →
    FreeAlgebra.lift ℤ (s + t) c = FreeAlgebra.lift ℤ s c + FreeAlgebra.lift ℤ t c

structure WordData (p : ℕ) (A : Type u) [Ring A] [Algebra (ZMod p) A] (X : Type) where
  l : X → A
  N : Set (List X)
  B : Module.Basis N (ZMod p) A
  B_apply : ∀ m : N, B m = (m.1.map l).prod
  x : Bool → X
  x_inj : Function.Injective x
  nil_mem : [] ∈ N
  cons_mem : ∀ i, ∀ m ∈ N, x i :: m ∈ N
  concat_mem : ∀ i, ∀ m ∈ N, m ++ [x i] ∈ N
  pr : ℕ → A →ₗ[ZMod p] A
  proj_basis₂ : ∀ n (m : N), pr n (B m) = if m.1.length = n then B m else 0
  Lie : Submodule (ZMod p) A
  proj_mem₂ : ∀ n, ∀ f ∈ Lie, pr n f ∈ Lie
  wordProjZeroOfMemLie : ∀ f ∈ Lie, pr 0 f = 0
  x_mem : ∀ i, l (x i) ∈ Lie
  lift : ∀ n, ∀ f ∈ Lie, pr n f = f →
    (∃ c : FreeAlgebra ℤ Bool, f = FreeAlgebra.lift ℤ (fun i => l (x i)) c) →
    ∃ c : FreeAlgebra ℤ Bool, AddModSq p c ∧ f = FreeAlgebra.lift ℤ (fun i => l (x i)) c

end PadicSections
