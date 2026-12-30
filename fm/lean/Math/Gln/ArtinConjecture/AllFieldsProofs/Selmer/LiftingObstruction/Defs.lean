import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

def chartLin (A : Mat n R) (ηv : Fin (n + 1) → R) (δη : Fin (n + 1) → R) (δA : Mat n R) : Mat n R :=
  ∑ a : Fin (n + 1), δη a • (A - 1) ^ a.1 +
    ∑ a : Fin (n + 1), ηv a • ∑ i ∈ Finset.range a.1, (A - 1) ^ i * δA * (A - 1) ^ (a.1 - 1 - i)

def UnrOff {X : Type} (S : F.Lev) (k : F.G → X) : Prop := ∀ a, ∀ u ∈ inertiaOff F.G S.set, k (a * u) = k a

structure Base (F : Fld E₁) (n : ℕ) (R : Type) where
  ρ : F.G → Mat n R
  jb : WildPrime F → Mat n R
  cb : Cmp F n R
  ηb : TamePrime F → Fin (n + 1) → R

def Base.of (P : Sol F n R) : Base F n R := ⟨P.x, P.j, P.c, P.η⟩

variable (S : F.Lev) (b : Base F n R)

structure IsLiftObstruction (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) : Prop where
  cont : IsCont R fun gh : F.G × F.G => f gh.1 gh.2
  contW : ∀ v : WildPrime F, IsCont R fun g : Dec v.1 => w v ↑g
  unrL : ∀ h, UnrOff S fun g => f g h
  unrR : ∀ g, UnrOff S (f g)
  mul : ∀ g h l, f (g * h) l + f g h * b.ρ l = b.ρ g * f h l + f g (h * l)
  frame : ∀ (v : WildPrime F) (g h : Dec v.1), w v (↑g * ↑h) = b.ρ ↑g * w v ↑h + w v ↑g * b.cb v h - f ↑g ↑h * b.jb v
  tame : ∀ v : TamePrime F, v.1 ∈ S.primes → ∃ (m : F.G → Mat n R) (δη : Fin (n + 1) → R),
    IsCont R (fun g : Dec v.1 => m ↑g) ∧
    (∀ g h : Dec v.1, f ↑g ↑h = m (↑g * ↑h) - b.ρ ↑g * m ↑h - m ↑g * b.ρ ↑h) ∧
    e v + m (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (m (frob v.1)) = 0

def Killed (a : R) (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) : Prop :=
  ∃ k : F.G → Mat n R, IsCont R k ∧ UnrOff S k ∧
    (∀ g h, a • f g h = k (g * h) - b.ρ g * k h - k g * b.ρ h) ∧
    (∀ v : WildPrime F, ∃ m : Mat n R, ∀ g : Dec v.1, a • w v ↑g = -(k ↑g * b.jb v + b.ρ ↑g * m - m * b.cb v g)) ∧
    ∀ v : TamePrime F, v.1 ∈ S.primes → ∃ δη : Fin (n + 1) → R,
      a • e v + k (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (k (frob v.1)) = 0


def Base.map {R' : Type} [CommRing R'] (b : Base F n R) (φ : R →+* R') : Base F n R' :=
  ⟨fun g => (b.ρ g).map φ, fun v => (b.jb v).map φ, fun v g => (b.cb v g).map φ, fun v i => φ (b.ηb v i)⟩

def IsScal (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) : Prop :=
  ∃ (s : F.G → F.G → R) (σ : WildPrime F → F.G → R) (ε : TamePrime F → R),
    (∀ g h, f g h = s g h • b.ρ (g * h)) ∧ (∀ v g, w v g = σ v g • (b.ρ g * b.jb v)) ∧ ∀ v, e v = ε v • b.ρ (tau v.1)

def DualSelmerCondition (S₀ : F.Lev) (u : R) : Prop :=
  ∀ z : F.G → Mat n R →+ ZMod p,
    (∀ g h M, z (g * h) M = z g M + z h (b.ρ (g⁻¹) * M * b.ρ g)) →
    (∀ M, ∃ U : Set F.G, IsOpen U ∧ (1 : F.G) ∈ U ∧ ∀ g h, h ∈ U → z (g * h) M = z g M) →
    (∀ g (r : R), z g (r • 1) = 0) →
    (∀ g ∈ inertiaOff F.G S₀.set, z g = 0) →
    (∀ v : TamePrime F, v.1 ∈ S.primes → v.1 ∉ S₀.primes → ∀ r : R, z (frob v.1) (r • b.ρ (frob v.1)) = 0) →
    ∃ Z : Mat n R →+ ZMod p, ∀ g M, z g (u • M) = Z M - Z (b.ρ (g⁻¹) * M * b.ρ g)

end ArtinAllFieldsProofs.SquareZeroLiftDefects
