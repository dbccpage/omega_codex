import Gln.AbelianVarieties.UniformBounds.Basic
import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Sizes
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityDescent

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open Matrix
open SiegelZilberPink (Pt Mat SymplecticIndex siegel cx Mark ComparableToWeights)
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open SiegelEffective (Big)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ProfiniteIntegerRing : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def pw (k R X : ℕ) : ℕ := (X + 2) ^ SiegelEffective.E k R

section
variable {ι κ : Type}
abbrev zc (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def rd (n : ℕ+) (u : Matrix κ ι ProfiniteIntegerRing) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem intCastMatrix_add (a b : Matrix κ ι ℤ) : zc R (a + b) = zc R a + zc R b := by ext; simp
theorem intCastMatrix_neg₃ (a : Matrix κ ι ℤ) : zc R (-a) = -zc R a := by ext; simp
theorem intCastMatrix_mul₃ {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : zc R (a * b) = zc R a * zc R b := by
  ext; simp [mul_apply]
end

structure Sys (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι ProfiniteIntegerRing

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : Sys Γ ι) (L' : Sys Γ κ)

def Sys.sum : Sys Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def Sys.pow (μ : Type) [Fintype μ] [DecidableEq μ] : Sys Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def Sys.comap (r : Γ' →* Γ) : Sys Γ' ι := ⟨L.j, L.ρ.comp r⟩
def Sys.bar (c : Γ →* Γ) : Sys Γ ι := ⟨-L.j, L.ρ.comp c⟩
def Sys.bare (j : Matrix ι ι ℝ) : Sys Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | zc ℝ a * L.j = L'.j * zc ℝ a ∧ ∀ s ∈ Δ, zc ProfiniteIntegerRing a * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing a}
  zero_mem' := by simp [zc]
  add_mem' h k := ⟨by rw [intCastMatrix_add, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [intCastMatrix_add, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [intCastMatrix_neg₃, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [intCastMatrix_neg₃, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def Inj (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def Isog : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, Inj T δ
def Inv (χ : Γ → ProfiniteIntegerRing) (L : Sys Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ Riemann L.j E ∧ ∀ s, (L.ρ s)ᵀ * zc ProfiniteIntegerRing E * L.ρ s = χ s • zc ProfiniteIntegerRing E
def Pol (χ : Γ → ProfiniteIntegerRing) (L : Sys Γ ι) : Prop := ∃ E, Inv χ L E
def Nor : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * zc ProfiniteIntegerRing a = zc ProfiniteIntegerRing a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def Full (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : Sys Γ ι, Isog L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def Adj (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * zc ℝ b = m • ((zc ℝ a)ᵀ * Q)
def Sat (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, rd n (L.ρ s) *ᵥ p ∈ H
def PreservesLatticeOver (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def Avg (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, PreservesLatticeOver n H x →
  ∃ y ∈ Hom L L Δ, PreservesLatticeOver n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def Ord (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ Sat R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def Hdg (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  zc ℝ γ.1 * j₁ = j * zc ℝ γ.1 ∧ Riemann j₁ E ∧ Datum X (hodge j₁, E)
def Iso (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, Inj a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, Inj a δ
def HasTatePropertyBound (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * rd n (L.ρ s) = rd n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, zc (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, zc (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, zc (ZMod n) u *ᵥ q = N • p
def HasPrimeProjectors (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, zc (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, zc (ZMod n) u *ᵥ p = p
def Img (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * zc (ZMod n) u = zc (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => rd n (L.ρ s)).sum
def Tor (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, rd n (L.ρ (c s)) *ᵥ p = rd n (L.ρ s) *ᵥ p) → N • p = 0

def FixingAutomorphisms (k : Fld) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def IsProfiniteMarking {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : Pt h) (u : Mat h ProfiniteIntegerRing) : Prop :=
  ∃ u', Mark σ τ τ u' ∧ ∀ N : ℕ+, rd N u = zc (ZMod N) (u' N)
def IsMarkedOver (k : Fld) (L : Sys (FixingAutomorphisms k) ι) : Prop := ∃ (h : ℕ) (τ : Pt h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (SymplecticIndex h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ siegel h ∧ Eᵀ = -E ∧ ∑ i, (zc ℚ (φ i))ᵀ * E * zc ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, zc ℝ (φ i) * -cx τ = L.j * zc ℝ (φ i)) ∧
    ∀ σ : FixingAutomorphisms k, ∃ u, IsProfiniteMarking σ.1 τ u ∧ ∀ i, zc ProfiniteIntegerRing (φ i) * u = L.ρ σ * zc ProfiniteIntegerRing (φ i)
def Fac {h : ℕ} (j : Matrix ι ι ℝ) (τ : Pt h) : Prop := ∃ (a : Matrix (SymplecticIndex h) ι ℤ) (b : Matrix ι (SymplecticIndex h) ℤ),
  b * a = 1 ∧ zc ℝ a * j = -cx τ * zc ℝ a ∧ zc ℝ b * -cx τ = j * zc ℝ b
def Over {h : ℕ} (k : Fld) (τ : Pt h) : Prop := τ ∈ siegel h ∧
  ∀ σ, SiegelZilberPink.MumfordTateComplexityBound.Fix k σ → ∃ (τ' : Pt h) (u : _) (γ : SiegelZilberPink.Sp h), Mark σ τ τ' u ∧ SiegelZilberPink.act γ.1 τ' = τ
def Core {h : ℕ} (τ : Pt h) (X : ℕ) : Prop := SiegelZilberPink.Reduced (1 / SiegelZilberPink.N.red h) τ ∧ MumfordTateComplexity.Small (SiegelZilberPink.MumfordTateComplexityBound.st (SiegelZilberPink.mt τ)) X
def IsBar {k : Fld} (c : FixingAutomorphisms k →* FixingAutomorphisms k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def IsScaleUpToGenus (h R : ℕ) : Prop := Big R ∧ ∀ h' ≤ h, SiegelEffective.kap (SiegelEffective.lev h') ≤ R ∧ SiegelZilberPink.N.red h' ≤ R ∧ 4 * h' ≤ R

structure Good (k : Fld) (r : FixingAutomorphisms k →* Γ) (χ : Γ → ProfiniteIntegerRing) (L : Sys Γ ι) : Prop where
  pol : Pol χ L
  nor : Nor L L
  marking₂ : IsMarkedOver k (L.comap r)
structure Pack {k : Fld} (r : FixingAutomorphisms k →* Γ) (c : FixingAutomorphisms k →* FixingAutomorphisms k) (X : ℕ) : Prop where
  ord : ∀ Δ, Ord L Δ X
  hdg : Hdg L.j X
  iso : ∀ Δ, Iso L L' Δ X
  tat : HasTatePropertyBound L L' X
  sub : Sub L X
  hasPrimeProjectors₂ : HasPrimeProjectors L X
  img : Img L X
  tor : Tor (L.comap r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], Sys Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : Sys Γ ι), P L
def Two (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    Sys Γ ι → Sys Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : Sys Γ ι) (L' : Sys Γ κ), P L L'

end AbelianUniformBounds
