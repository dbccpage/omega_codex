import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.RegularFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys
open Chars
variable {p : ℕ} [Fact p.Prime] {C A R Γ ν Λ : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [NormedCommRing R]

variable (C A) in
class IsJet extends Module.Finite C A where
  r : A →ₐ[C] C
  nil : ∀ a, r a = 0 → IsNilpotent a

variable [IsJet C A]

variable (C) in
def red : (Γ → A) →ₗ[C] Γ → C := (IsJet.r (C := C) (A := A)).toLinearMap.compLeft Γ

@[simp] theorem red_apply (w : Γ → A) (g) : red C w g = IsJet.r (C := C) (w g) := rfl

variable (C) in
abbrev bar (M : Submodule A (Γ → A)) : Submodule C (Γ → C) := (M.restrictScalars C).map (red C)

def coc [Group Γ] [TopologicalSpace Γ] (b : Γ) (ψ : Γ → R) : Submodule R (Γ → R) where
  carrier := {c | Continuous c ∧ c b = 0 ∧ ∀ g h, c (g * h) = c g + ψ g * c h}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' x y := ⟨x.1.add y.1, by simp [x.2.1, y.2.1], fun g h => by simp only [Pi.add_apply, x.2.2, y.2.2]; ring⟩
  smul_mem' a _ x := ⟨x.1.const_smul a, by simp [x.2.1], fun g h => by simp only [Pi.smul_apply, x.2.2, smul_eq_mul]; ring⟩

abbrev Bd (x : ℕ → C) : Prop := x =O[atTop] fun _ => (1 : C)

variable [NormedAlgebra (PadicAlgCl p) C]

abbrev padicCyclotomicCharacter₆ (g : PadicAbsoluteGaloisGroup₂ p) : ℚ_[p] := ((cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])

variable (p C) in
def Algebraic (s : Set A) : Prop :=
  letI := ((algebraMap C A).comp ((algebraMap (PadicAlgCl p) C).comp (algebraMap ℚ_[p] _))).toAlgebra
  ∃ B : Subalgebra ℚ_[p] A, Module.Finite ℚ_[p] B ∧ s ⊆ B

variable (p C A ν) in
structure Site where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  v : ι
  K : ι → PField p
  [finite : ∀ u, FiniteDimensional ℚ_[p] (K u)]
  [quad : ∀ u, HasQuad (K u)]
  odd : p ≠ 2
  a : ι → ℕ
  degree : ∀ u, Module.finrank ℚ_[p] (K u) = 2 * a u
  two_le : ∀ u, 2 ≤ a u
  G : Type
  [group : CommGroup G]
  [topology : TopologicalSpace G]
  [zpFinite : IsFiniteZpModule p G]
  [torsionFree : IsMulTorsionFree G]
  π : ∀ u, (K u).fixingSubgroup →ₜ* G
  wide : ∀ f : ∀ u, (K u).fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∃ F : G →ₜ* Multiplicative ℤ_[p], ∀ u g, F (π u g) = f u g
  E : Edge p G
  D_eq : E.D = .closure {x | ∃ u g, HasDeg g.1 0 ∧ π u g = x}
  sign : ι → ℤˣ
  ℓ_eq : ∀ u g, HasDeg g.1 0 → (E.ℓ (π u g)).toAdd = sign u • P.padicLogarithm (padicCyclotomicCharacter₆ g.1)
  eps : Chars G C
  eps_eq : ∀ u g, (eps (π u g) : C) = algebraMap (PadicAlgCl p) C (algebraMap _ _ (padicCyclotomicCharacter₆ g.1))
  ψ : ∀ b : ι × ν, (K b.1).fixingSubgroup →ₜ* Aˣ
  wt : ι × ν → Bool → ℤ
  top : ℕ
  wt_le : ∀ b s, |wt b s| ≤ top
  crys : ∀ b (x : (K b.1)ˣ), ‖(x : K b.1)‖ = 1 →
    (onUnits (ψ b) x : Aˣ) = algebraMap C A (algebraMap (PadicAlgCl p) C (∏ σ : Emb p (K b.1), σ x ^ wt b (side σ)))
  toral : ∀ b, ∃ χ : Chars G C, ∀ g, IsJet.r (C := C) (ψ b g : A) = χ (π b.1 g)
  algebraic : ∀ b, Algebraic p C (.range fun g => (ψ b g : A))
  up : Set ν
  opposite : ∀ i ∈ up, ∀ j ∈ up, j ≠ i → ∃ s, wt (v, i) s + 2 ≤ wt (v, j) s ∧ wt (v, j) (!s) + 2 ≤ wt (v, i) (!s)
  big : ∀ i ∈ up, ∀ j ∉ up, ∀ s, wt (v, i) s + 2 ≤ wt (v, j) s
  big_unique : upᶜ.Subsingleton
  generic : ∀ u i j, i ≠ j → ∀ x : (K u)ˣ, (x : K u) = p → ∀ (N : ℕ) (k : ℤ), N ≠ 0 →
    IsJet.r (C := C) ((onUnits (ψ (u, i)) x / onUnits (ψ (u, j)) x : Aˣ) : A) ^ N ≠ (p : C) ^ k
  base : ∀ u, (K u).fixingSubgroup
  clean : Set (Chars G C)
  isOpen : ∀ χ ∈ clean, ∃ f : Chars G C → C, Hol f ∧ f χ ≠ 0 ∧ ∀ χ, f χ ≠ 0 → χ ∈ clean
  clean_mul : ∀ χ ∈ clean, ∀ ξ, IsOfFinOrder ξ → χ * ξ ∈ clean
  base_ne : ∀ χ ∈ clean, ∀ b, ¬ IsOfFinOrder ((χ (π b.1 (base b.1)) : C) * IsJet.r (C := C) (ψ b (base b.1) : A))

namespace Site
attribute [instance] fintype decEq finite quad group topology zpFinite torsionFree
variable (S : Site p C A ν)

abbrev H (u : S.ι) : Type := (S.K u).fixingSubgroup
abbrev β : Type := S.ι × ν
abbrev X : Type := Chars S.G C
abbrev V (R : Type) : Type := ∀ b : S.β, S.H b.1 → R

def ψ₀ (b : S.β) (g : S.H b.1) : C := IsJet.r (C := C) (S.ψ b g : A)

def Z (b : S.β) (χ : S.X) : Submodule A (S.H b.1 → A) := coc (S.base b.1) fun g => (χ (S.π b.1 g) : C) • (S.ψ b g : A)
def Z₀ (b : S.β) (χ : S.X) : Submodule C (S.H b.1 → C) := coc (S.base b.1) fun g => χ (S.π b.1 g) * S.ψ₀ b g

def w (u : S.ι) (σ : Emb p (S.K u)) (χ : S.X) : C := L.wt ⇑(χ.comp (onUnits (S.π u))) σ

def GeneralAt (u : S.ι) (χ : S.X) : Prop := ∀ σ (k : ℤ), |k| ≤ S.top + 1 → S.w u σ χ ≠ k

def gen : Set S.X := {χ | χ ∈ S.clean ∧ ∀ u, S.GeneralAt u χ}

def Flat (b : S.β) (χ : S.X) : Prop := ∀ σ, ∀ k ∈ Finset.Ico (S.wt b (side σ)) S.top, S.w b.1 σ χ + k ≠ 0

structure Special (i : ν) (χ : S.X) : Prop where
  up : i ∈ S.up
  clean : χ ∈ S.clean
  eq : ∀ g, χ (S.π S.v g) * S.ψ₀ (S.v, i) g = S.eps (S.π S.v g)
  other : ∀ u ≠ S.v, S.GeneralAt u χ

def seq (χ : S.X) (n : ℕ) : S.X := χ * S.eps ^ p ^ n

structure IsExt (i j : ν) (x : S.H S.v → C) : Prop where
  cont : Continuous x
  mul : ∀ g h, x (g * h) = S.ψ₀ (S.v, i) g * x h + x g * S.ψ₀ (S.v, j) h

structure Lifts (i : ν) (x : S.H S.v → C) (χ : S.X) (k e : S.H S.v → C) : Prop where
  cont : Continuous e
  base : e (S.base S.v) = 0
  mul : ∀ g h, e (g * h) = e g + χ (S.π S.v g) * (S.ψ₀ (S.v, i) g * e h + x g * k h)

structure Basis (b : S.β) (χ₀ : S.X) where
  g : Fin (2 * S.a b.1) → S.H b.1
  κ : Fin (2 * S.a b.1) → S.X → S.H b.1 → A
  sec : ∀ (P : BallNeighbourhood χ₀) k, P.Sec (S.Z b) (κ k)
  dual : ∀ P : BallNeighbourhood χ₀, ∀ᶠ χ in P.ballZariskiNhds, ∀ l k, κ k χ (g l) = if l = k then 1 else 0
  span : ∀ P : BallNeighbourhood χ₀, ∀ᶠ χ in P.ballZariskiNhds, ∀ c ∈ S.Z b χ, c = ∑ k, c (g k) • κ k χ
  span₀ : ∀ P : BallNeighbourhood χ₀, ∀ᶠ χ in P.ballZariskiNhds, ∀ c ∈ S.Z₀ b χ, c = ∑ k, c (g k) • red C (κ k χ)

structure Coll (i : ν) {χ₀ : S.X} (P : BallNeighbourhood χ₀) where
  t : Fin (2 * S.a S.v + 1) → S.X → C
  α : Fin (2 * S.a S.v + 1) → S.X → (S.H S.v → C) →ₗ[C] C
  κ : Fin (2 * S.a S.v + 1) → S.X → S.H S.v → C
  reg_t : ∀ k, P.Reg (t k)
  reg_α : ∀ k, P.Form (α k)
  reg_κ : ∀ k g, P.Reg (κ k · g)
  zero : ∀ k, t k χ₀ = 0
  span : ∀ᶠ χ in P.ballZariskiNhds, ∀ c ∈ S.Z₀ (S.v, i) χ, c = ∑ k, α k χ c • κ k χ ∧ ∑ k, t k χ * α k χ c = 0
  koszul : ∀ k l, ∃ w, P.Sec (S.Z (S.v, i)) w ∧
    ∀ᶠ χ in P.ballZariskiNhds, ∀ j, α j χ (red C (w χ)) = (if j = k then t l χ else 0) - if j = l then t k χ else 0
  obstruction : ∀ j x, S.IsExt i j x → ∃ ξ, P.Form ξ ∧
    (∀ᶠ χ in P.ballZariskiNhds, ∀ k ∈ S.Z₀ (S.v, j) χ, ∀ e, S.Lifts i x χ k e → ∑ l, t l χ * α l χ e = ξ χ k) ∧
    ∀ k ∈ S.Z₀ (S.v, j) χ₀, ξ χ₀ k = 0 → ∃ e, S.Lifts i x χ₀ k e
  seq : ∀ k, ∀ᶠ n in atTop, t k (S.seq χ₀ n) ≠ 0
  regular : ∀ (s : Finset _) (f : _ → S.X → C), (∀ k, P.Reg (f k)) → ∀ l ∉ s,
    (∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.gen → (∀ k, t k χ ≠ 0) → f l χ * t l χ = ∑ k ∈ s, f k χ * t k χ) →
    ∃ q : _ → S.X → C, (∀ k, P.Reg (q k)) ∧ ∀ᶠ χ in P.ballZariskiNhds, f l χ = ∑ k ∈ s, q k χ * t k χ

def Spanned {Γ : Type} (Z : S.X → Submodule A (Γ → A)) (χ : S.X) (k : ℕ → Γ → C) : Prop :=
  ∃ (P : BallNeighbourhood χ) (d : ℕ) (w : Fin d → _) (c : Fin d → ℕ → C), (∀ l, P.Sec Z (w l)) ∧ (∀ l, Bd (c l)) ∧
    ∀ᶠ n in atTop, k n = ∑ l, c l n • red C (w l (S.seq χ n))

def Mostly (Q : S.X → Prop) : Prop :=
  ∃ f : S.X → C, Hol f ∧ f ≠ 0 ∧ ∀ᶠ χ in S.E.near C, χ ∈ S.gen → f χ ≠ 0 → Q χ

structure Blocks where
  hi : ∀ b : S.β, S.X → Submodule A (S.H b.1 → A)
  half : Bool → ∀ b : S.β, S.X → Submodule A (S.H b.1 → A)
  hi_le : ∀ b χ, hi b χ ≤ S.Z b χ
  half_le : ∀ s b χ, half s b χ ≤ S.Z b χ

variable [Fintype ν] [DecidableEq ν]

structure Comp (ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) where
  m : S.X → S.V A →ₗ[A] S.V A
  red_eq : ∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ b, red C (m χ w b) = red C (w b)
  coc : ∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ i, Continuous (m χ w (S.v, i)) ∧ m χ w (S.v, i) (S.base S.v) = 0 ∧
    ∀ g h : S.H S.v, m χ w (S.v, i) (g * h) = m χ w (S.v, i) g + (χ (S.π S.v g) : C) • ∑ j, ρ g i j * m χ w (S.v, j) h

structure IsRep (ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A) : Prop where
  mul : ∀ g h : S.H S.v, ρ (g.1 * h) = ρ g * ρ h
  cont : Continuous fun g : S.H S.v => ρ g
  red_eq : ∀ (g : S.H S.v) i j, IsJet.r (C := C) (ρ g i j) = if i = j then S.ψ₀ (S.v, i) g else 0

variable [CommRing Λ] [IsLocalRing Λ] (ι : Λ →+* C)

def Over (f : S.X → A) : Prop := ∀ μ : A →ₗ[C] C, ∃ g ∈ S.E.valAlg C ι, ∀ᶠ χ in S.E.near C, μ (f χ) = g χ

variable {S} {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} (B : S.Blocks)

structure Blocks.IsTest (M : S.Comp ρ) : Prop where
  hol : ∀ χ₀, χ₀ ∈ S.gen ∨ (∃ i, S.Special i χ₀) →
    ∀ (P : BallNeighbourhood χ₀) (w : ∀ b : S.β, Fin (S.a b.1) → S.X → S.H b.1 → A), (∀ b k, P.Sec (B.hi b) (w b k)) →
    ∃ u : S.X → A, (∀ χ, IsJet.r (C := C) (u χ) = 1) ∧ ∀ x : (Σ b : S.β, Fin (S.a b.1)) → Σ b : S.β, S.H b.1,
      P.RegOn S.gen fun χ => u χ * 
        (Matrix.of fun l k : Σ b : S.β, Fin (S.a b.1) => M.m χ (Pi.single k.1 (w k.1 k.2 χ)) (x l).1 (x l).2).det
  bounded : ∀ s b, ∃ (d : ℕ) (y w : Fin d → S.X → S.V A), (∀ l c g, S.Over ι (y l · c g)) ∧
    (∀ᶠ χ in S.E.near C, ∀ l g, Bd fun n => IsJet.r (C := C) (y l (S.seq χ n) b g)) ∧
    (∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ l, M.m χ (w l χ) = y l χ ∧ ∀ c, w l χ c ∈ B.half s c χ ∧ (c ≠ b → red C (w l χ c) = 0)) ∧
    S.Mostly fun χ => bar C (B.half s b χ) ≤ .span C (.range fun l => red C (w l χ b))

variable (S) in
def Up (b : S.β) : Prop := b.1 = S.v ∧ b.2 ∈ S.up

structure Blocks.IsNat (N : S.Comp U) : Prop where
  off : ∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ b, ¬ S.Up b → N.m χ w b = w b
  hol : ∀ χ₀, χ₀ ∈ S.gen ∨ (∃ i, S.Special i χ₀) → ∀ (P : BallNeighbourhood χ₀) b w, P.Sec (B.hi b) w →
    ∀ c g, P.RegOn S.gen fun χ => N.m χ (Pi.single b (w χ)) c g
  bounded : ∀ s, ∀ i ∈ S.up, ∃ (d : ℕ) (α : Fin d → S.X → S.V A →ₗ[A] A) (α₀ : Fin d → S.X → (S.H S.v → C) →ₗ[C] C),
    (∀ l, IsForm (S.Over ι) (fun x : Σ b : S.β, S.H b.1 => LinearMap.proj x.2 ∘ₗ LinearMap.proj x.1) (α l)) ∧
    (∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ l (w : S.V A), IsJet.r (C := C) (α l χ w) = α₀ l χ (red C (w (S.v, i))) ∧
      ((∀ b, w b ∈ B.half s b χ) → α l χ (N.m χ w) = 0)) ∧
    S.Mostly fun χ => ∀ k ∈ S.Z₀ (S.v, i) χ, (∀ l, α₀ l χ k = 0) → k ∈ bar C (B.half s (S.v, i) χ)

structure Blocks.Laws : Prop where
  flat : ∀ b, ∀ χ ∈ S.clean, S.Flat b χ → S.Z b χ ≤ B.hi b χ
  rank : ∀ i χ₀, S.Special i χ₀ → ∀ j ∈ S.up, j ≠ i → ∀ P : BallNeighbourhood χ₀, ∃ (w : Fin (S.a S.v) → _) (g : Fin (S.a S.v) → S.H S.v),
    (∀ k, P.Sec (B.hi (S.v, j)) (w k)) ∧ ∀ᶠ χ in P.ballZariskiNhds, ∀ l k, IsJet.r (C := C) (w k χ (g l)) = if l = k then 1 else 0
  far : ∀ i χ₀, S.Special i χ₀ → ∀ j ∈ S.up, j ≠ i → ∃ (s : Bool) (z : Roots p C), ∀ ξ, IsOfFinOrder ξ → ∃ᶠ N in atTop,
    ∀ k : ℕ → S.H S.v → C, (∀ g, Bd (k · g)) → (∀ᶠ n in atTop, k n ∈ bar C (B.half s (S.v, j) (S.seq (S.E.θ z N * (χ₀ * ξ)) n))) →
      S.Spanned (B.hi (S.v, j)) (S.E.θ z N * (χ₀ * ξ)) k
  rigid : ∀ χ₁ ∈ S.gen, ∀ s b c (x : S.Basis b χ₁) (y : S.Basis c χ₁) (e : S.X → (S.H b.1 → C) →ₗ[C] S.H c.1 → C),
    (∀ χ ∈ S.gen, ∀ k ∈ S.Z₀ b χ, e χ k ∈ S.Z₀ c χ) →
    (∀ (P : BallNeighbourhood χ₁) k l, P.RegOn S.gen fun χ => e χ (red C (x.κ k χ)) (y.g l)) →
    (S.Mostly fun χ => ∀ k ∈ bar C (B.half s b χ), e χ k ∈ bar C (B.half s c χ)) →
    ∃ u : C, ∀ k ∈ S.Z₀ b χ₁, e χ₁ k = u • (Pi.single b k : S.V C) c

end Site

variable (C A ν) in
structure Stage where
  π : Matrix ν ν A
  I : Ideal A
  μ : A →ₗ[C] C
  small : ∀ x ∈ I, ∀ a, μ (a * x) = IsJet.r (C := C) a * μ x
  ϑ : A
  ϑ_mem : ϑ ∈ I
  μ_ϑ : μ ϑ = 1

namespace Site
variable [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} (B : S.Blocks) (M : S.Comp ρ) (N : S.Comp U)

variable (S) in
def act (π : Matrix ν ν A) : S.V A →ₗ[A] S.V A :=
  .pi fun b => ∑ j, (if b.1 = S.v then π b.2 j else 0) • LinearMap.proj (φ := fun b : S.β => S.H b.1 → A) (b.1, j)

def Comp.diff (π : Matrix ν ν A) (χ : S.X) (u : S.β → A) : S.V A →ₗ[A] S.V A :=
  S.act π ∘ₗ M.m χ - N.m χ ∘ₗ .pi fun b => u b • .proj b

structure Comp.Gauge (π : Matrix ν ν A) (I : Ideal A) (χ : S.X) (u : S.β → A) : Prop where
  zero : ∀ b, ¬ S.Up b → u b = 0
  mem : ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ b g, M.diff N π χ u w b g ∈ I

structure Comp.Std (π : Matrix ν ν A) (I : Ideal A) : Prop where
  row : ∀ i ∉ S.up, π i = 0
  comm : ∀ (g : S.H S.v) i j, (π * ρ g - U g * π) i j ∈ I
  gauge : ∀ χ ∈ S.gen, ∃ u, M.Gauge N π I χ u

structure Blocks.Adm (i : ν) (χ : S.X) (k : ℕ → S.V C) : Prop where
  mem : ∀ᶠ n in atTop, ∀ b, k n b ∈ S.Z₀ b (S.seq χ n)
  bd : ∀ b g, Bd (k · b g)
  high : ∀ j ∈ S.up, j ≠ i → S.Spanned (B.hi (S.v, j)) χ (k · (S.v, j))

def Blocks.Vanish (T : Stage C A ν) (i : ν) (χ : S.X) : Prop :=
  ∀ k, B.Adm i χ k → ∃ (w : ℕ → S.V A) (u : ℕ → S.β → A),
    (∀ᶠ n in atTop, M.Gauge N T.π T.I (S.seq χ n) (u n) ∧ ∀ b, w n b ∈ S.Z b (S.seq χ n) ∧ red C (w n b) = k n b) ∧
    ∀ g, Tendsto (fun n => T.μ (M.diff N T.π (S.seq χ n) (u n) (w n) (S.v, i) g)) atTop (𝓝 0)

end Site
end ArtinSoluble.L.Crys
