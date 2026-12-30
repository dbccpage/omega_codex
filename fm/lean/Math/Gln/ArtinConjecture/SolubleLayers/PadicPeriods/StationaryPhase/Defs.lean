import Mathlib

open Filter Topology

namespace ArtinSoluble.P.Phase
noncomputable section
variable (p : ℕ)

def IntAwayPrime : Subring ℚ where
  carrier := {a | ∃ (n : ℕ) (m : ℤ), a * p ^ n = m}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨n, m, h⟩ => ⟨n, -m, by simp [h]⟩
  mul_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ => ⟨n + n', m * m', by push_cast; rw [← h, ← h']; ring⟩
  add_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ =>
    ⟨n + n', m * p ^ n' + m' * p ^ n, by push_cast; rw [← h, ← h']; ring⟩

abbrev Idx (d : Type) : Type := {α : d → IntAwayPrime p // ∀ i, 0 < α i}

variable [Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p]

def frobeniusZPow (l : ℤ) : T ≃+* T := frobeniusEquiv T p ^ l

variable {p} in
def pw (x : T) (α : IntAwayPrime p) : T := frobeniusZPow p (-(α.2.choose : ℤ)) x ^ α.2.choose_spec.choose

variable {p} in
def mon {d : Type} [Fintype d] (x : d → T) (α : d → IntAwayPrime p) : T := ∏ i, pw (x i) (α i)

variable (T) in
structure Teich (R : Type) [NormedCommRing R] where
  tm : T →*₀ R
  e : ℝ
  e_pos : 0 < e
  normTeichmuller₂ : ∀ x, ‖tm x‖ = ‖x‖ ^ e
  ε : ℝ
  ε_pos : 0 < ε
  ε_lt : ε < 1
  norm_p : ‖(p : R)‖ ≤ ε
  add : ∀ x y, ‖tm (x + y) - tm x - tm y‖ ≤ ε * max ‖tm x‖ ‖tm y‖

variable (T) in
structure LT (f : ℕ) (κ : Type) [Field κ] [Fintype κ] [CharP κ p] where
  two_le : 2 ≤ f
  card : Fintype.card κ = p ^ f
  roots : ∀ n : ℕ, (n : T) ≠ 0 → ∃ ω : T, IsPrimitiveRoot ω n
  X : Type
  [group : NormedAddCommGroup X]
  [ultra : IsUltrametricDist X]
  [module : Module (WittVector p κ) X]
  c : X → T
  pt : T → X
  c_pt : ∀ t, ‖t‖ < 1 → c (pt t) = t
  c_zero : c 0 = 0
  norm_sub : ∀ x y, ‖c x - c y‖ = ‖x - y‖
  norm_lt : ∀ x : X, ‖x‖ < 1
  series : ∀ (a : WittVector p κ) (n : ℕ), ∃ P : MvPolynomial (Fin 2) T, ∀ x y,
    ‖c (a • x + y) - P.eval ![c x, c y]‖ ≤ max ‖x‖ ‖y‖ ^ n
  norm_smul : ∀ (a : WittVector p κ) (x : X), ‖a • x‖ ≤ ‖x‖
  honda : ∀ x y, ‖c (x + y) - c x - c y‖ ≤ (‖x‖ * ‖y‖) ^ p ^ (f - 1)
  emb : κ →+* T
  c_teich : ∀ a x, c (WittVector.teichmuller p a • x) = emb a * c x
  c_p : ∀ x, c ((p : WittVector p κ) • x) = c x ^ p ^ f
  ξ : X
  ξ_ne : ξ ≠ 0
  E : AddChar X T
  E_series : ∀ r < 1, ∀ δ > 0, ∃ (P : Polynomial T) (l : ℤ), ∀ x, ‖x‖ ≤ r → ‖E x - P.eval (frobeniusZPow p l (c x))‖ ≤ δ
  E_diff : ∃ c₁ : T, ‖ξ‖ ^ (1 / 6 : ℝ) ≤ ‖c₁‖ ∧ ‖c₁‖ ≤ 1 ∧
    ∀ x, ‖E x - 1 - c₁ * c x‖ ≤ max (‖ξ‖ ^ (4 / 5 : ℝ)) (‖x‖ ^ 2)

attribute [instance] LT.group LT.ultra LT.module

namespace LT
variable {p} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] (L : LT p T f κ)
  {d : Type} [Fintype d] [DecidableEq d] {R : Type} [NormedCommRing R]

def mono (x : d → L.X) (α : d → IntAwayPrime p) : T := mon (fun i => L.c (x i)) α

def cen (b : d → WittVector p κ) : d → L.X := fun i => b i • L.ξ

def aff (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) (x : d → L.X) : d → L.X :=
  fun i => ∑ j, g i j • x j + b i • L.ξ

def avg (ρ : d → T) (F : (d → L.X) → R) (s : ℕ) : R :=
  (-1) ^ Fintype.card d * ∑ ω ∈ Fintype.piFinset fun _ : d => Polynomial.nthRootsFinset (p ^ s - 1) (1 : T),
    F fun i => L.pt (ρ i * ω i)

def shnirelmanIntegral (ρ : d → T) (F : (d → L.X) → R) : R := limUnder atTop (L.avg ρ F)

def pp (tm : T → R) (ρ : d → T) (F : (d → L.X) → R) (α : Idx p d) : R :=
  L.shnirelmanIntegral ρ fun x => tm (L.mono x α) * F x

def ker (tm : T → R) (ρ : d → T) (γ : (d → L.X) → d → L.X) (m : (d → L.X) → T) (α β : Idx p d) : R :=
  L.pp tm ρ (fun x => tm (m x * L.mono (γ x) (-β))) α

def op (tm : T → R) (ρ : d → T) (γ : (d → L.X) → d → L.X) (m : (d → L.X) → T) (t : Idx p d → R)
    (α : Idx p d) : R := ∑' β, L.ker tm ρ γ m α β * t β

def rad (h : ℕ) : T := frobeniusZPow p (f * h - 1) (L.c L.ξ)

def res (tm : T → R) (h : ℕ) (b : d → WittVector p κ) (F : (d → L.X) → R) : Idx p d → R :=
  L.op tm (fun _ => L.rad 0) (L.aff 1 (-b)) 1 (L.pp tm (fun _ => L.rad h) F)

structure Adm (ρ : d → T) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) : Prop where
  lt : ∀ i, ‖ρ i‖ < 1
  cen : ∀ i, ‖b i • L.ξ‖ < ‖ρ i‖
  diag : ∀ i, IsUnit (g i i)
  off : ∀ i j, j ≠ i → ‖ρ j‖ < ‖ρ i‖ ∨ (p : WittVector p κ) ∣ g i j ∧ ‖ρ j‖ ^ p ^ f < ‖ρ i‖

end LT

variable {p} {d : Type} [Fintype d] {R : Type} [NormedCommRing R]

def Teich.Conv {V : Type} [Norm V] (τ : Teich p T R) (ρ : d → T) (t : Idx p d → V) : Prop :=
  Tendsto (fun β : Idx p d => ‖t β‖ * ‖τ.tm (mon ρ (-β.1))‖) cofinite (𝓝 0)

def Teich.Decay (τ : Teich p T R) (f : ℕ) (ρ : d → T) (t : Idx p d → R) : Prop :=
  ∃ M, ∀ (k : ℕ) (β : Idx p d), (¬ ∀ i, ∃ m : ℤ, (β.1 i : ℚ) * p ^ (f * k) = m) →
    ‖t β‖ * ‖τ.tm (mon ρ (-β.1))‖ ≤ M * τ.ε ^ k

end
end ArtinSoluble.P.Phase
