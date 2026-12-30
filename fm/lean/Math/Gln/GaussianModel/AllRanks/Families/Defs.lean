import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section

namespace Grand

open TensorProduct Finset

variable {E E' L : Type} [AddCommGroup E] [AddCommGroup E'] [AddCommGroup L]

structure ExactFrom {α : Type*} [Lattice α] (N : (Val E → ℝ) → α) (Δ : Val E → ℝ) : Prop where
  polytope : IsPolytope Δ
  mono {P Q : Val E → ℝ} : IsPolytope P → IsPolytope Q → P ≤ Q → N P ≤ N Q
  sup {P Q : Val E → ℝ} : IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → N (Δ + P ⊔ Q) ≤ N (Δ + P) ⊔ N (Δ + Q)
  inf {P Q : Val E → ℝ} : IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → N (Δ + P) ⊓ N (Δ + Q) ≤ N (Δ + P ⊓ Q)

variable (E) in
structure ToricAlg where
  A : Type
  [ring : Ring A]
  [algebra : Algebra ℚ A]
  unit : AddChar E A
  central (φ : E) (a : A) : Commute (unit φ) a
  sec : (Val E → ℝ) → Submodule ℚ A
  unit_mem (φ : E) : unit φ ∈ sec fun G => G φ
  mul_mem {P Q : Val E → ℝ} {a b : A} : IsPolytope P → IsPolytope Q → a ∈ sec P → b ∈ sec Q → a * b ∈ sec (P + Q)
  exact : ∃ Δ, ExactFrom sec Δ

attribute [instance] ToricAlg.ring ToricAlg.algebra

structure ToricAlg.Hom (𝒜 : ToricAlg E) (ℬ : ToricAlg E') (f : E →+ E') where
  ring : 𝒜.A →+* ℬ.A
  map_unit (φ : E) : ring (𝒜.unit φ) = ℬ.unit (f φ)
  map_mem {P : Val E → ℝ} {a : 𝒜.A} : IsPolytope P → a ∈ 𝒜.sec P → ring a ∈ ℬ.sec fun G => P (G.comp f)

namespace Toric

def shadow (Λ : Val (E × L) → ℝ) : Set L := {m | ∀ w : Val L, w m ≤ Λ (.coprod 0 w)}

def slice (Λ : Val (E × L) → ℝ) (m : L) (G : Val E) : ℝ := ⨅ w : Val L, Λ (G.coprod w) - w m

end Toric

def Chow.ch (D : Val E → ℝ) : Chow E := ∑ᶠ n : ℕ, (n.factorial : ℝ)⁻¹ • Chow.of D ^ n

def Chow.fibre (τ : E) : Chow E := Chow.of fun G : Val E => max (G τ) 0

open Chow (ch) in
variable (L) in
def Toric.torusChi (χ : Chow E →ₗ[ℝ] ℝ) : Chow (E × L) →ₗ[ℝ] ℝ :=
  Classical.epsilon fun χ' => ∀ Λ, IsPolytope Λ → χ' (ch Λ) = ∑ᶠ m ∈ shadow Λ, χ (ch (slice Λ m))

structure Blocks where
  ι : Type
  β : Type
  [fintype : Fintype ι]
  [fintype' : Fintype β]
  [dec : DecidableEq ι]
  [dec' : DecidableEq β]
  block : β → Finset ι
  nonempty (b : β) : (block b).Nonempty
  eq_of_mem {i : ι} {b c : β} : i ∈ block b → i ∈ block c → b = c

attribute [instance] Blocks.fintype Blocks.fintype' Blocks.dec Blocks.dec'

namespace Blocks

variable (V : Blocks)

abbrev Lat : Type := V.ι ⊕ V.β → ℤ

def K : Type := FractionRing (MvPolynomial V.ι ℚ)

instance : Field V.K := inferInstanceAs (Field (FractionRing _))
instance : Algebra (MvPolynomial V.ι ℚ) V.K := inferInstanceAs (Algebra _ (FractionRing _))
instance : IsFractionRing (MvPolynomial V.ι ℚ) V.K := inferInstanceAs (IsFractionRing _ (FractionRing _))
instance : CharZero V.K := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial V.ι ℚ) V.K)

def gen : V.ι ⊕ V.β → MvPolynomial V.ι ℚ := Sum.elim .X fun b => ∑ i ∈ V.block b, .X i

theorem gen_ne_zero (j) : V.gen j ≠ 0 := fun h => by
  rcases j with i | b
  · exact MvPolynomial.X_ne_zero i h
  · simpa [gen, (V.nonempty b).ne_empty] using congrArg (MvPolynomial.eval 1) h

def unit : AddChar V.Lat V.K where
  toFun m := ∏ j, algebraMap _ V.K (V.gen j) ^ m j
  map_zero_eq_one' := by simp
  map_add_eq_mul' _ _ := (prod_congr rfl fun j _ => zpow_add₀ (by simpa using V.gen_ne_zero j) ..).trans prod_mul_distrib

def terms (b : V.β) : Finset (V.ι ⊕ V.β) := (V.block b).disjSum {b}

variable (E) in
def simplex (b : V.β) (G : Val (E × V.Lat)) : ℝ := (V.terms b).sup' ⟨.inr b, by simp [terms]⟩ fun j => G (0, Pi.single j 1)

def times {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module ℚ M] (N : (Val E → ℝ) → Submodule R M) (Λ : Val (E × V.Lat) → ℝ) :
    Submodule R (M ⊗[ℚ] V.K) :=
  .span R {z | ∃ m Δ, IsPolytope Δ ∧ (∀ G w, Δ G + w m ≤ Λ (.coprod G w)) ∧ ∃ x ∈ N Δ, x ⊗ₜ V.unit m = z}

def chi (χ : Chow E →ₗ[ℝ] ℝ) : Chow (E × V.Lat) →ₗ[ℝ] ℝ :=
  Toric.torusChi V.Lat χ ∘ₗ LinearMap.mulLeft ℝ (∏ b, (1 - Chow.ch (-V.simplex E b)))

end Blocks

end Grand
