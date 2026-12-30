import Gln.AbelianVarieties.EffectiveTheta.Variety.PolarisationStatement

namespace ThetaBound

open AbelianVarietyPoints NumberField CategoryTheory

def Isomorphic {K : Fld} (A B : AbVar K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : Geo A →+ Geo B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def FormCountLe (g d n N : ℕ) : Prop := ∀ (K : Fld) [NumberField K] (A : Fin (N + 1) → AbVar K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : FinitePrime₃ K) (E : Emb w), n < E.p → GoodAt (A i) w) → ∃ a b, a ≠ b ∧ Isomorphic (A a) (A b)

def FormCount : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, FormCountLe g n n (B n)

def FormCountEach : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, FormCountLe g d n (B n)

end ThetaBound
