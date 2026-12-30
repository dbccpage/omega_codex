import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Defs

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]

variable (X n) in
structure Input (d c N : ℕ) (G Y D : Type) [CommGroup G] [MulAction G Y] [AddCommGroup D] [DistribMulAction G D] where
  v : Module.Basis (Fin d) ℂ (n × X.Φ → ℂ)
  ρ : G →* GL n k
  aut : ∀ g, IsAut X (ρ g)
  diag : ∀ g, IsDiag v (X.gl (ρ g))
  y : Y → n → k
  frame : ∀ i, IsFrame X N v c (y i)
  int : ∀ i, Dvd X 0 (y i)
  ne : ∀ i, ¬ Dvd X N (y i)
  y_smul : ∀ g i, Dvd X N (y (g • i) ᵥ* (ρ g).val - y i)
  m : ℕ
  m_ne : m ≠ 0
  pow_smul : ∀ (g : G) (i : Y), g ^ m • i = i
  proj : Module.Projective ℤ D
  φ : Y → D →+ (n → k) → ℂ
  φ_smul : ∀ g i a x, φ i (g • a) x = φ (g • i) a ((ρ g).val *ᵥ x)
  mem : ∀ i a, φ i a ∈ ball X N (y i)
  at0 : D →+ ℤ
  at0_smul : ∀ (g : G) a, at0 (g • a) = at0 a
  vanishes : ∀ i a, at0 a = 0 → Vanishes X (φ i a)
  one : D
  at0_one : at0 one = 1

end ArtinSoluble.C.Zeta.EisensteinKronecker
