import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open MulAut

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

structure LatticeCocycle (N : Subgroup Φ.group) [N.Normal] (s η : DualModule Φ) (k b : ℕ) where
  R : Type
  [ring : Ring R]
  A : Type
  [addCommGroup : AddCommGroup A]
  [module : Module R A]
  rank_le : Module.rank (ZMod p) (A →+ ZMod p) ≤ b
  t : R
  commute : ∀ r, Commute t r
  regular : IsSMulRegular A t
  sq_dvd : t ^ 2 ∣ (p : R)
  δ : derived Φ.kernel 1 → R
  dvd_sub : ∀ u, t ∣ δ u - (s u).val
  conj_sub : ∀ x ∈ N, ∀ u, ∃ r, δ (conjNormal x u) - δ u = t ^ k * r ∧
    t ∣ r - (η (conjNormal x u) - η u).val
  z : derived Φ.kernel 1 → A
  map_mul : ∀ u v, z (u * v) = z u + z v + t • δ u • z v
  span_eq_top : Submodule.span R (Set.range z) = ⊤
  continuous : ∀ ℓ : A →+ ZMod p, Continuous fun u => ℓ (z u)
  continuous_difference : ∀ (x : Φ.group) (m : ℕ) (y : derived Φ.kernel 1 → A),
    (∀ u, z (conjNormal x u) - z u = t ^ m • y u) → ∀ ℓ : A →+ ZMod p, Continuous fun u => ℓ (y u)
  commutator : ∀ c ∈ magnusCentralizer N, ∃ T : Module.End R A, ∀ u, z (conjNormal c u * u⁻¹) = T (z u)
  exists_ne : ∃ ℓ : A →+ ZMod p, (∀ a, ℓ (t • a) = 0) ∧ ∀ a : ZMod p, ∃ u, ℓ (z u) ≠ a * s u

attribute [instance] LatticeCocycle.ring LatticeCocycle.addCommGroup LatticeCocycle.module

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
