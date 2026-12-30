import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap

open Filter Topology

namespace ArtinSoluble.P.Boundary
open Phase
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (B : Boundary p C)

structure Banach (m : ℕ) where
  R : Type
  [ring : NormedCommRing R]
  [one : NormOneClass R]
  [ultra : IsUltrametricDist R]
  [complete : CompleteSpace R]
  τ : Teich p B.T R
  e_eq : τ.e = 1
  ε_eq : τ.ε = (p : ℝ)⁻¹ ^ p ^ m
  incl : R →+* WittVector p B.T
  conv : ∀ x, B.Conv m (incl x)
  term_le : ∀ x i, B.term m (incl x) i ^ p ^ m ≤ ‖x‖
  ι : ∀ n, m ≤ n → R →+* C
  ι_eq : ∀ n h x, ι n h x = B.ιW n (incl x)
  iota_teichmuller : ∀ n h x, ι n h (τ.tm x) = B.tm n x
  norm_ι : ∀ n h x, ‖ι n h x‖ ^ p ^ n ≤ ‖x‖

attribute [instance] Banach.ring Banach.one Banach.ultra Banach.complete

end ArtinSoluble.P.Boundary
