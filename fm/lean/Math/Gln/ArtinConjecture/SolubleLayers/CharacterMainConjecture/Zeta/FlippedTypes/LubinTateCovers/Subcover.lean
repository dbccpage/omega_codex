import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]

structure Bridge (U : Unr p f K₀) (C : Rec.Cover p K₀ Unit) (L : P.Cover B f κ) (n : ℕ) where
  c : ℂ_[p] →+* Ω
  norm_c : ∀ a, ‖c a‖ = ‖a‖
  o : WittVector p κ →+* K₀
  e_o : ∀ r a, c (U.e r (o a)) = B.type L.τ₀ r a
  onto : ∀ c, ‖c‖ ≤ 1 → ∃ a, o a = c
  x : C.X →+ L.X
  inj : Injective x
  ξ : C.X
  x_ξ : x ξ = L.ξ
  smul : ∀ a y, x (o a • y) = a • x y
  T_eq : ∀ y l, c (C.D.T y () (Rec.ppow p l)) = B.tm n (P.Phase.frobeniusZPow p l (L.c (x y)))
  q_eq : ∀ j y, B.Log f n j (L.c (x y)) = p ^ (j / f) * c (C.q (U.e j) y)
  base : C.IsBase (fun _ => U.e n) ξ
  pts : ∀ l ω, IsOfFinOrder ω → ∃ y, L.c (x y) = P.Phase.frobeniusZPow p l (L.c L.ξ) * ω

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
