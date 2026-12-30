import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.Main
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
open MC (𝕆 Ints)
open scoped MC
variable [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O]
  [Ints p O] [IsWittCompatible p O] {S : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ}

theorem exists_values (hS : 𝔰.IsModulus S) (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (η : ∀ v, (𝒦 v)ˣ →* Oˣ) (one : ∀ v u, (η v u).val - 1 ∈ maximalIdeal O)
    (wt : ∀ v, ∀ᶠ u in 𝓝 1, Ints.e (η v u).val = (algHom (w ⟨v, ·⟩) u).val) (ω : (P → (Z2 p)ˣ) →* Oˣ) :
    ∃ l ≠ (0 : 𝕆 O), ∃ (C : ℕ → ℂ_[p] → ℂ_[p]) (z : ℕ → (Af K)ˣ), ∀ x r (h : Mat K N N → O), Ints.e ∘ h ∈ alg 𝔰 S 𝒱 w →
      (∀ u y, h ((𝔰.cen u).val • y) = ω u * h y) → ArtinSoluble.L.Bdry.IsOver (l * theta 𝔰 S 1 x r h : 𝕆 O) ∧
      ∀ T, IsVal 𝔰 S 𝒱 w r T → ∀ᶠ n in atTop, ∀ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ (2 * n)) → boundaryValueAtZeta ζ (l * theta 𝔰 S 1 x r h) =
        C n ζ * T ((fun y => evZ ζ (cyclotomicTwistIdele p O (cl S x y)).val * Ints.e (h y)) ∘ ((part (wild p K) (z n)).val • ·)) := by
  obtain ⟨l, C, u, ok⟩ := KernelInterpolation.exists_isUnit_mem_farValueSubmodule hS lop η one wt ω
  obtain ⟨C', z, val⟩ := KernelInterpolation.far_values_interpolation (𝒱 := 𝒱) (w := w) (hS := hS) (l := l) C
  exact ⟨l, u.ne_zero, C', z, fun x r h m ce => val x r h (ok x r h m ce)⟩

end ArtinAllFields.EF.Op.EulerCycleRatio
