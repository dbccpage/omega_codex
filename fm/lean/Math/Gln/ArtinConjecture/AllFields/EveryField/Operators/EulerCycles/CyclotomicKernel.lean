import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.CyclotomicTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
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
  {S : Set (Pl K)} {e : ℕ} {h h' : Mat K N N → 𝕆 O}

variable (O e) in
theorem exists_std : ∃ τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e), IsStd τ := KernelInterpolation.exists_std 𝔰 O e

variable {𝔰} {τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)}

theorem IsStd.isGlobal (std : IsStd τ) (hS : 𝔰.IsModulus S) : τ.IsGlobal S := KernelInterpolation.isGlobal std hS

theorem isCts_theta [Ints p O] (hS : 𝔰.IsModulus S) {𝒱 : Weight N} {w} {h : Mat K N N → O} (m : Ints.e ∘ h ∈ alg 𝔰 S 𝒱 w) {la : (Af K)ˣ → O}
    (sm : ∀ e : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal O ^ e) ∘ la)) (x) :
    IsCts 𝔰 fun y => (la (cl S x y) * h y) • MC.𝕆.of O (cyclotomicTwistIdele p O (part (wild p K)ᶜ (cl S x y))) := KernelInterpolation.isCts_theta hS m sm x

namespace IsCts
variable (ch : IsCts 𝔰 h) (r : List (MatrixSiteVertex k K N))
include ch

theorem red_pre (std : IsStd τ) {c} (hc : τ.IsPre c) : red O e (pre 𝔰 r h) = integ (c r) (red O e ∘ h) := KernelInterpolation.red_pre ch r e τ c std hc
theorem pre_add (ch' : IsCts 𝔰 h') : pre 𝔰 r (h + h') = pre 𝔰 r h + pre 𝔰 r h' := KernelInterpolation.pre_add ch r ch'
theorem pre_smul (a : 𝕆 O) : pre 𝔰 r (a • h) = a * pre 𝔰 r h := KernelInterpolation.pre_smul ch r a
theorem pre_congr (ch' : IsCts 𝔰 h') (eq : red O e ∘ h = red O e ∘ h') : red O e (pre 𝔰 r h) = red O e (pre 𝔰 r h') := by
  obtain ⟨m, -, k⟩ := KernelInterpolation.exists_dist 𝔰 O e r
  rw [k _ ch, k _ ch', eq]

theorem map_pre {O' : Type} [CommRing O'] [ArtinSoluble.CA.IsCNL O'] [ArtinSoluble.PComplete p O'] [Algebra (Witt p) O'] (i : O →+* O') [IsLocalHom i]
    (hi : ∀ x : Witt p, i (algebraMap _ O x) = algebraMap _ O' x) : MC.𝕆.map i (pre 𝔰 r h) = pre 𝔰 r (MC.𝕆.map i ∘ h) := KernelInterpolation.map_pre ch r i hi

end ArtinAllFields.EF.Op.EulerCycleRatio.IsCts
