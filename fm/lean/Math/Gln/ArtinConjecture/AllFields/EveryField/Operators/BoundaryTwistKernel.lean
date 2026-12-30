import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SupportLifting
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernel.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernel.Uniqueness
import Gln.ArtinConjecture.AllFieldsProofs.Operators.CoboundaryDifference.Subtraction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.Assembly
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ValuesOnCycles.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ValuesOnCycles.Equivariance
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A]
namespace Stage.Twist
variable [Algebra ℤ_[p] A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A) {c c' : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A}

theorem exists_pre (N : ℕ) [NeZero N] : ∃ c, τ.IsPre (N := N) c := ⟨_, ValuesOnCycles.isPre_ker τ⟩

variable {τ} in
theorem IsLift.unique (h : τ.IsLift c) (h' : τ.IsLift c') : (site p 𝔰.j k N τ.χ (wild p K)).IsExact (c - c') := by
  obtain ⟨c₀, p₀, e₀⟩ := h.pre
  obtain ⟨c₀', p₀', e₀'⟩ := h'.pre
  have := ThetaMeasures.isTotallyComplex Q K
  exact lift_unique Q.rank 𝔰.prime 𝔰.coprime (ThetaMeasures.Stage.Twist.isNilpotent_p τ) (KernelFaces.cocycle_sub h.toIsCocycle h'.toIsCocycle)
    (ThetaMeasures.CochainDifferenceExact.exact_sub₃ e₀ e₀' (ThetaMeasures.isPre_sub_exact τ N p₀ p₀'))

variable (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
include root

theorem exists_isLift (N : ℕ) [NeZero N] : ∃ c, τ.IsLift (N := N) c := by
  obtain ⟨c₀, hc₀⟩ := exists_pre τ N
  have := ThetaMeasures.isTotallyComplex Q K
  have rootv : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p := fun v => by
    obtain ⟨ζ, hζ⟩ := root
    exact ⟨(𝔰.X.π v).comp (algebraMap K (Af K)) ζ, hζ.map_of_injective ((𝔰.X.π v).comp (algebraMap K (Af K))).injective⟩
  obtain ⟨c, hc, hex⟩ := exists_lift Q.rank 𝔰.prime 𝔰.coprime (ThetaMeasures.Stage.Twist.isNilpotent_p τ) hc₀.toIsCocycle
    (ArtinAllFieldsProofs.BoxDecompositionLift.liftable_of_cut τ hc₀ rootv (ArtinAllFieldsProofs.BoxDecompositionLift.cutProp 𝔰))
  exact ⟨c, ⟨hc, c₀, hc₀, hex⟩⟩

variable (𝔰) in
theorem onCycles : ∃ (w : (Witt p)ˣ) (u : ℕ → ℕ → ℤˣ), ∀ (a b : ℕ) [NeZero a] [NeZero b] (Λ A : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] (τ : 𝔰.Twist Λ A),
    ∀ c c₁ c₂, τ.IsLift c → τ.IsLift c₁ → τ.IsLift c₂ → OnCycles (a := a) (b := b) p 𝔰.j (τ.κ a b ((u a b : ℤ) * w.val ^ (a * b))) c c₁ c₂ := by
  obtain ⟨w, H⟩ := 𝔰.const_J
  choose! u H using H
  refine ⟨w, u, fun a b _ _ => ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ _ τ c c₁ c₂
  exact ValuesOnCycles.onCycles root (H a b)

end ArtinAllFields.EF.Op.Stage.Twist
