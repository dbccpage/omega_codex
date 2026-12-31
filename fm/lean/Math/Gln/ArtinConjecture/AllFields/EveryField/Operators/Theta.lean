import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundaryTwistKernel
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaFace.MultiplicativeIntegrals
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaZeta.TwistedClassFunction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernel.Basic
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaKernelChangeOfRings.Kernel
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaKappaNaturality.ProductDistributions
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ThetaKappaNaturality.LocalKappa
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
variable [Algebra ℤ_[p] A] {𝔰 : Stage Q K F} (τ : 𝔰.Twist Λ A) (X : Side p K) {S : Set (Pl K)}

variable (N) in
theorem isZeta (h : τ.IsGlobal S) {la : (Af K)ˣ → A} (hl : IsClassFn S la) : IsZeta X S τ.χ (τ.ker X N) (la * τ.tame) := by
  have nil : IsNilpotent (p : A) := ThetaMeasures.Stage.Twist.isNilpotent_p τ
  have : Fact 𝔰.j.Prime := ⟨𝔰.prime⟩
  exact ⟨ThetaMeasures.TwistedClassFunction.isLev τ h, nil, KernelFaces.toKer_cocycle X nil h.lt (Classical.epsilon_spec (τ.exists_isLift X.mu N)).toIsCocycle,
    ThetaMeasures.TwistedClassFunction.isTwFn τ h hl⟩

section
variable (a b) {ω ω' : (Af K)ˣ →* A} (h : IsLocallyConstant (ω ∘ 𝔰.cen)) (h' : IsLocallyConstant (ω' ∘ 𝔰.cen))

include X h h' in
theorem isUnit_faceUnit : IsUnit (τ.faceUnit a b ω ω') := by
  obtain ⟨ζ, hζ⟩ := X.mu
  have rv : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p := fun v =>
    ⟨_, hζ.map_of_injective (f := (𝔰.X.π v).comp (algebraMap K (Af K))) (RingHom.injective _)⟩
  have e : τ.faceUnit a b ω ω' = integ (kappaAll F a b τ.𝔟 τ.s)
      fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => ω (𝔰.cen (Prod.fst ∘ z)) * ω' (𝔰.cen (Prod.snd ∘ z)) := by
    simp only [Stage.Twist.faceUnit, Stage.Twist.κ, map_one, one_smul, integ]
    rfl
  have sm : IsLocallyConstant fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => ω (𝔰.cen (Prod.fst ∘ z)) * ω' (𝔰.cen (Prod.snd ∘ z)) :=
    (h.comp_continuous (show Continuous fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.fst ∘ z from continuous_pi fun v => (continuous_apply v).fst)).comp₂
      (h'.comp_continuous (show Continuous fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.snd ∘ z from continuous_pi fun v => (continuous_apply v).snd)) (· * ·)
  have cen_mul : ∀ z w : P → (Z2 p)ˣ, 𝔰.cen (z * w) = 𝔰.cen z * 𝔰.cen w := fun z w => by
    simp [Stage.cen, Finset.prod_mul_distrib, map_mul]
  have cen_one : 𝔰.cen 1 = 1 := by simp [Stage.cen]
  rw [e]
  refine ArtinAllFieldsProofs.MultiplicativeIntegralUnit.isUnit_integ_of_mul (isUnitDist_kappaAll Q F a b τ.𝔟 τ.s rv) sm ?_ fun z w => ?_
  · rw [show (Prod.fst ∘ (1 : P → (Z2 p)ˣ × (Z2 p)ˣ)) = 1 from rfl, show (Prod.snd ∘ (1 : P → (Z2 p)ˣ × (Z2 p)ˣ)) = 1 from rfl,
      cen_one, map_one, map_one, one_mul]
  · rw [show Prod.fst ∘ (z * w) = (Prod.fst ∘ z) * (Prod.fst ∘ w) from rfl, show Prod.snd ∘ (z * w) = (Prod.snd ∘ z) * (Prod.snd ∘ w) from rfl,
      cen_mul, cen_mul, map_mul, map_mul, mul_mul_mul_comm]

include X in
theorem faceUnit_swap : ∃ u : ℤˣ, ∀ ω ω' : (Af K)ˣ → A, IsLocallyConstant (ω ∘ 𝔰.cen) → IsLocallyConstant (ω' ∘ 𝔰.cen) →
    τ.faceUnit b a ω' ω = u • τ.faceUnit a b ω ω' := by
  obtain ⟨ζ, hζ⟩ := X.mu
  have rv : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p := fun v =>
    ⟨_, hζ.map_of_injective (f := (𝔰.X.π v).comp (algebraMap K (Af K))) (RingHom.injective _)⟩
  obtain ⟨u, hu⟩ := kappaAll_swap Q F a b τ.𝔟 τ.s rv
  refine ⟨u, fun ω ω' h h' => ?_⟩
  have sm : IsLocallyConstant fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => ω (𝔰.cen (Prod.fst ∘ z)) * ω' (𝔰.cen (Prod.snd ∘ z)) :=
    (h.comp_continuous (show Continuous fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.fst ∘ z from continuous_pi fun v => (continuous_apply v).fst)).comp₂
      (h'.comp_continuous (show Continuous fun z : P → (Z2 p)ˣ × (Z2 p)ˣ => Prod.snd ∘ z from continuous_pi fun v => (continuous_apply v).snd)) (· * ·)
  simp only [Stage.Twist.faceUnit, Stage.Twist.κ, map_one, one_smul, integ]
  refine Eq.trans ?_ (ArtinAllFieldsProofs.MultiplicativeIntegralUnit.integ_units_smul u hu sm)
  exact congrArg (integ (kappaAll F b a τ.𝔟 τ.s)) (funext fun z => mul_comm _ _)
end

variable {Λ' A' : Type} [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ'] [Algebra (Witt p) Λ']
  [CommRing A'] [Algebra Λ' A'] [Algebra ℤ_[p] A'] (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] (φ : A →+* A') (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x))
include comm

variable (N) in
theorem ker_map (τ' : 𝔰.Twist Λ' A') (s : τ.s = τ'.s) (e : ∀ v u, φ (τ.ψ (𝔰.X.inc v u)) = τ'.ψ (𝔰.X.inc v u)) (h : 𝔰.IsModulus S) :
    φ.toMonoidHom.comp τ.χ = τ'.χ ∧ (zetaSite N X S τ'.χ).IsExact ((φ ∘ τ.ker X N ·) - τ'.ker X N) := by
  have hχ : φ.toMonoidHom.comp τ.χ = τ'.χ := ThetaMeasures.chi_map τ τ' φ e
  refine ⟨hχ, ?_⟩
  have : Fact 𝔰.j.Prime := ⟨𝔰.prime⟩
  have : NeZero 𝔰.j := ⟨𝔰.prime.ne_zero⟩
  have hc := Classical.epsilon_spec (exists_isLift τ X.mu N)
  have hc' := Classical.epsilon_spec (exists_isLift τ' X.mu N)
  have nil := ThetaMeasures.Stage.Twist.isNilpotent_p τ
  have nil' := ThetaMeasures.Stage.Twist.isNilpotent_p τ'
  have hZ : φ.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] A' := ThetaMeasures.ringHom_padicInt_unique_of_isNilpotent nil' _ _
  have hL := ThetaMeasures.isLift_map φ₀ φ comm τ τ' e hc
  obtain ⟨b, hb, eb⟩ := KernelFaces.toKer_exact X nil' h.lt hL.1.1 hc'.1.1 (hL.unique hc')
  refine ⟨b, hb, fun s U a t => ?_⟩
  rw [← eb s U a t, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  exact congrArg (· - _) (ThetaMeasures.toKer_map φ X hZ nil h.lt hc.1.1 s t)

variable (F a b) in
theorem _root_.ArtinAllFields.EF.Op.kappaAll_map (Q : Quad p k 𝔈) (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p) (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (𝔟' : ∀ v, Bd Λ' A' (𝒦 v)) (s)
    (e : ∀ v (u : (𝒦 v)ˣ), ‖u.val‖ = 1 → φ ((𝔟 v).char u) = (𝔟' v).char u) {U} (h : IsClopen U) : φ (kappaAll F a b 𝔟 s U) = kappaAll F a b 𝔟' s U := by
  have hA := ThetaMeasures.ThetaMap.kappaAll_spec Q F a b root 𝔟 s
  have d : Kron.IsDist .univ fun U => φ (kappaAll F a b 𝔟 s U) := hA.1.map φ.toAddMonoidHom
  have pr : ∀ U : P → Set _, (∀ v, IsClopen (U v)) →
      φ (kappaAll F a b 𝔟 s (Set.univ.pi U)) = ∏ v, (𝔟' v).φ (kappa (F v) s a b (𝔟' v).S (𝔟' v).Λ₀ (U v)) := fun U hU => by
    rw [hA.2 U hU, map_prod]
    exact Finset.prod_congr rfl fun v _ => ThetaMeasures.ThetaMap.kappa_bd_map Q (F v) s a b (root v) φ₀ φ comm (𝔟 v) (𝔟' v) (e v) (U v)
  have hB := Classical.epsilon_spec (p := fun κ : Set (P → _) → A' => Kron.IsDist .univ κ ∧ ∀ U : P → Set _, (∀ v, IsClopen (U v)) →
    κ (Set.univ.pi U) = ∏ v, (𝔟' v).φ (kappa (F v) s a b (𝔟' v).S (𝔟' v).Λ₀ (U v))) ⟨_, d, pr⟩
  exact ThetaMeasures.ThetaMap.pi_ext d hB.1 (fun U hU => (pr U hU).trans (hB.2 U hU).symm) h

end ArtinAllFields.EF.Op.Stage.Twist
