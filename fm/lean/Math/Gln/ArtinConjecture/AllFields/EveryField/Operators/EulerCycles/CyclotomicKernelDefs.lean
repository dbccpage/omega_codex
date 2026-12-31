import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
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

section
variable (O) (e : ℕ)
def LaurentQuotientRing : Type := 𝕆 O ⧸ (maximalIdeal O ^ e).map (algebraMap O (𝕆 O))
instance : CommRing (LaurentQuotientRing O e) := inferInstanceAs (CommRing (𝕆 O ⧸ _))
def red : 𝕆 O →+* LaurentQuotientRing O e := Ideal.Quotient.mk _
instance : Algebra O⟦X⟧ (LaurentQuotientRing O e) := ((red O e).comp (MC.𝕆.of O)).toAlgebra
instance [Algebra ℤ_[p] O] : Algebra ℤ_[p] (LaurentQuotientRing O e) := ((red O e).comp ((algebraMap O _).comp (algebraMap ℤ_[p] O))).toAlgebra

variable (p) in
def cyclotomicTwistIdele {K : Type} [Field K] [NumberField K] : (Af K)ˣ →* O⟦X⟧ˣ := (MC.onePow O).comp (MC.unitLog₂.comp (eps p .univ ℤ_[p]))
end

variable {𝔰} in
def IsStd {e : ℕ} (τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) : Prop := ∀ x, (τ.ψ x).val = algebraMap _ _ (cyclotomicTwistIdele p O x).val

def IsCts (h : Mat K N N → 𝕆 O) : Prop := (∃ Y, Kron.IsTest (dom p 𝔰.j K N) Y ∧ support h ⊆ Y) ∧ ∀ e, IsLocallyConstant (red O e ∘ h)

def pre (r : List (MatrixSiteVertex k K N)) (h : Mat K N N → 𝕆 O) : 𝕆 O := Classical.epsilon fun Z =>
  ∀ e (τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) c, IsStd τ → τ.IsPre c → red O e Z = integ (c r) (red O e ∘ h)

def theta (S : Set (Pl K)) (la : (Af K)ˣ → O) (x : (Af K)ˣ) (r : List (MatrixSiteVertex k K N)) (h : Mat K N N → O) : 𝕆 O :=
  pre 𝔰 r fun y => (la (cl S x y) * h y) • MC.𝕆.of O (cyclotomicTwistIdele p O (part (wild p K)ᶜ (cl S x y)))

section
variable [Algebra ℤ_[p] O] (X : Side p K) (T S : Set (Pl K)) (δ : Fin N → (Af K)ˣ →* Oˣ) (a : Pl K → ℕ → O) (θ : ((Af K)ˣ → O) → 𝕆 O → Prop)

abbrev ordAt (e : ℕ) : OrdinaryCoefficientSystem N K (O ⧸ maximalIdeal O ^ e) (O ⧸ maximalIdeal O ^ e) :=
  X.ord T (fun i => (Units.map (Ideal.Quotient.mk (maximalIdeal O ^ e)).toMonoidHom).comp (δ i)) ∅ _

inductive Letter (τ : ∀ e, 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) : (∀ e, Module.End (O ⧸ maximalIdeal O ^ e) (ordAt X T δ e).Ch) × O → Prop
  | one : Letter τ 1
  | smul {A} (t : O) : Letter τ A → Letter τ (fun e => Ideal.Quotient.mk (maximalIdeal O ^ e) t • A.1 e, t * A.2)
  | hecke {A} (v n) : v ∉ S → Letter τ A → Letter τ (fun e => Cx.hecke v n _ * A.1 e, a v n * A.2)
  | theta (la t n) (ℓ : ∀ e, LaurentQuotientRing O e →+ O ⧸ maximalIdeal O ^ e) : IsClassFn S la → θ la t → (∀ e x, ℓ e (red O e x) = Ideal.Quotient.mk _ (x.coeff n)) →
    Letter τ (fun e => coeff X S ((τ e).ker X N) ((fun x => red O e (algebraMap O _ (la x))) * (τ e).tame) (ℓ e) _, t.coeff n)

def Occurs : Prop := ∃ (τ : ∀ e, 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)) (n : ℤ), (∀ e, IsStd (τ e)) ∧ ∀ A ∈ AddSubmonoid.closure {A | Letter 𝔰 X T S δ a θ τ A},
  (∀ e, ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, d y = A.1 e z) → A.2 = 0

structure IsClassical (𝒱 : Weight N) (w : P → ℤ) : Prop where
  wild : ∀ v i, ∀ᶠ u in 𝓝 1, δ i (𝔰.X.inc v u) = eps p .univ O (𝔰.X.inc v u) ^ (𝒱.wt (if 𝔰.X.pl v ∈ X.P then i else i.rev) + w v)
  tame : ∀ i, IsLocallyConstant (δ i ∘ part (T \ Cx.wild p K))
end

variable [Ints p O]

variable (p O) in
class IsWittCompatible : Prop where
  eq : ∀ x : Witt p, Ints.e (algebraMap _ O x) = x.1

def evZ (ζ : ℂ_[p]) (s : O⟦X⟧) : ℂ_[p] := ∑' n, Ints.e (s.coeff n) * (ζ - 1) ^ n

def boundaryValueAtZeta (ζ : ℂ_[p]) (x : 𝕆 O) : ℂ_[p] := ArtinSoluble.L.Bdry.val (evZ ζ) (ζ - 1) x

end ArtinAllFields.EF.Op.EulerCycleRatio
