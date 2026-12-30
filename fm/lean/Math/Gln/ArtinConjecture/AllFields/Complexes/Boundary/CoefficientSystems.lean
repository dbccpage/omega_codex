import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx
open Kron (Site IsTest IsDist kuhn)
open Zeta (kernel inc Hyp)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)
variable {S S' : Set (Pl K)} (H : Hyp n R X S) (χ : (Af K)ˣ →* Rˣ)

abbrev lcoef := tens (coef S (cong p K n) H.π) (X.ps R S fun _ : Fin 1 => χ)

def middleCoefficients : Submodule R (LA n K → H.W) := (lcoef H χ).comap (LinearMap.pi fun m => (tw R X b m).val • .proj m)

theorem mem_mcoef {k} : k ∈ middleCoefficients b H χ ↔ (fun m => (tw R X b m).val • k m) ∈ lcoef H χ := .rfl

abbrev EndSystem := X.parSys S b H.π χ H.𝓘
abbrev MiddleSystem₂ (S' : Set (Pl K)) := mid X S' b (middleCoefficients b H χ) (X.allow S H.𝓘)
abbrev LeviSystem := lev X (lcoef H χ) (X.allow S H.𝓘)

def toMid (S' : Set (Pl K)) := (EndSystem b H χ).cap (MiddleSystem₂ b H χ S') id (deg K * n) (midCap R X S S' b)
def toLev (S' : Set (Pl K)) := (MiddleSystem₂ b H χ S').map (LeviSystem H χ) (leviVertex₂ b) (count R X S' b)
def toTens := X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ₗ inc (LeviSystem H χ) _

structure Ok (S' : Set (Pl K)) : Prop where
  step : H.Ok χ
  lev : IsLev p S'
  le : S ⊆ S'

variable {W : Type} [AddCommGroup W] [Module R W] (X)

variable (n K R W) in
abbrev ParabolicCoefficientSystem : Type := Sys R (par (endSub n K b)) (SubspaceFlagVertex K (n + 1)) (GA K (n + 1) → W)

variable (R) in
def onTri : Module.End R (Pt (n + 1) (n + 1) K → W) :=
  ⟨⟨{z | z.2 ∈ tri n X b}.indicator, Set.indicator_add _⟩, Set.indicator_const_smul _⟩

def parabolicCorrespondence (Ψ : ParabolicCoefficientSystem n K R b W) : Sys R (par (endSub n K b) × par (endSub n K b)) (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K (n + 1)) (Pt (n + 1) (n + 1) K → W) where
  act γ := Prod.map (γ.1.1 • ·) (γ.2.1 • ·)
  ρ γ h z := X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1) • h (X.mv (γ.1.1, γ.2.1)⁻¹ z)
  sub r := if Shares (r.map pairUp) (endSub n K b, endSub n K b) then (schwartzTensor _ (Ψ.sub [])).map (onTri R X b) else ⊥
  null r := slices ((X.site _ _ R).supp (r.map pairUp)) (Ψ.null (r.map forget))

variable (n) in
abbrev parFund (a : List (Set (GA K (n + 1)))) := (parFib n K b).keep (X.fund (n + 1) (n + 1) a)

variable (S')

def parKer (la : (Af K)ˣ → R) (f : GA K (n + 1) → W) := onTri R X b (X.zetaKernel S' (cong p K _) stdTest la f)

def parPull (la : (Af K)ˣ → R) (Ψ : ParabolicCoefficientSystem n K R b W) : Ψ.Ch →ₗ[R] (parabolicCorrespondence X b Ψ).Ch :=
  Ψ.desc fun s f => (parFib n K b).pull (dimX K (n + 1)) (parFund n X b) (X.zetaLattice S' (cong p K _)) (parabolicCorrespondence X b Ψ).of s (parKer X b S' la f)

abbrev parPush (c : Ker (n + 1) (n + 1) K R) := push (W := W) fun r => onClosed (tri n X b) (c r)

end ArtinAllFields.Bd
