import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p N₁ N₂ : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W]

variable (R) in
abbrev _root_.ArtinAllFields.Cx.Side.KroneckerData (X : Side p K) := Kron p (deg K) X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ))

def homSpaceRep : GeneralLinearOver K N₁ × GeneralLinearOver K N₂ →* GL (Fin N₂ × Fin N₁) K := MonoidHom.toHomUnits
  ⟨⟨fun γ => kroneckerMap (· * ·) γ.2.val γ.1⁻¹.valᵀ, by simp⟩, by simp [-coe_units_inv, mul_kronecker_mul]⟩

def homVertex (v : Kx N₁ N₂ K) : Kron.LVx K (Fin N₂ × Fin N₁) :=
  (homSpaceRep v.g, .span K {l | ∀ F ∈ v.fl, ∀ x ∈ F.1, of (Function.curry l) *ᵥ x ∈ F.2})

variable {X : Side p K} (κ : X.KroneckerData R) (S : Set (Pl K))

def kernel (N₁ N₂ : ℕ) : Ker N₁ N₂ K R := fun s U => κ.c (Fin N₂ × Fin N₁) (s.map (homVertex ·, 0)) {y | of (Function.curry y) ∈ U}

variable (p) in
def latOne : Subgroup (GA K 1) := (cong p K 1).comap (part Sᶜ)

def zetaOne (la : (Af K)ˣ → R) : R :=
  X.zetaCo S (cong p K 1) (cong p K 1) stdTest (kernel κ 1 1) la
    (fun s (f : GA K 1 → R) => if s.length = 1 then ∑ᶠ x : GA K 1 ⧸ latOne p S, f x.out else 0) [default] fun a => if a ∈ latOne p S then 1 else 0

def boundaryValue (χ la : (Af K)ˣ → R) (x : (Af K)ˣ) : R := eps p .univ R x⁻¹ * zetaOne κ S fun h => la (x * h) * χ h

def KillsJ (la : (Af K)ˣ → W) : Prop := ∀ x h, ∑ᶠ T ∈ 𝒫 S, (-1 : ℤ) ^ T.ncard • la (x * part T h) = 0

end ArtinAllFields.Zeta
