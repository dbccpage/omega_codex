import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.SatoTate.Hypotheses
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule

set_option autoImplicit false

noncomputable section

open scoped NumberField
open IsDedekindDomain NumberField DworkFamily.St Polynomial

namespace ArtinAllFieldsProofs.SatoTateObjects

open ArtinAllFieldsProofs.ST
open scoped Classical

abbrev PadicTateModule {K : Fld} (E : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] : Type := TateModule p (Pts E)

def tateModuleAction {K : Fld} (E : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (g : Gal K) :
    PadicTateModule E p →ₗ[ℤ_[p]] PadicTateModule E p where
  toFun x := ⟨fun k => act E g ((x : ℕ → Pts E) k), fun k =>
    ⟨by rw [← map_zsmul, (x.2 k).1, map_zero], by rw [← map_zsmul, (x.2 k).2]⟩⟩
  map_add' x y := Subtype.ext (funext fun k => map_add (act E g) _ _)
  map_smul' a x := Subtype.ext (funext fun k => map_zsmul (act E g) _ _)

def tateModuleMatrix {K : Fld} (E : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (g : Gal K) : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
  if h : Nonempty (Module.Basis (Fin 2) ℤ_[p] (PadicTateModule E p)) then LinearMap.toMatrix h.some h.some (tateModuleAction E p g) else 1

def padicIntToPadicAlgCl (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Ql p := (algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom

def firstCohomologyMatrix {K : Fld} (E : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (g : Gal K) : Matrix (Fin 2) (Fin 2) (Ql p) :=
  (((tateModuleMatrix E p g).map (padicIntToPadicAlgCl p))⁻¹).transpose

def symPow {R : Type} [CommRing R] (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun a b => ((C (M 0 0) + C (M 1 0) * X) ^ (n - b.val) * (C (M 0 1) + C (M 1 1) * X) ^ b.val).coeff a.val

def toGL {N : ℕ} {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) : GL (Fin N) R :=
  if h : IsUnit A.det then Matrix.GeneralLinearGroup.mk'' A h else 1

def symPowerFirstCohomology {K : Fld} (E : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (n : ℕ) : Rep p (n + 1) :=
  fun g => if hg : g ∈ Gal K then toGL (symPow n (firstCohomologyMatrix E p ⟨g, hg⟩)) else 1

def wtSym {K : Fld} (p : ℕ) [Fact p.Prime] (n : ℕ) : (K →+* Ql p) → Fin (n + 1) → ℤ := fun _ j => -(j.val : ℤ)

end ArtinAllFieldsProofs.SatoTateObjects
