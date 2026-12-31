import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Basic
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower
import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank
import Gln.GaussianModel.Ramanujan.Pigeonhole.Defs
noncomputable section
namespace GaussianCohomology
open Filter Topology GaussianFoundations.Laurent
open RamanujanBound (IsHard)
variable {k R R' R'' : Type} [CommRing k] [OpField R] [OpField R'] [OpField R''] [Algebra k R]

variable (k) in
abbrev algebraAlong (φ : R →ₒ R') : Algebra k R' :=
  (φ.toRingHom.comp (algebraMap k R)).toAlgebra' fun c _ => (φ.apart (.of_fixed (RamanujanBound.smul_algebraMap · c))).commute

variable (k) in
abbrev Ext.ofOpHom (φ : R →ₒ R') : Ext k R := letI := algebraAlong k φ; ⟨φ, fun _ => rfl⟩

variable [Algebra k R'] [Algebra k R'']

namespace Emb
variable (φ : R →ₒ[k] R')
theorem injective : Function.Injective φ := φ.toOpHom.injective
@[fun_prop] theorem continuous : Continuous φ := φ.toOpHom.continuous
@[simp] theorem lies_iff {S} {x : R} : Lies S (φ x) ↔ Lies S x := φ.toOpHom.lies_iff
@[simp] theorem apart_iff {γ : Type*} [MulAction GaussianFoundations.Laurent.Sym γ] {x : R} {z : γ} : φ x ⫫ z ↔ x ⫫ z := φ.toOpHom.apart_iff
include φ in
theorem isHard [IsHard (lin R)] : IsHard (lin R') := .map φ.toLin.toEmb
end Emb

instance [IsHard (lin R)] (E : Ext k R) : IsHard (lin E) := E.emb.isHard

instance (priority := 90) instAlgebraAlgClosure : Algebra k (AlgClosure R) := algebraAlong k (AlgClosure.emb R)
instance instIsHardLinAlgClosure [IsHard (lin R)] : IsHard (lin (AlgClosure R)) := .map (AlgClosure.emb R).toLin.toEmb
instance instIsScalarTowerAlgClosure {K : Type} [CommRing K] [Algebra k K] [Algebra K R] [IsScalarTower k K R] : IsScalarTower k K (AlgClosure R) :=
  .of_algebraMap_eq fun c => congrArg (AlgClosure.emb R) (IsScalarTower.algebraMap_apply k K R c)

variable (k R) in
def toClosure : R →ₒ[k] AlgClosure R := ⟨AlgClosure.emb R, fun _ => rfl⟩

variable (k) in
def galois (g : AbsGal R) : AlgClosure R →ₒ[k] AlgClosure R := ⟨AlgClosure.action R g, fun _ => (AlgClosure.galois R).fixes g _⟩

theorem toClosure_apply (x : R) : toClosure k R x = AlgClosure.emb R x := rfl
theorem galois_apply (g : AbsGal R) (x) : galois k g x = AlgClosure.action R g x := rfl
@[simp] theorem galois_one : galois k (1 : AbsGal R) = .id k _ := Emb.ext (AlgClosure.action R).one_apply
theorem galois_mul (g h : AbsGal R) : galois k (g * h) = (galois k g).comp (galois k h) := Emb.ext ((AlgClosure.action R).mul_apply g h)
@[simp] theorem galois_toClosure (g : AbsGal R) (x) : galois k g (toClosure k R x) = toClosure k R x := (AlgClosure.galois R).fixes g x
@[simp] theorem galois_comp_toClosure (g : AbsGal R) : (galois k g).comp (toClosure k R) = toClosure k R := Emb.ext (galois_toClosure g)
@[fun_prop] theorem continuous_galois (x : AlgClosure R) : Continuous fun g => galois k g x := (AlgClosure.action R).continuous x
theorem mem_range_toClosure {x} : x ∈ Set.range (toClosure k R) ↔ ∀ g, galois k g x = x := (AlgClosure.galois R).mem_range
theorem toClosure_surjective [AlgClosed R] : Function.Surjective (toClosure k R) := (AlgClosure.galois R).isGalois.surjective

namespace Emb
variable (φ : R →ₒ[k] R')

theorem exists_lift [AlgClosed R'] : ∃ ψ : AlgClosure R →ₒ[k] R', ψ.comp (toClosure k R) = φ :=
  let ⟨ψ, e⟩ := (AlgClosure.galois R).isGalois.exists_lift φ.toOpHom
  ⟨⟨ψ, fun c => (DFunLike.congr_fun e _).trans (φ.commutes' c)⟩, Emb.ext fun x => (DFunLike.congr_fun e x :)⟩

def closure : AlgClosure R →ₒ[k] AlgClosure R' := ((toClosure k R').comp φ).exists_lift.choose
@[simp] theorem closure_comp : φ.closure.comp (toClosure k R) = (toClosure k R').comp φ := ((toClosure k R').comp φ).exists_lift.choose_spec
@[simp] theorem closure_toClosure (x) : φ.closure (toClosure k R x) = toClosure k R' (φ x) := DFunLike.congr_fun φ.closure_comp x

theorem exists_galois {σ τ : AlgClosure R →ₒ[k] R'} (e : τ.comp (toClosure k R) = σ.comp (toClosure k R)) : ∃ g, τ = σ.comp (galois k g) :=
  let ⟨g, h⟩ := (AlgClosure.galois R).conjugate σ.toOpHom τ.toOpHom (congrArg toOpHom e); ⟨g, Emb.ext fun x => (DFunLike.congr_fun h x :)⟩
end Emb

variable {ι : Type} [Countable ι] (U : Ultrafilter ι)

instance (priority := 90) instAlgebraUltraPower : Algebra k (UltraPower R U) := algebraAlong k (UltraPower.diag U)
instance instIsHardLinUltraPower [IsHard (lin R)] : IsHard (lin (UltraPower R U)) := .map (UltraPower.diag (F := R) U).toLin.toEmb
instance instIsScalarTowerUltraPower {K : Type} [CommRing K] [Algebra k K] [Algebra K R] [IsScalarTower k K R] : IsScalarTower k K (UltraPower R U) :=
  .of_algebraMap_eq fun c => congrArg (UltraPower.diag U) (IsScalarTower.algebraMap_apply k K R c)

variable (k R) in
def toUltraPower : R →ₒ[k] UltraPower R U := ⟨UltraPower.diag U, fun _ => rfl⟩

variable (k R) in
def ultraMk : (ι → R) →ₐ[k] UltraPower R U := ⟨UltraPower.mk U, fun _ => rfl⟩

theorem toUltraPower_apply (x : R) : toUltraPower k R U x = UltraPower.diag U x := rfl
theorem ultraMk_apply (x : ι → R) : ultraMk k R U x = UltraPower.mk U x := rfl
@[simp] theorem ultraMk_const (x : R) : ultraMk k R U (fun _ => x) = toUltraPower k R U x := rfl

namespace Emb
variable (φ : R →ₒ[k] R')
def ultraPower : UltraPower R U →ₒ[k] UltraPower R' U :=
  ⟨UltraPower.map U φ.toOpHom, fun c => (UltraPower.map_diag ..).trans (congrArg _ (φ.commutes' c))⟩
@[simp] theorem ultraPower_mk (x : ι → R) : φ.ultraPower U (ultraMk k R U x) = ultraMk k R' U fun i => φ (x i) := UltraPower.map_mk ..
@[simp] theorem ultraPower_comp : (φ.ultraPower U).comp (toUltraPower k R U) = (toUltraPower k R' U).comp φ :=
  Emb.ext (UltraPower.map_diag φ.toOpHom)
end Emb

variable (R) in
abbrev Sat : Type := UltraPower R (hyperfilter ℕ)

variable (k R) in
abbrev toSat : R →ₒ[k] Sat R := toUltraPower k R _

end GaussianCohomology
