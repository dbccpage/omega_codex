import Gln.GaussianModel.Ramanujan.Variety.Cohomology
import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

namespace RamanujanBound.Variety
variable {k : Type} [CommRing k] (X : Variety k)

class IsSmooth : Prop where
  out : X.SmoothAlong ⊥

def PureDim (d : ℕ) : Prop := ∀ x : X.Point, IsMin x → x.dim = d

structure VeryAmple (h : X.G) : Prop where
  polarises : X.Polarises h
  deg_eq {n : ℕ} : 0 < n → X.deg (n • h) = X.deg h ^ n
  good {n : ℕ} : 0 < n → X.O.Good (n • h)

end RamanujanBound.Variety

namespace GaussianCohomology
open Filter Topology GaussianFoundations.Laurent

class Neumann (R : Type) [Ring R] [Norm R] : Prop where
  norm_one : ‖(1 : R)‖ = 1
  eq_zero {x : R} : ‖x‖ = 0 → x = 0
  add_le (x y : R) : ‖x + y‖ ≤ ‖x‖ + ‖y‖
  mul_le_left (x y : R) : ‖x * y‖ ≤ ‖x‖
  mul_le_right (x y : R) : ‖x * y‖ ≤ ‖y‖
  add {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → ‖e + f‖ = ‖e‖ + ‖f‖
  regular (x : R) : ∃ y, x * y * x = x
  prime {x y : R} : x ≠ 0 → y ≠ 0 → ∃ θ, x * θ * y ≠ 0
  complete (x : ℕ → R) : (∀ n, ‖x (n + 1) - x n‖ ≤ 2⁻¹ ^ n) → ∃ y, Tendsto (fun n => ‖x n - y‖) atTop (𝓝 0)

instance (priority := 90) (R : Type) [OpField R] : Neumann R where
  norm_one := OpField.norm_one
  eq_zero := norm_eq_zero.1
  add_le := norm_add_le
  mul_le_left := rank_mul_le_left
  mul_le_right := rank_mul_le_right
  add := rank_add
  regular := OpField.regular
  prime {x y} a b := (exists_rank_mul x y).imp fun _ h => norm_ne_zero_iff.1 (by simp [h, a, b])
  complete x h := (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := x) 2⁻¹ 1 (by norm_num) fun n => by
    simpa only [dist_eq_norm', one_mul] using h n)).imp fun _ => tendsto_iff_norm_sub_tendsto_zero.1

structure Emb (k R R' : Type) [CommRing k] [OpField R] [OpField R'] [Algebra k R] [Algebra k R'] extends OpHom R R' where
  commutes' (c : k) : toOpHom (algebraMap k R c) = algebraMap k R' c

@[inherit_doc] scoped notation:25 R " →ₒ[" k "] " R' => Emb k R R'

namespace Emb
variable {k R R' R'' : Type} [CommRing k] [OpField R] [OpField R'] [OpField R''] [Algebra k R] [Algebra k R'] [Algebra k R'']

instance instFunLike : FunLike (R →ₒ[k] R') R R' := ⟨fun φ => φ.toOpHom, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact DFunLike.coe_injective h⟩

instance : AlgHomClass (R →ₒ[k] R') k R R' where
  map_add φ := map_add φ.toOpHom
  map_zero φ := map_zero φ.toOpHom
  map_mul φ := map_mul φ.toOpHom
  map_one φ := map_one φ.toOpHom
  commutes φ := φ.commutes'

variable (φ : R →ₒ[k] R') (ψ : R' →ₒ[k] R'')

def alg : R →ₐ[k] R' := ⟨φ.toRingHom, φ.commutes'⟩

variable (k R) in
protected def id : R →ₒ[k] R := ⟨.id R, fun _ => rfl⟩

def comp (ψ : R' →ₒ[k] R'') (φ : R →ₒ[k] R') : R →ₒ[k] R'' :=
  ⟨ψ.toOpHom.comp φ.toOpHom, fun c => (congrArg ψ.toOpHom (φ.commutes' c)).trans (ψ.commutes' c)⟩

def restrict (k₀ : Type) [CommRing k₀] [Algebra k₀ k] [Algebra k₀ R] [Algebra k₀ R'] [IsScalarTower k₀ k R] [IsScalarTower k₀ k R'] : R →ₒ[k₀] R' :=
  ⟨φ.toOpHom, (φ.alg.restrictScalars k₀).commutes⟩

@[ext] theorem ext {φ ψ : R →ₒ[k] R'} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h
@[simp] theorem coe_toOpHom : ⇑φ.toOpHom = φ := rfl
@[simp] theorem coe_alg : ⇑φ.alg = φ := rfl
@[simp] theorem rank_map (x : R) : ‖φ x‖ = ‖x‖ := φ.norm_map' x
@[simp] theorem map_copy (g : GaussianFoundations.Laurent.Sym) (x : R) : φ (g • x) = g • φ x := φ.map_smul' g x
@[simp] theorem id_apply (x : R) : Emb.id k R x = x := rfl
@[simp] theorem comp_apply (x : R) : ψ.comp φ x = ψ (φ x) := rfl
@[simp] theorem alg_id : (Emb.id k R).alg = .id k R := rfl
@[simp] theorem alg_comp : (ψ.comp φ).alg = ψ.alg.comp φ.alg := rfl

end Emb

structure Ext (k R : Type) [CommRing k] [OpField R] [Algebra k R] where
  {carrier : Type}
  [field : OpField carrier]
  [algebra : Algebra k carrier]
  emb : R →ₒ[k] carrier

attribute [instance] Ext.field Ext.algebra

instance {k R : Type} [CommRing k] [OpField R] [Algebra k R] : CoeSort (Ext k R) Type := ⟨Ext.carrier⟩

end GaussianCohomology
