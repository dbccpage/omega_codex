import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.CertifyingExponents

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Model.Over Submodule Topology
open Tiles (Space)
open Fibres.Finer (convex_pos)
open scoped ENNReal

variable {P Q : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {π : Pencils Y}

open FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField
open FormsAsCovers.Tests.Hecke (Good)

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero M] [IsGauss (Fld n)] {c : P → Chain (base n)} {E : AddSubgroup (Exponent (base n))}

variable (c) in
abbrev finites : {p // IsFinite (c p)} → P := Subtype.val

variable (Y c E) in
structure Monomials where
  x : AddChar E (Fn Y)ˣ
  is (φ : E) : IsMonomial Y (fun p => -(c p).val φ) (x φ)

namespace Monomials

def of {m} (f : E →+ X.E m) (h : ∀ p φ, X.val m p (f φ) = -(c p).val φ) : Monomials Y c E :=
  ⟨⟨(monomial Y m <| f ·), by simp [monomial], by simp [monomial]⟩, fun φ => by simpa only [h] using! isMonomial Y m (f φ)⟩

end Monomials

variable (k : IsChains c) (G : Good n M) {φ : Exponent (base n)} {p : P}
include k

theorem convex_val (φ) : IsConvex (fun p => (c p).val φ) ∧ IsConvex fun p => -(c p).val φ := ⟨Divisors.unit_mem (k.unit φ.1), Divisors.unit_mem (neg_mem (k.unit φ.1))⟩

theorem z_of_fast (h : 0 ≤ (c p).val (fast G)) : (c p).z = 0 := (Period.Local.zeros_fieldAnomaly G (k.fixed p)).2.2 (val_anomalyExponent (c p) _ ▸ h)

theorem finite_of_legs (a : 0 ≤ (c p).val (fast G).exponentFieldMirror) (b : 0 ≤ (c p).val (fast G)) : IsFinite (c p) :=
  ⟨z_of_fast k G b, (Chain.fieldMirror_z _).symm.trans ((Period.Local.zeros_fieldAnomaly G (k.fixed p).isFixed_fieldMirror).2.2 (val_fmirror_anomalyExponent (c p) _ ▸ a))⟩

theorem legs_nonneg (h : IsFinite (c p)) : 0 ≤ (c p).val (fast G).exponentFieldMirror ∧ 0 ≤ (c p).val (fast G) :=
  ⟨val_fmirror_anomalyExponent (c p) _ ▸ (Period.Local.zeros_fieldAnomaly G (k.fixed _).isFixed_fieldMirror).2.1 ((Chain.fieldMirror_z _).trans h.2),
    val_anomalyExponent (c p) _ ▸ (Period.Local.zeros_fieldAnomaly G (k.fixed _)).2.1 h.1⟩

theorem over_legs (u : π.u = fun p => -(c p).val (fast G).exponentFieldMirror) (v : π.v = fun p => -(c p).val (fast G)) (l : ∀ p, IsFinite (c p) → π.A p ≤ 0) : π.Over (finites c) where
  poles q := l _ q.2
  off p := by rw [u, v]; exact fun a b => ⟨⟨p, finite_of_legs k G (neg_lt_zero.1 a).le (neg_lt_zero.1 b).le⟩, rfl⟩

end FormsAsCovers.Summit.Far.Wild.Base
