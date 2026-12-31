import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Polynomial

structure Chart (k : Type) [Field k] (g : ℕ) (G : Type) [Group G] [Fintype G] (n : ℕ) where
  A : Type
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [algebra : Algebra k A]
  [smooth : Algebra.Smooth k A]
  centre : A →ₐ[k] k
  cover : Cover G n A
  simple : ℕ
  nodes : ℕ
  branchPoint : Fin simple → A
  nodePoint : Fin nodes → A
  parameter : Fin nodes → A
  index : Fin nodes → ℕ
  index_pos : ∀ e, 0 < index e
  centre_parameter : ∀ e, centre (parameter e) = 0
  etale : (MvPolynomial.aeval (R := k) (Sum.elim branchPoint (Sum.elim nodePoint parameter))).toRingHom.Etale
  isCoprime : Pairwise (Function.onFun IsCoprime (Sum.elim (fun j => X - C (branchPoint j))
    fun e => (X - C (nodePoint e)) ^ 2 - C (parameter e ^ index e)))
  isStable : cover.IsStable g ((∏ j, (X - C (branchPoint j))) *
    ∏ e, ((X - C (nodePoint e)) ^ 2 - C (parameter e ^ index e)))
  isUniversal : cover.IsUniversal k

attribute [instance] Chart.commRing Chart.isDomain Chart.algebra Chart.smooth

namespace Chart
variable {k : Type} [Field k] {g : ℕ} {G : Type} [Group G] [Fintype G] {n : ℕ} (U : Chart k g G n)

abbrev Index := Fin U.simple ⊕ Fin U.nodes ⊕ Fin U.nodes

def coordinate : U.Index → U.A := Sum.elim U.branchPoint (Sum.elim U.nodePoint U.parameter)

def branchPolynomial : U.A[X] := (∏ j, (X - C (U.branchPoint j))) *
  ∏ e, ((X - C (U.nodePoint e)) ^ 2 - C (U.parameter e ^ U.index e))

def boundary : U.A := ∏ e, U.parameter e

abbrev fibre {K : Type} [CommRing K] [Algebra k K] (t : U.A →ₐ[k] K) : Cover G n K :=
  U.cover.map (t : U.A →+* K)

end Chart

structure Trait (k : Type) [Field k] where
  O : Type
  K : Type
  [commRing : CommRing O]
  [isDomain : IsDomain O]
  [valuationRing : ValuationRing O]
  [field : Field K]
  [isAlgClosed : IsAlgClosed K]
  [charZero : CharZero K]
  [algebra : Algebra k O]
  [fractionAlgebra : Algebra O K]
  [fieldAlgebra : Algebra k K]
  [isScalarTower : IsScalarTower k O K]
  [isFractionRing : IsFractionRing O K]
  special : O →ₐ[k] k
  [isLocalHom : IsLocalHom (special : O →+* k)]

attribute [instance] Trait.commRing Trait.isDomain Trait.valuationRing Trait.field Trait.isAlgClosed
  Trait.charZero Trait.algebra Trait.fractionAlgebra Trait.fieldAlgebra Trait.isScalarTower
  Trait.isFractionRing Trait.isLocalHom

end MainClauses.AnabelianReciprocity.Forms.Moduli
