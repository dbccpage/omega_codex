import Gln.AnabelianGeometry.TeichmullerForms.Moduli.GaloisCurve

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial

structure Slice (k : Type) [Field k] (g : ℕ) (G : Type) [Group G] [Fintype G] where
  n : ℕ
  chart : Chart k g G n
  A : Type
  [commRing : CommRing A]
  [isDomain : IsDomain A]
  [algebra : Algebra k A]
  [smooth : Algebra.Smooth k A]
  centre : A →ₐ[k] k
  restrict : chart.A →ₐ[k] A
  centre_restrict : centre.comp restrict = chart.centre
  coordinate : Fin (3 * g - 3) → A
  etale : (MvPolynomial.aeval (R := k) coordinate).toRingHom.Etale
  node : Fin chart.nodes ↪ Fin (3 * g - 3)
  coordinate_node : ∀ e, coordinate (node e) = restrict (chart.parameter e)
  frame : Fin (3 * g - 3) → Series G n A
  span_frame : .span A (Set.range frame) = (chart.fibre restrict).quadratic
  kodairaSpencer : ∀ i, ∃ (δ : Derivation k A A) (p : A[X]),
    (chart.fibre restrict).Lifts (.id A) δ.toLinearMap.toAddMonoidHom (poly p) ∧ ∀ j,
      δ (coordinate j) = (if i = j then if ∃ e, node e = i then coordinate i else 1 else 0) ∧
      residue (poly p * frame j) = if i = j then (Fintype.card G : A) else 0

attribute [instance] Slice.commRing Slice.isDomain Slice.algebra Slice.smooth

namespace Slice
variable {k : Type} [Field k] {g : ℕ} {G : Type} [Group G] [Fintype G] (S : Slice k g G)

abbrev cover : Cover G S.n S.A := S.chart.fibre S.restrict

abbrev fibre {K : Type} [CommRing K] [Algebra k K] (t : S.A →ₐ[k] K) : Cover G S.n K :=
  S.cover.map (t : S.A →+* K)

def boundary : S.A := ∏ e, S.coordinate (S.node e)

end Slice

structure IsGeneric (k K F : Type) [Field k] [Field K] [Field F] [Algebra k K] [Algebra K F] (g : ℕ) :
    Prop where
  trdeg : Algebra.trdeg k K = (3 * g - 3 : ℕ)
  derivation : ∀ D : Derivation ℤ F F, (∀ c : k, D (algebraMap K F (algebraMap k K c)) = 0) →
    (∀ v : Rigidity.Place K F, ∀ f ∈ v.ring, D f ∈ v.ring) → ∀ a : K, D (algebraMap K F a) = 0

end MainClauses.AnabelianReciprocity.Forms.Moduli
