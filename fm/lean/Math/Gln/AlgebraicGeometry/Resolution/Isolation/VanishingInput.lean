import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IdealSheafData
import Gln.AlgebraicGeometry.Resolution.Isolation.Step

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka.Isolation

noncomputable def vanishingRule : VanishingAssignment.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

theorem vanishingRule_apply (X : Scheme.{u}) (T : Closeds ↥X) :
    vanishingRule X T = Scheme.IdealSheafData.vanishingIdeal T := rfl

def VanishingOrderOneOnDivisor : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (U : W.Opens) (D : (U.toScheme).IdealSheafData),
    IsSmoothDivisor (U.ι ≫ p) D →
    ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
      IsGenericPoint y (T : Set ↥(D.subscheme)) →
      (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
      orderAt (vanishingRule D.subscheme T) y = 1

def VanishingComapHypersurface : Prop :=
  ∀ (W : Scheme.{u}) (N : W.IdealSheafData) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (x : ↥(H.subscheme)),
    (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
    (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
    AgreeNear N (vanishingRule W T) ((H.subschemeι ≫ U.ι).base x) →
    AgreeNear ((N.comap U.ι).comap H.subschemeι) (vanishingRule H.subscheme S) x

def VanishingComapOpen : Prop :=
  ∀ (W : Scheme.{u}) (T : Closeds ↥W) (V : W.Opens) (S : Closeds ↥(V.toScheme)),
    (S : Set ↥(V.toScheme)) = V.ι.base ⁻¹' (T : Set ↥W) →
    (vanishingRule W T).comap V.ι = vanishingRule V.toScheme S

def OrderAtLocal : Prop :=
  ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
    AgreeNear I J x → orderAt I x = orderAt J x

private theorem comap_eq_of_le {W : Scheme.{u}} {I J : W.IdealSheafData} {U U' : W.Opens}
    (h : U' ≤ U) (hEq : I.comap U.ι = J.comap U.ι) :
    I.comap U'.ι = J.comap U'.ι := by
  have hι : W.homOfLE h ≫ U.ι = U'.ι := by simp
  rw [← hι, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hEq]

theorem agreeNear_comap_ι (W : Scheme.{u}) (V : W.Opens) (I J : W.IdealSheafData)
    (y : ↥(V.toScheme)) (h : AgreeNear I J (V.ι.base y)) :
    AgreeNear (I.comap V.ι) (J.comap V.ι) y := by
  obtain ⟨U, hU, hEq⟩ := (agreeNear_iff I J (V.ι.base y)).mp h
  refine (agreeNear_iff _ _ _).mpr ⟨V.ι ⁻¹ᵁ U, hU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι V.ι U, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, hEq]

theorem orderAt_comap_ι (W : Scheme.{u}) (V : W.Opens) (I : W.IdealSheafData)
    (y : ↥(V.toScheme)) :
    orderAt (I.comap V.ι) y = orderAt I (V.ι.base y) :=
  Hironaka.orderAt_comap_of_isOpenImmersion V.ι I y

theorem orderAtLocal : OrderAtLocal.{u} := by
  intro W I J x h
  obtain ⟨U, hxU, hEq⟩ := (agreeNear_iff I J x).mp h
  obtain ⟨y, hy⟩ : ∃ y : ↥(U.toScheme), U.ι.base y = x := by
    have hx : x ∈ Set.range ⇑U.ι.base := by simpa using hxU
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy⟩
  rw [← hy, ← orderAt_comap_ι W U I y, ← orderAt_comap_ι W U J y, hEq]

theorem geomInput_vanishingRule_of_orderAtLocal
    (h1 : VanishingOrderOneOnDivisor.{u}) (h2 : VanishingComapHypersurface.{u})
    (h3 : VanishingComapOpen.{u}) (h4 : OrderAtLocal.{u}) :
    GeomInput vanishingRule.{u} :=
  { agreeNear_comap := agreeNear_comap_ι
    agreeNear_trans := by
      intro W I J K x hIJ hJK
      obtain ⟨U1, hx1, e1⟩ := (agreeNear_iff I J x).mp hIJ
      obtain ⟨U2, hx2, e2⟩ := (agreeNear_iff J K x).mp hJK
      exact (agreeNear_iff I K x).mpr
        ⟨U1 ⊓ U2, ⟨hx1, hx2⟩,
          (comap_eq_of_le inf_le_left e1).trans (comap_eq_of_le inf_le_right e2)⟩
    comap_mul := fun W X f I J => Scheme.IdealSheafData.comap_mul_res I J f
    base_comp := fun X Y Z f g x => by simp
    isClosed_support := fun W I => I.support.isClosed
    isClosedEmbedding_subschemeι := fun W I =>
      IsClosedImmersion.isClosedEmbedding (f := I.subschemeι)
    isEmbedding_ι := fun W U => U.ι.isOpenEmbedding.toIsEmbedding
    isOpen_opens := fun W U => U.2
    orderAt_comap := orderAt_comap_ι
    orderAt_congr := h4
    orderAt_vanishing_eq_one := h1
    range_ι := fun W U => by simp
    range_subschemeι := fun W I => by simp
    support_mul := fun W I J => by
      rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup]
    not_subset_support_of_nonzeroOnComponents := fun W I h => (nonzeroOnComponents_iff I).mp h
    support_vanishing := fun W T => by simp [vanishingRule]
    top_mul := fun W I => by simp
    agreeNear_vanishing_restrict := h2
    comap_vanishing := h3 }

theorem geomInput_vanishingRule
    (h1 : VanishingOrderOneOnDivisor.{u}) (h2 : VanishingComapHypersurface.{u})
    (h3 : VanishingComapOpen.{u}) :
    GeomInput vanishingRule.{u} :=
  geomInput_vanishingRule_of_orderAtLocal h1 h2 h3 orderAtLocal

end Hironaka.Isolation
