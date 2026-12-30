import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.OpenRestrict
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.FlatTopology
import Gln.AlgebraicGeometry.Resolution.Isolation.SmoothCenter
import Gln.AlgebraicGeometry.Resolution.Isolation.Step
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingGeom
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingInput
import Gln.AlgebraicGeometry.Resolution.Isolation.VanishingOrderOne
import Gln.AlgebraicGeometry.Resolution.Principalization.CertOpenLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

namespace Isolation

theorem vanishingComapOpen : VanishingComapOpen.{u} := by
  intro W T U T' hT'
  simp only [vanishingRule_apply]
  exact comap_vanishingIdeal_of_isOpenImmersion U.ι T T' hT'

theorem vanishingGeomInput : GeomInput (vanishingRule.{u}) :=
  geomInput_vanishingRule vanishingOrderOneOnDivisor vanishingComapHypersurface vanishingComapOpen

private theorem orderAt_vanishingRule_eq_one :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((vanishingRule W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), Hironaka.orderAt (vanishingRule W T) x = 1 := by
  intro k _ _ W p hp T hirr hsm hcomp x hx
  rw [vanishingRule_apply] at hsm ⊢
  exact orderAt_vanishingIdeal_eq_one p hp T hirr hsm hcomp x hx

private theorem smooth_opens_ι_comp_vanishingRule :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem smooth_vanishingRule_hypersurface :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsSmoothDivisor (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((vanishingRule W T).subschemeι ≫ p) →
        Smooth ((vanishingRule H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS hTH hT
  rw [vanishingRule_apply] at hT ⊢
  exact smooth_vanishingIdeal_comap_subschemeι p U H hH T S hS hTH hT

private theorem smooth_vanishingRule_opens :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((vanishingRule W T).subschemeι ≫ p) →
      Smooth ((vanishingRule U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [vanishingRule_apply] at hT ⊢
  exact smooth_subschemeι_comp_of_eq (U.ι ≫ p)
    (comap_vanishingIdeal_of_isOpenImmersion U.ι T S hS).symm
    (smooth_comap_subschemeι_of_isOpenImmersion U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem vanishingGeomSmoothInput : GeomSmoothInput (vanishingRule.{u}) where
  orderAt_vanishing_eq_one := orderAt_vanishingRule_eq_one
  smooth_opens_ι_comp := smooth_opens_ι_comp_vanishingRule
  smooth_vanishing_hypersurface := smooth_vanishingRule_hypersurface
  smooth_vanishing_opens := smooth_vanishingRule_opens

theorem smoothIsolated_vanishingRule_of_princCert {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : PrincCert W p I m Mem Z) :
    SmoothIsolated (vanishingRule.{u}) W p I m Mem Z :=
  smoothIsolated_of_princCert vanishingGeomInput vanishingGeomSmoothInput h

end Isolation

theorem openImmersionInputs (k : Type u) [Field k] : OpenImmersionInputs.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J hJ
    have : IsOpenImmersion f := hf
    exact NonzeroOnComponents.comap_of_isOpenImmersion hJ f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact Isolation.isOpenImmersion_subschemeMap f D (comapSubscheme f D) (comapSubscheme_comp f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact Isolation.isSmoothDivisor_comap f p D hD

theorem PrincCert.comap_isOpenImmersion {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : PrincCert W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    PrincCert V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.comap_of_isOpenImmersion (openImmersionInputs k) f

end Hironaka

end
