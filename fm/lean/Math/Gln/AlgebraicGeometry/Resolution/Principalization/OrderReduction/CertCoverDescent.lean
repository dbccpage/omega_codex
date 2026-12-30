import Mathlib
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIsoChart
import Gln.AlgebraicGeometry.Resolution.Principalization.CertOpenLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CoverDescent
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Hironaka

variable {A B C : Scheme.{u}}

theorem comap_patchIso_inv (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (patchIso γ W h).inv = J.comap (patchImage γ W h).ι := by
  simp [← patchIso_inv_comp γ W h]

theorem preimage_patchIso_inv (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (patchIso γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (patchImage γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← patchIso_inv_comp γ W h]

theorem patchImage_ι_comp (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (patchImage γ W h).ι ≫ f = (patchIso γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (patchIso_inv_comp_assoc γ W h f).symm

theorem orderCert_exists_openNbhd
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionInputs k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : MaxContactFunctor.IsOpenImmersionAtSource g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (hcert : OrderCert W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      OrderCert V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := exists_patchImage_mem g hg x
  refine ⟨patchImage g U hU, hxU, ?_⟩
  have hres := hcert.restrict (hopen k) U
  have htr := OrderCert.iso_transport_of_eq (patchIso g U hU).symm
    (patchImage_ι_comp g U hU p) hres
  simp only [Iso.symm_hom, comap_patchIso_inv, preimage_patchIso_inv] at htr
  exact htr

def CertGluing : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      OrderCert V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    OrderCert W p N μ Mem Z

theorem orderCert_descend
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionInputs k)
    (hglue : CertGluing.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : MaxContactFunctor.IsOpenImmersionAtSource g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (hcert : OrderCert W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    OrderCert W p N μ Mem Z :=
  hglue k W p N μ Mem Z
    (fun x => orderCert_exists_openNbhd hopen p g hg N μ Mem Z hcert x)

end Hironaka
