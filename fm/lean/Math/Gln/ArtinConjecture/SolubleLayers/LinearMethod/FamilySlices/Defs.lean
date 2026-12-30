import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BaseChange.Measures
noncomputable section
namespace ArtinSoluble.L
open IsLocalRing

structure Cut {p : ℕ} [Fact p.Prime] {D : R.Setting p} (Y : R.Family D) (X : R.Slice D) where
  f : Y.𝕋W →+* X.Λ
  [f_local : IsLocalHom f]
  H : ∀ w, X.H w = (Y.H w).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  Hplus : ∀ q, X.Hplus q = (Y.Hplus q).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  Hminus : ∀ q, X.Hminus q = (Y.Hminus q).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  δ : ∀ q, X.δ q = f (algebraMap Y.𝕋 Y.𝕋W (Y.δ q))
  laws : Main.SliceFamilyLaws X
  mu : ∃ ζ : X.Λ, IsPrimitiveRoot ζ p
  a : Iwasawa Y.O D.W →+* X.Λbar
  [a_local : IsLocalHom a]
  a_axis : ∀ t, Ideal.Quotient.mk X.𝔓 (f (algebraMap Y.𝕋 Y.𝕋W t)) = a (Y.axis t)
  a_of : ∀ w, a (Iwasawa.of Y.O w) = X.axis₀ (D.θ₀ w)
  a_O : ∀ o ∈ maximalIdeal Y.O, a (algebraMap _ _ o) = 0
  a_ψ : ∀ j, ∀ g ∈ D.kF, D.act g j = j → a (algebraMap Y.O _ (Y.ψ j g)) = 1

attribute [instance] Cut.f_local Cut.a_local

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

structure Model.Slices (M : Model G B) where
  X₀ : R.Slice M.setting.toR
  cut₀ : Cut M.Y X₀
  𝒯 : Fam.Tower M.setting X₀.Λ
  X : R.Slice M.setting.toR
  [principal : X.Principal]
  cut : Cut M.Y X
  E : X₀.Ext X
  inj : Function.Injective E.f
  f_eq : cut.f = E.f.comp cut₀.f
  a_eq : cut.a = E.bar.comp cut₀.a
  b : ArtinGalois.Fam.FiniteOrderDiamondBase G.D c
  Sl : ArtinGalois.Fam.Slice G.axis b
  e : Sl.Λ ≃+* X₀.Λ
  e_s : ∀ t, e (Sl.s (M.eW t)) = cut₀.f t
  e_P : ∀ x, e x ∈ X₀.𝔓 ↔ x ∈ Sl.P
  δ_pow : ∀ d, b.δ d ^ J.p ^ X₀.n = 1
  fake : G.IsPushedForwardFamily (S := M.S) (𝒯.fam _ (Z.reached_K _)) (e.toRingHom.comp Sl.s) {x | Sl.IsFiniteOrderSlicePoint (x.comp e.toRingHom)}

attribute [instance] Model.Slices.principal

end ArtinSoluble.L
