import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.SpectralDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GroundFieldData
noncomputable section
namespace ArtinSoluble.L.Fam
open Z (Reached reached_K)

structure Tower {p : ℕ} [Fact p.Prime] (D : Setting p) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] where
  fam : ∀ L, Reached D.toR L → Z.Family D.B.toZ L Λ
  rank : ∀ L h, (fam L h).N = p
  level : ∀ L h, (fam L h).S₀ = pPlaces p ∪ D.R
  bc : ∀ L h, ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ (fam _ (reached_K _)).pts, x d ≠ 0 →
    x ∈ (fam L h).pts ∧ ∀ᶠ m in NatHyperfilter, ((fam _ (reached_K _)).π x m).IsBC ((fam L h).π x m)
  roots : ∀ (L : LimitField p) h, ∀ w ∉ pPlaces p ∪ D.R,
    Z.RootsPow (w.resDeg L / w.resDeg D.K) ((fam _ (reached_K _)).H w) ((fam L h).H w)
  polarised : ∀ L h, (∀ g ∈ L, D.c * g * D.c⁻¹ ∈ L) → D.c * D.c ∈ L → (fam L h).Polarised D.c
  lims : ∀ L h, ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ (fam L h).pts, x d ≠ 0 →
    ∃ y : Pt p Λ, y.x = x ∧ IsLim D.B D.basic L ((fam L h).π x) (fam L h).S₀ y.C
  interpolates : ∀ L h, Interpolates D.basic.weights (fam L h)
  generic : ∀ L h, ∀ f > 0, ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ (fam L h).pts, x d ≠ 0 → Generic D.B D.basic L ((fam L h).π x) f

variable {J : ArtinGalois.Fam.Base} (B : Base J.p)

def SpectralFunctionsAnalytic : Prop := B.toZ.Fits → ∀ (D : ArtinGalois.Fam.Datum J) c (𝔊 : ArtinGalois.Fam.Loci D c) φ0 (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (L : LimitField J.p),
  (∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) → B.Over L.toSubgroup → (∃ X : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily 𝓕) ∧
    ∀ X : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension, X.IsClassicalPointFamily 𝓕 →
      Interpolates (Basic.weights ⟨J.b, J.κ⟩) X ∧ ∀ π : Z.Form, π.IsUnitaryFormOf φ0 → (∀ v : QPlace, v.char = J.p → π.Unr v) →
        ∃ d ∈ nonZeroDivisors 𝓕.HeckeRingScalarExtension, ∀ x ∈ X.pts, x d ≠ 0 → ∀ e : ℕ,
          (∀ v : QPlace, v.char ≠ J.p → Place.ofQ J.p v ∈ X.S₀ → ∀ᶠ m in NatHyperfilter, ToralAt (X.π x m) v (J.p ^ e)) →
          have := X.isLocalRing
          ∃ y : Pt J.p 𝓕.HeckeRingScalarExtension, y.x = x ∧ IsLim B ⟨J.b, J.κ⟩ L (X.π x) X.S₀ y.C

def ToralOfBC : Prop := ∀ (π π₁ : Z.Form) (n : ℕ) (χ : π.G →* Multiplicative (ZMod n)), π.G ≤ B.E → π.IsBC π₁ →
  (∀ g, χ g = 1 ↔ g.1 ∈ π₁.G) → ∀ v, π₁.Unr v → ToralAt π v n

def SliceLin : Prop := ∀ (Δ : Main.Data J) c (G : Main.Ground Δ c) (M : Model G B), ∃ h : G.fam.HeckeRingScalarExtension, h ≠ 0 ∧
  ∀ b (Sl : ArtinGalois.Fam.Slice G.axis b) [IsLocalRing Sl.Λ], Sl.s h ≠ 0 →
    ∃ T : Tower M.setting Sl.Λ, G.IsPushedForwardFamily (S := M.S) (T.fam _ (reached_K _)) Sl.s {x | Sl.IsFiniteOrderSlicePoint x}

end ArtinSoluble.L.Fam
