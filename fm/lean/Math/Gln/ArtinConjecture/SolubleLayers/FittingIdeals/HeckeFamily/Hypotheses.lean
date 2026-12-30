import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Hypotheses

namespace ArtinSoluble.R

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (Y : Family D)

structure SliceOf where
  X : Slice D
  imports : X.Imports
  f : Y.𝕋W →+* X.Λ
  [isLocalHom : IsLocalHom f]
  H : ∀ w ∉ D.pR, X.H w = (Y.H w).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  Hplus : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.Hplus q = (Y.Hplus q).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  Hminus : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.Hminus q = (Y.Hminus q).map (f.comp (algebraMap Y.𝕋 Y.𝕋W))
  δ : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q = f (algebraMap Y.𝕋 Y.𝕋W (Y.δ q))
  Θ : ∀ t S, D.IsGoodModulus S → X.Θ t false S = Iwasawa.mapCoeff _ f (Y.Θ t S)

attribute [instance] SliceOf.isLocalHom

structure Imports : Prop where
  H_smul : ∀ w ∉ D.pR, ∀ γ ∈ D.kF, Y.H (γ • w) = Y.H w
  central_cont : IsCont Y.𝕋 fun g => (Y.central g : Y.𝕋)
  central_c : ∀ g, Y.central (D.cK g) = (Y.central g)⁻¹
  central_frob : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (Y.central φ : Y.𝕋) = (-1) ^ p * (Y.H w).coeff p
  axis_local : IsLocalHom Y.axis
  H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (Y.H w).map Y.axis = (Y.ind φ).charpolyRev
  ψ_cont : ∀ j, IsCont Y.O fun g : D.GK => (Y.ψ j g : Y.O)
  ψ_c : ∀ j, ∀ g ∈ D.kF, D.act g j = j → Y.ψ (-j) (D.c * g * D.c⁻¹) = (Y.ψ j g)⁻¹
  ψ_distinct : ∀ i j, i ≠ j → ∃ g ∈ D.K1, Y.ψ i g ≠ Y.ψ j g
  slices : ∀ a : Y.𝕋W, a ≠ 0 → ∃ s : SliceOf Y, s.f a ≠ 0

end ArtinSoluble.R
