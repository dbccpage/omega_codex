import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Purity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.Defs
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
open G (rk deg)
open G.Can (BundledLayer)
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

variable [Fam.IsIso D.B]

variable (𝒯) in
structure GaussAt {y : Fam.Pt p X.Λ} {ι : y.C.WW →+* C} (P : Mod.Point V 𝔏 ι) (T : SliceModulus D) (s : (BundledLayer.K D.toR).Splits Q) (N : LimitField p) : Prop where
  wide : P.Wide = Mod.Wide D
  isAt : ∀ L (h : Z.Reached D.toR L), N ≤ L → P.IsAt 𝒯 h
  fld : (site P T s).Fld N.toSubgroup
  gauss : ∃ (n : ℕ) (γ : Cl D.K.toSubgroup T.S →ₜ* Multiplicative (Fin n → ℤ_[p])) (χ₁ : Chars (Cl D.K.toSubgroup T.S) C), IsMax (n := n) Q γ ∧ IsHalf χ₁ ∧ (site P T s).Thru (χ₁ ∘ cl D.K.toSubgroup T.S) ∧
    ∀ L, N.toSubgroup ≤ L → P.Ok L → ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (w : κ → Marked p), (site P T s).Reps L w →
      ∀ θ : Disc p C (Fin n), (site P T s).Gauss L (⇑(χ₁ * θ.comp γ : Chars (Cl D.K.toSubgroup T.S) C) ∘ cl D.K.toSubgroup T.S) w

end ArtinSoluble.L.Purity₂.Tr
