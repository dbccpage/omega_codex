import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.UnitaryTwist
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.InfinitePlaceRatio
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

lemma dual_cast {x : LocalCorrespondence.LF} {m n : ℕ} (h : m = n) (V U : WD x m) (hd : V.IsDual U) :
    (h ▸ V : WD x n).IsDual (h ▸ U : WD x n) := by subst h; exact hd

lemma dim_eq (φ ψ : Fam F) (hSmallSpreadSmallDefect : ArtinGalois.Par.Near φ ψ) : φ.n = ψ.n := by
  haveI : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨u, hu⟩ := hSmallSpreadSmallDefect.exists
  have h := congrFun hu 1
  simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin] at h
  exact_mod_cast h

lemma mat_zero_ext {n : ℕ} (hn : n = 0) (M N : LocalCorrespondence.Mat n) : M = N :=
  Matrix.ext fun i => absurd i.2 (by omega)

lemma continuousAt_log_shift_one (x : LocalCorrespondence.LF) (r0 τ : ℝ) :
    ContinuousAt (fun z : ℂ => (Complex.log z - Real.log r0) / Complex.log (x.q : ℂ) - τ * I) 1 :=
  (((continuousAt_clog (by simp [Complex.slitPlane])).sub continuousAt_const).div_const _).sub continuousAt_const

end ArtinGaloisProofs.LocalFactorComparisonTwist
