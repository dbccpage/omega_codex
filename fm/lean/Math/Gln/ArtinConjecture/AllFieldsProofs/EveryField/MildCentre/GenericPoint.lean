import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.IteratedProduct
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.MildCentre.ReturnToGenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.EdgeIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.GaloisRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MildCentre
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty)
variable [Big D W] {𝔅 : LocalAtP.Bases (OO W) A}

theorem main_core {S : D.K.Lev} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool) {a : ℕ} (z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S))
    (u : D.B.PrimesAboveP D.K.K) (𝒯 : Torus u.K) (ι : 𝕆 z.R →+* C) (pt : IsCoefficientCompatiblePoint (baseCoefficientHom (z.j u)) ι)
    {R : Type} [CommRing R] [IsCNL R] [IsDomain R] [CharZero R] [PComplete p R] [Algebra (OO W) R] [Algebra (Z2 p) R] [Algebra (L.Op.Witt p) R] [ArtinAllFields.EF.Op.Agree p R]
    (φ : z.R →+* R) [IsLocalHom φ] (ι' : 𝕆 R →+* C) (pt' : IsPoint ι') (hι : ι'.comp (𝕆.map φ) = ι)
    (hz2 : ∀ x : Z2 p, algebraMap _ R x = φ (algebraMap _ z.R x))
    (hS : IsSumS (W := W) S 𝔬 𝒯 D.N D.h (𝕆.map φ (determinantAtP u (z.rep dual))) (fun T => measureRingMap φ (z.sys 𝔬 dual T)))
    (ptW : IsCoefficientCompatiblePoint (baseCoefficientHom ((MC.const W R).comp (Big.j u))) ι') (hW : ∀ y : L.Op.Witt p, restrictToBase ι' (algebraMap _ R y) = algebraMap ℂ_[p] C (y : ℂ_[p]))
    (cont : ∃ c ≠ (0 : z.R), ∀ T ≥ 𝔬.X ⊔ S, ∀ r,
      Continues 𝔨.s (baseCoefficientHom (z.j u)) (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (algebraMap _ (𝕆 z.R) c • z.edge 𝔬 dual 𝒯 T r) (An.bound D.h))
    (hext : ∀ T, 𝔬.X ⊔ S ≤ T → ∀ r : Retr 𝒯 𝔬.X T, Nonempty (𝒯.an.Ext (𝔬.M u) 𝔨.s (An.ref z.R D.h) (Iwasawa.push _ r.φ (z.sys 𝔬 dual T))))
    (root : ∃ ζ : u.K, IsPrimitiveRoot ζ p) :
    Mild 𝔨.s (𝔬.X ⊔ S) (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (z.edge 𝔬 dual 𝒯) ι := by
  obtain ⟨c, c0, ct⟩ := cont
  have M' := (hS.mild 𝔨.Q root ptW hW).2
  subst hι
  have hj : ∀ x : Z2 p, φ (algebraMap _ z.R x) = algebraMap _ R x := fun x => (hz2 x).symm
  have z2' : (𝕆.map φ).comp (algebraMap (Z2 p) (𝕆 z.R)) = algebraMap _ _ := RingHom.ext fun x => An.ContinuationRules.map_z2 φ hj x
  have ne : algebraMap z.R (𝕆 z.R) c ≠ 0 := fun h => c0 (by
    have := congrArg (𝕆.coeff 0) h
    simpa [← 𝕆.of_C, 𝕆.coeff_of, (𝕆.isLinear_coeff 0).map_zero] using this)
  refine mild_of_map (𝕆.map φ) z2' ne ParallelLocusPoints.anti (fun T dp r => ct T dp.le r) pt pt' ?_
  refine mild_of_unit ptW.toIsPt M' fun T dp r => ⟨1, isUnit_one, ?_⟩
  rw [map_one, one_mul]
  exact ParallelLocusPoints.spec_edge r ParallelLocusPoints.anti (hext T dp.le r) φ hj

end ArtinAllFieldsProofs.MildCentre
