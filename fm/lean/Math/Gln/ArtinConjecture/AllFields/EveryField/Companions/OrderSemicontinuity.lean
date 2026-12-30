import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.FormContinuation
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocus
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable [Big D W] {𝔓 : Ideal (PlainUniversalRingEmpty (OO W) D (2 * D.b))} {z : ParallelLocusPoint 𝔣 𝔫 𝔓}

theorem OrderRationality.smul_edge {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] {M : L.Loc.Model 𝔈 u.K} {t} {w : Fin N → ℤ} {𝒯 : Torus u.K} {X T : D.K.Lev}
    (r : Retr 𝒯 X T) {Θ : MC.𝔸 R T.LevelClassGroup} (anti : StrictAnti w) (x : 𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ)) (a : R) :
    algebraMap R (𝕆 R) a • r.edge t M w Θ = Edge.map 𝒯.hom (.id _) (x.m.edge (a • x.θ)) := by
  have e : a • x.θ = An.Two.of 𝒯.an.E R (algebraMap R⟦X⟧ _ (PowerSeries.C a)) * x.θ := Algebra.smul_def a x.θ
  rw [← one_smul (𝕆 R) (r.edge t M w Θ), ParallelLocusPoints.smul_edge r anti ⟨x⟩ x 1 (one_smul ..).symm, e, Algebra.smul_def, map_mul, map_mul, x.m.edge_of]
  refine congrArg (· * _) ?_
  rw [IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 _), Edge.map_algebraMap]
  simp [𝕆.of_C]

set_option maxHeartbeats 800000 in
theorem ParallelLocusPoint.IsGen.continues (h : z.IsGen) (𝔬 : FieldChoices 𝔨 𝔫) (dual) (hu : D.B.place u.emb ∈ D.V) (𝒯 : Torus u.K) : ∃ a ≠ (0 : z.R), ∀ T ≥ 𝔬.X ⊔ S, ∀ r,
    Continues 𝔨.s (baseCoefficientHom (z.j u)) (𝔬.M u) D.h (determinantAtP u (z.rep dual)) (algebraMap _ (𝕆 z.R) a • z.edge 𝔬 dual 𝒯 T r) (An.bound D.h) := by
  let i : An.NormalClosureIntegers u.K →+* ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p u.K := ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (An.NormalClosureIntegers u.K).subtype).codRestrict _ (ParallelLocusPoints.integer_coe_mem_coefficients u)
  let _ : Algebra (Polynomial (An.NormalClosureIntegers u.K)) (𝕆 z.R) := ((baseCoefficientHom (z.j u)).comp (i.comp Polynomial.constantCoeff)).toAlgebra
  have al (Q : Polynomial (An.NormalClosureIntegers u.K)) (b : W) (e : Ints.e b = ((Q.coeff 0).1 : ℂ_[p])) : algebraMap _ (𝕆 z.R) Q = algebraMap z.R _ (MC.const W _ b) := by
    have inj : Function.Injective (Ints.e (p := p) (O := W)) := by first | exact Ints.inj | exact?
    rw [inj (e.trans (Big.e_j (W := W) u (i (Q.coeff 0))).symm)]; rfl
  have tow : IsScalarTower (Z2 p) (Polynomial (An.NormalClosureIntegers u.K)) (𝕆 z.R) := .of_algebraMap_eq fun a => by
    rw [al _ _ ((Fits.e_witt (p := p) (O := W) (algebraMap (Z2 p) (L.Op.Witt p) a)).trans (by rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]; rfl)), ← z.z2]; rfl
  have : IsAddTorsionFree (𝕆 z.R) := ⟨fun n n0 a b e => 𝕆.ext fun k => nsmul_right_injective n0 <|
    (map_nsmul ((𝕆.isLinear_coeff k).mk' _) n a).symm.trans ((congrArg (𝕆.coeff k) e).trans (map_nsmul ((𝕆.isLinear_coeff k).mk' _) n b))⟩
  obtain ⟨a, a0, P, Q, s, w, big, -, -, hi, lo, H⟩ := An.ordinary_form h.simple.deep z.consts (h.isSys 𝔬 dual z).1 (ParallelLocusPoints.kind 𝔬 dual) (h.isSys 𝔬 dual z).2 (z.hasWeights_at_point h hu dual)
    fun Q b e => by rw [z.scalars_eq, al Q b e]
  refine ⟨a, a0, fun T l r => ?_⟩
  obtain ⟨x, Z, bd, eig⟩ := H T (by rwa [ParallelLocusPoints.X_eq]) 𝒯.an r.φ r.isAt
  obtain ⟨v, e⟩ : ∃ v, Blk.recip v = Blk.primeUnit₂ (K := u.K) := by first | exact Blk.recip_surjective _ | exact Blk.recip_surj _
  have hω : (cpt (z.rep dual) u (art u.K Blk.primeUnit₂)).det = ∏ i, An.chars 𝔣 z.g u dual i (Blk.weilToGalois v) := by
    rw [← h.det_eq, ← e]
    exact ParallelLocusPoints.det_artin_reciprocity _ (fun i k => ((h.good 𝔬 _).1.1.2 i k).comp (D.B.loc D.K.K u.emb).continuous) v
  replace eig := eig v (congrArg Units.val e)
  rw [e, ← hω] at eig
  have k := OrderRationality.continues (𝒯 := 𝒯) P Q hi lo big (baseCoefficientHom (z.j u)) (by rw [al _ 0 (by simp), map_zero, map_zero])
    (fun a => ⟨ParallelLocusPoints.integer_coe_mem_coefficients u a, congrArg (fun a => baseCoefficientHom (z.j u) (i a)) Polynomial.coeff_C_zero⟩) bd eig
  rw [s, w] at k
  rwa [ParallelLocusPoint.edge, OrderRationality.smul_edge r ParallelLocusPoints.anti x]

end ArtinAllFields.EF.Companions₂
