import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Main
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {u : D.B.PrimesAboveP D.K.K}
variable [Fact (7 ≤ p)] {N : ℕ} [NeZero N] {R' : Type} [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R']
  {𝔈 : Curve p} {M : L.Loc.Model 𝔈 u.K} {t : Bool} {w : Fin N → ℤ} {𝒯 : Torus u.K} {X T : D.K.Lev} (r : Retr 𝒯 X T) {Θ : MC.𝔸 R T.LevelClassGroup}
  (anti : StrictAnti w) (ne : Nonempty (𝒯.an.Ext M t (An.ref R w) (Iwasawa.push _ r.φ Θ)))
include anti ne

theorem ParallelLocusPoints.smul_edge {Θ'} (x : 𝒯.an.Ext M t (An.ref R w) Θ') (c : 𝕆 R) (e : Θ' = c • Iwasawa.push _ r.φ Θ) :
    c • r.edge t M w Θ = Edge.map 𝒯.hom (.id _) (x.m.edge x.θ) := by
  have k := An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti
  obtain ⟨α, un⟩ := An.mu_unit (F := M) (s := t) (S := 𝒯.an.S) k.cont An.ContinuationRules.support_reference_subset (x := 1) (k.one ▸ isUnit_one)
  rw [Retr.edge, dif_pos ne, An.ContinuationRules.edge_eq x ne.some un c e, Algebra.smul_def, Algebra.smul_def, map_mul]
  refine congrArg (· * _) ?_
  rw [IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E.𝔸 _), IsScalarTower.algebraMap_apply (𝕆 R) (Iwasawa (𝕆 R) 𝒯.G) (𝒯.E₀.𝔸 _), Edge.map_algebraMap]
  simp

theorem ParallelLocusPoints.spec_edge (j : R →+* R') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z) :
    𝒯.E.spec (𝕆.map j) (r.edge t M w Θ) = r.edge t M w (measureRingMap j Θ) := by
  have k := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) anti).cont
  have := An.ContinuationRules.ext_map (𝒯 := 𝒯.an) (𝒯' := 𝒯.an) (π := .id _) (fun _ => rfl) (fun _ => rfl) j ne.some k hj (An.ContinuationRules.map_vec _ (fun _ => rfl) j hj k)
  have e : An.ContinuationRules.ch (𝒯 := 𝒯.an) (𝒯' := 𝒯.an) (.id _) (𝕆.map j) (Iwasawa.push _ r.φ Θ) = Iwasawa.push _ r.φ (measureRingMap j Θ) := by
    simp [An.ContinuationRules.ch, measureRingMap, Iwasawa.push_mapCoeff]
  rw [An.ContinuationRules.comp_reference hj, e] at this
  obtain ⟨y, e⟩ := this
  rw [← one_smul (𝕆 R') (r.edge t M w (measureRingMap j Θ)), ParallelLocusPoints.smul_edge r anti ⟨y⟩ y 1 (one_smul ..).symm, e, Retr.edge, dif_pos ne, Edge.spec_map]

end ArtinAllFields.EF.Companions₂
