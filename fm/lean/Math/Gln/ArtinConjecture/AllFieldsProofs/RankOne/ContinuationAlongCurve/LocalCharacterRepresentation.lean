import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.LocalCharacter.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

theorem exists_V {χ : F.G →* Rˣ} (h : Good X S (.ofChar χ)) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k)) {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) :
    ∃ V : MatRep u.K.fixingSubgroup Unit C, IsOrd V (fun _ => k) ∧ ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)) := by
  have hp : IsPoint (restrictToBase ι) := ArtinAllFieldsProofs.PointsAndUnitNorm.isPoint_restrictToBase pt.point
  obtain ⟨M, hM⟩ := hp.bdd
  refine ⟨((MatRep.ofChar χ).pull (B.loc F.K u.emb).toMonoidHom).map (restrictToBase ι), ⟨?_, ?_, ?_, ?_⟩, fun g => by simp⟩
  · refine continuous_matrix fun i j => ?_
    simpa [Function.comp_def] using (ArtinAllFieldsProofs.PointsAndUnitNorm.cont_point hp (h.isRep.cont i j)).comp (B.loc F.K u.emb).continuous
  · exact fun i j hij => absurd (Subsingleton.elim i j) hij
  · exact fun g i j hij => absurd hij (lt_irrefl k)
  · intro w d i
    simp only [MatRep.map_apply, Matrix.map_apply, MatRep.pull_apply, MatRep.ofChar_apply]
    refine (congrArg (restrictToBase ι) (wt w d)).trans ?_
    rw [ArtinAllFieldsProofs.PointsAndUnitNorm.padicIntHom_eq M hM, ArtinAllFieldsProofs.PointsAndUnitNorm.nrm_eq w d]
    exact (congrArg Units.val (map_zpow (Units.map (Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C).toMonoidHom) (fixingCyclotomicCharacter (weilToGalois w)) k)).trans
      (Units.val_zpow_eq_zpow_val _ k)
end ArtinAllFieldsProofs.RankOneLaplace
