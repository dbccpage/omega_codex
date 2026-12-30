import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussImageAlgebraic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem embedding_const_mem_gaussField_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (c : Qb p) :
    io (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.FF := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact mem_gaussField_of_mem_constants₃ G ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)

theorem isAlgebraicOverSubfield_embedding_of_isAlgebraic₃_atEveryPrime {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) {z : T.KK} (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io T.x}
  have hix : IsIntegral G.FF (io T.x) := isAlgebraicOverSubfield_iff_isIntegral.mp hx
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional hix
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := map_ratFunc_mem_subfield ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, embedding_const_mem_gaussField_atEveryPrime T G io hio c⟩)
    (IntermediateField.mem_adjoin_simple_self G.FF (io T.x))
  let ψ : RatFunc (Qb p) →+* K1 := ψ0.codRestrict K1 hψ
  obtain ⟨P, hP0, hPz⟩ := hz
  have hQ0 : P.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).mpr hP0
  have hQz : aeval (io z) (P.map ψ) = 0 := by
    rw [aeval_def, eval₂_map]
    have e : (algebraMap K1 G.CC).comp ψ = io.comp (algebraMap (RatFunc (Qb p)) T.KK) := rfl
    rw [e, ← Polynomial.hom_eval₂, ← aeval_def, hPz, map_zero]
  have hi1 : IsIntegral K1 (io z) := (IsAlgebraic.isIntegral ⟨_, hQ0, hQz⟩)
  exact isAlgebraicOverSubfield_iff_isIntegral.mpr (isIntegral_trans (R := G.FF) (A := K1) _ hi1)

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
