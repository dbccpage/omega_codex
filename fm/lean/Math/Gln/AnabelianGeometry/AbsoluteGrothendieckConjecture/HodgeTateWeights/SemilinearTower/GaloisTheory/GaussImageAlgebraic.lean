import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.CanonicalGeneratorUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Mathlib.FieldTheory.RatFunc.IntermediateField

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial
noncomputable section

theorem map_ratFunc_mem_subfield {K L : Type} [Field K] [Field L] (f : RatFunc K →+* L) (S : Subfield L)
    (hc : ∀ c : K, f (algebraMap K (RatFunc K) c) ∈ S) (hX : f RatFunc.X ∈ S) (r : RatFunc K) : f r ∈ S := by
  let E : IntermediateField K (RatFunc K) := Subfield.toIntermediateField (S.comap f) hc
  have h : IntermediateField.adjoin K {(RatFunc.X : RatFunc K)} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr hX
  rw [RatFunc.adjoin_X] at h
  exact h (IntermediateField.mem_top (x := r))

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem mem_gaussField_of_mem_constants₃ {n : ℕ} (G : GaussField₂ p n) {c : G.CC} (hc : c ∈ G.C') : c ∈ G.FF := by
  have : c ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl hc))
  exact this

theorem embedding_const_mem_gaussField {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (c : Qb p) :
    io (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.FF := by
  rw [← IsScalarTower.algebraMap_apply, hio]
  exact mem_gaussField_of_mem_constants₃ G ((G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩)

theorem isAlgebraicOverSubfield_embedding_of_isAlgebraic₃ {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) {z : T.KK} (hz : IsAlgebraic (RatFunc (Qb p)) z) : isAlgebraicOverSubfield G.FF (io z) := by
  let K1 : IntermediateField G.FF G.CC := IntermediateField.adjoin G.FF {io T.x}
  have hix : IsIntegral G.FF (io T.x) := isAlgebraicOverSubfield_iff_isIntegral.mp hx
  have : FiniteDimensional G.FF K1 := IntermediateField.adjoin.finiteDimensional hix
  let ψ0 : RatFunc (Qb p) →+* G.CC := io.comp (algebraMap (RatFunc (Qb p)) T.KK)
  have hψ : ∀ r, ψ0 r ∈ K1.toSubfield := map_ratFunc_mem_subfield ψ0 K1.toSubfield
    (fun c => K1.algebraMap_mem ⟨_, embedding_const_mem_gaussField T G io hio c⟩)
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
