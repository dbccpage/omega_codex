import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussChainRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.FunctionFields

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A)

theorem pn_towerIntegral_atEveryPrime (z : T.KK) : IsIntegral (RatFunc (Qb p)) z := by
  obtain ⟨V, hV, hz⟩ := exists_isOpen_mem_fixedField₃_atEveryPrime T z
  have := finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV
  exact (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : T.M V))).mp (IsIntegral.of_finite _ _)

theorem logDerivation_embedding_chain_rule_atEveryPrime (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hx : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (z : T.KK) (hz : io z ∈ L) (k : Fin n) :
    D k (io z) = io (Dx z) * D k (io T.x) := by
  have h : IsDerivationAlong₂ io (L.comap io) fun a => D k (io a) - io (Dx a) * D k (io T.x) := by
    refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
    · have h1 : D k (io a + io b) = _ := (hD k).2.1 _ ha _ hb
      simp only [map_add, h1]; ring
    · have h1 : D k (io a * io b) = _ := (hD k).2.2.1 _ ha _ hb
      simp only [map_mul, h1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hR : ∀ r : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) T.KK r ∈ derivationAlongKernel h := by
    refine map_ratFunc_mem_subfield _ _ (fun c => ?_) ⟨hx, ?_⟩
    · rw [← IsScalarTower.algebraMap_apply]
      have hc : io (algebraMap (Qb p) T.KK c) ∈ G.C' := by rw [hio]; exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
      refine ⟨gaussField_le_of_genOver₃ G hL (mem_gaussField_of_mem_constants₃ G hc), ?_⟩
      have h1 : D k (io (algebraMap (Qb p) T.KK c)) = 0 := (hD k).2.2.2.1 _ hc
      simp only [h1, Derivation.map_algebraMap, map_zero, zero_mul, sub_self]
    · show D k (io T.x) - io (Dx T.x) * D k (io T.x) = 0
      rw [hDx, map_one, one_mul, sub_self]
  exact sub_eq_zero.mp (derivationAlong_eq_zero_of_isIntegral₂ h hR hz (pn_towerIntegral_atEveryPrime T z))

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
