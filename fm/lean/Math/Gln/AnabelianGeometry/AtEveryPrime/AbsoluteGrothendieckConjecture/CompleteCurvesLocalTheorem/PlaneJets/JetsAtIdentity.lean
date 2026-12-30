import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.JetsAtIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.CharacterLogarithm

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)
open AbsoluteGrothendieck.L0 (chi shift)
open AbsoluteGrothendieck.ClosedSurfaceClasses (VanishesToOrderModuloSpan vectorAtPoint dz Nil Thc)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem onP_jz_one_atEveryPrime (m : Fin M.R → padicIntMvPowerSeries p M.h) (r : Fin M.R) : s.onP (vectorAtPoint p 1 m r) = s.iwasawaToPlane (m r) := by
  rw [vectorAtPoint, TransportRankOne.Res.shift_one_eq_self, TransportRankOne.iA, ConstantClassPlane.Top.rankOneBaseCp_iota₂]; rfl

theorem onP_mem_jetVanishingModulo_of_JZ_atEveryPrime (ho : s.OnP) {S : Set (Fin M.R → padicIntMvPowerSeries p M.h)} {c0 : Fin M.R → padicIntMvPowerSeries p M.h}
    (hS : ∀ m ∈ S, ∃ f : padicIntMvPowerSeries p M.h, m = f • c0) {k : ℕ} {u : Fin M.R → padicComplexPowerSeries p M.h} (h : VanishesToOrderModuloSpan p S 1 k u) :
    (fun r => s.onP (u r)) ∈ jetVanishingModulo k fun r => s.iwasawaToPlane (c0 r) := by
  obtain ⟨j, hj, -⟩ := ho.1
  obtain ⟨n, f, m, hm, h⟩ := h
  choose g hg using fun i => hS _ (hm i)
  refine ⟨∑ i, j (f i) * s.iwasawaToPlane (g i), fun r => ?_⟩
  convert ho.2.2.2.2.2.2.2.1 k _ (h r) using 1
  rw [← hj (u r - _), map_sub, map_sum, Finset.sum_mul, hj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hj (vectorAtPoint _ _ _ _), onP_jz_one_atEveryPrime, hg i, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.iwasawaToPlane, ← hj, map_mul]

theorem onP_dz_one_atEveryPrime (ho : s.OnP) (v : Fin M.R → padicComplexPowerSeries p M.h) :
    s.onP (dz p s.δ 1 v) = (fun r => s.onP (v r)) ⬝ᵥ cjDAtEveryPrime s := by
  obtain ⟨j, hj, -⟩ := ho.1
  simp only [dz, TransportRankOne.Res.shift_one_eq_self, TransportRankOne.iA, ConstantClassPlane.Top.rankOneBaseCp_iota₂, dotProduct, cjDAtEveryPrime, ← ho.2.1, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.iwasawaToPlane, ← hj, map_sum,
    map_mul, map_sub, map_one]

theorem onP_iterate_eq_jetOperator_iterate_atEveryPrime (ho : s.OnP) (y v : Fin M.R → padicComplexPowerSeries p M.h) (i : ℕ) :
    (fun r => s.onP ((Nil p s.δ 1 (OpenSubgroupModule.lg p M.lam) y)^[i] v r)) =
      (cjN (cjDAtEveryPrime s) (fun r => s.onP (y r)) (kC (planeLambdaCoeffAtEveryPrime s) * PowerSeries.C PowerSeries.X))^[i] fun r => s.onP (v r) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, cjN, ← onP_dz_one_atEveryPrime s ho, ← onP_lg_eq_planeLambdaCoeff_atEveryPrime s ho, Nil]
    obtain ⟨j, hj, -⟩ := ho.1
    funext r
    simp only [← hj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]

theorem exists_jet_family_moduloCuspVector_atEveryPrime (ho : s.OnP) {c0 : Fin M.R → padicIntMvPowerSeries p M.h}
    (hS : ∀ m ∈ M.D '' (Rad X.x : Set X.F), ∃ f : padicIntMvPowerSeries p M.h, m = f • c0) :
    ∃ y : Fin M.R → IteratedPowerSeries s.G.CC, ∀ k : ℕ, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, isOneModPow p 1 (inertiaCyclotomicCharVal p σ)) ∧
      ∃ (N L : ℕ) (v0 : Fin N → Fin M.R → padicComplexPowerSeries p M.h) (v : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (w : Fin N → ℕ),
        (∀ l, v l = fun r => s.onP (v0 l r)) ∧
        (∀ u : Fin M.R → padicComplexPowerSeries p M.h, ∃ a : Fin N → s.G.CC,
          (fun r => s.onP (u r)) - ∑ l, (kC (a l) : IteratedPowerSeries s.G.CC) • v l ∈ jetVanishingModulo k fun r => s.iwasawaToPlane (c0 r)) ∧
        (∀ l, ThP s.CorrectedPlaneSenMatrix (v l) - (v l ⬝ᵥ cjDAtEveryPrime s) • y - (w l : IteratedPowerSeries s.G.CC) • v l ∈ jetVanishingModulo k fun r => s.iwasawaToPlane (c0 r)) ∧
        (∀ l, (cjN (cjDAtEveryPrime s) y (kC (planeLambdaCoeffAtEveryPrime s) * PowerSeries.C PowerSeries.X))^[L] (v l) ∈
          jetVanishingModulo k fun r => s.iwasawaToPlane (c0 r)) ∧
        ∀ σ : s.Γ, s.O.res σ ∈ H → ∀ l, ((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r => s.a2 σ (v l r)) -
          ∑ i ∈ Finset.range L, (kC (s.ck σ ^ w l *
            s.G.io (padicLogLimit p (chi p (s.O.res σ : padicAbsGaloisGroup p))) ^ i / (i.factorial : s.G.CC)) : IteratedPowerSeries s.G.CC) •
            (cjN (cjDAtEveryPrime s) y (kC (planeLambdaCoeffAtEveryPrime s) * PowerSeries.C PowerSeries.X))^[i] (v l) ∈ jetVanishingModulo k fun r => s.iwasawaToPlane (c0 r) := by
  obtain ⟨t, u, hL⟩ := s.sen.2.2.2.2.1
  obtain ⟨y, hy⟩ := s.gal.2.2.2.2.2 t u hL 1 1 (fun i => by simp)
  obtain ⟨j, hj, hjC⟩ := ho.1
  refine ⟨fun r => s.onP (y r), fun k => ?_⟩
  obtain ⟨H, hH, -, hG, N, Kk, L, a, m, w, v, hv, -, h1, h2, h3, h4⟩ := hy k
  refine ⟨H, hH, fun σ hσ => (hG σ hσ).1, N, L, v, fun l r => s.onP (v l r), w, fun _ => rfl, fun x => ?_,
    fun l => ?_, fun l => ?_, fun σ hσ l => ?_⟩
  · obtain ⟨b, hb⟩ := h1 x
    refine ⟨fun l => s.G.io (b l), ?_⟩
    convert onP_mem_jetVanishingModulo_of_JZ_atEveryPrime s ho hS hb using 1
    funext r
    simp only [← hj, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, hjC]
  · convert onP_mem_jetVanishingModulo_of_JZ_atEveryPrime s ho hS (h2 l) using 1
    funext r
    have e : shift p (1 : Fin M.h → ℂ_[p]) = id := funext TransportRankOne.Res.shift_one_eq_self
    rw [← onP_dz_one_atEveryPrime s ho, Pi.sub_apply, Pi.sub_apply, ThP, ← ho.2.2.2.2.1 t u hL, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.CorrectedPlaneSenMatrix, add_mulVec, Pi.add_apply,
      mulVec_diagonal, Thc, e, Matrix.map_id]
    simp only [← hj, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add, map_sum, map_mul,
      map_natCast, mulVec, dotProduct, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.T, Matrix.map_apply, add_assoc]
    rfl
  · rw [← onP_iterate_eq_jetOperator_iterate_atEveryPrime s ho]
    exact onP_mem_jetVanishingModulo_of_JZ_atEveryPrime s ho hS (h3 l)
  · convert onP_mem_jetVanishingModulo_of_JZ_atEveryPrime s ho hS (h4 _ hσ l) using 1
    funext r
    have hck : s.ck σ = s.G.io (chi p (s.O.res σ : padicAbsGaloisGroup p)) := by rw [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.ck, s.O.chi_eq]; rfl
    have ha : ∀ x, s.a2 σ (kC (s.G.io x)) = kC (s.G.io (s.O.res σ • x)) := fun x => by
      rw [← smul_io_eq_io_res_smul_atEveryPrime]
      ext1 i
      rcases i with _ | i <;>
        simp [ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.a2, coeffMapRescale, kC, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    have hz : ∀ f, s.iwasawaToPlane f = j (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) := fun f => (hj _).symm
    have hv' : ∀ r, s.a2 σ (s.onP (v l r)) =
        ∑ q, kC (s.G.io (s.O.res σ • a l q)) * s.iwasawaToPlane (openActionSubst p s.act (s.O.res σ) (m l q r)) := fun r => by
      rw [hv l, ← hj, Finset.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, map_mul, hjC, map_mul, ha, hj, onP_jz_one_atEveryPrime, ho.2.2.2.2.2.2.1]
    rw [← hj, Pi.sub_apply, Pi.sub_apply, map_sub]
    congr 1
    · simp only [mulVec, dotProduct, hv', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hjC,
        Matrix.map_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hj, onP_jz_one_atEveryPrime]
      simp only [auxiliaryActionDatum, mulVec, dotProduct, hz, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [Finset.sum_apply, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← onP_iterate_eq_jetOperator_iterate_atEveryPrime s ho, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hjC, hj, hck,
        map_div₀ s.G.io, map_mul s.G.io, map_pow s.G.io, map_pow s.G.io, map_natCast s.G.io]
      rfl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
