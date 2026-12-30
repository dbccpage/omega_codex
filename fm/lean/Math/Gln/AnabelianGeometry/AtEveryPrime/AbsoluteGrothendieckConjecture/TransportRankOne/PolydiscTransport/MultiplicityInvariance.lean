import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.MultiplicityInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.LatticeMapEquality


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem transport_multiplicity_eq₂_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hFun : FunAuxiliaryStatement p) (hOnS : RestrictionToSigmaRingHom p) (hSec : SenOperatorChangeOfSectionAtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p)
    (hT : TransportedActionAtEveryPrime p) {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    (x : z.G.CC) : z1.m (t.map x) = z.m x := by
  have h3 : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega
  obtain ⟨act, c, up, U, hP, hF, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨act1, c1, up1, U1, hP1, hF1, hB1, hc1, -⟩ := (((hEx.2.2.2 X1).2.2 M1).2.2.2.2 z1).2
  obtain ⟨-, -, Φ, Φ', U', T', H, i1, i2, -, hdel, hB', hHo, he, hf, hg⟩ :=
    hT X X1 M M1 t.y act c up U act1 c1 up1 U1 ⟨hP, hF, hB⟩ ⟨hP1, hF1, hB1⟩
  obtain ⟨Ha, hHa, ha⟩ := t.ha
  obtain ⟨-, ⟨c0, hc0, hinj⟩, -, -, -, -, hK, -⟩ := hCL X M z
  obtain ⟨-, -, hlin1, -, -, -, hK1, -⟩ := hCL X1 M1 z1
  obtain ⟨hH, -, -, -, -, -, -, -, hth1, hol1⟩ := hFun z1.G.CC z1.G.io M1.h z1.β z1.G.io_norm hlin1
  obtain ⟨⟨j, hj, -⟩, -, -, hE⟩ := hOnS M1.d M1.e c1 up1 z1.G.CC z1.G.io z1.G.θ
  obtain ⟨hHT1, _, _, _, _, -, hSen1⟩ := hB1
  obtain ⟨t1, u1, hL⟩ := hSen1.2.2.2.2.1
  have hE1 := (hE act1 t1 u1 hHT1 hL).2.2
  rw [beta_eq_point_beta₂_atEveryPrime z1 hc1] at hj hE1
  have hsec := hSec h3 M.d M.e M.R act c up U M.T U' T' hB hB' (H ⊓ Ha) (delAtEveryPrime p M) (fun σ => M.ab (t.y.u σ)) t.a
    (hHo.inter hHa) (fun σ h => he σ h.1) (fun σ h => hf σ h.1) (fun σ h k => by rw [hc]; exact ha σ h.2 k)
    z.G.CC z.G.io z.G.θ
  rw [beta_eq_point_beta₂_atEveryPrime z hc] at hsec
  replace hsec := hsec (by
    obtain ⟨r, hr⟩ := exists_del_ne_zero_atEveryPrime M hP
    refine ⟨r, fun e => hr ?_⟩
    have := hinj (delAtEveryPrime p M r)
    rw [e, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hc0))
  have hn := norm_io_chi_eq_one_atEveryPrime t
  have hn0 : z1.G.io (chi p t.y.σ) ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact zero_ne_one hn
  have hpsh := onS_pshC (io := z.G.io) (t.γ : z.G.CC →+* z1.G.CC) _ t.y.σ t.y.q t.mapEmbeddingEqSmul (beta_q_eq_chi_mul_gamma_atEveryPrime t) j hj hth1
  let k : padicIntMvPowerSeries p M1.h →+* PowerSeries z1.G.CC := j.comp (MvPowerSeries.map (rankOneBaseCp p).ι)
  have hk : ∀ f, Hol z1.β (k f) := fun f => by
    show Hol z1.β (j (MvPowerSeries.map (rankOneBaseCp p).ι f))
    rw [hj]
    exact (hol1 _ fun r hr => AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.map_padicInt_mem_tateAlgebraEqualRadius f
      ((Real.rpow_nonneg (Nat.cast_nonneg p) _).trans hr.1) hr.2.1).1
  have a1 : Φ.map k * Φ'.map k = 1 := by rw [← Matrix.map_mul, i1, Matrix.map_one _ (map_zero k) (map_one k)]
  have a2 : Φ'.map k * Φ.map k = 1 := by rw [← Matrix.map_mul, i2, Matrix.map_one _ (map_zero k) (map_one k)]
  have hkth : ∀ a, k (th p a - 1) = es (z1.β a) - 1 := onS_th_sub_one j hj hth1
  have hdd : ∀ r, ∑ r1, Φ.map k r1 r * (es (z1.β (delAtEveryPrime p M1 r1)) - 1) =
      mapRescaleRingHom (t.γ : z.G.CC →+* z1.G.CC) (z1.G.io (chi p t.y.σ)) (es (z.β (delAtEveryPrime p M r)) - 1) := fun r => by
    have := congrArg k (hdel r)
    rw [psh_eq, map_sub (binomialSubstRingHom _), map_one, ← psh_eq, psh_th, hkth, beta_q_eq_chi_mul_gamma_atEveryPrime t, map_sum] at this
    rw [map_sub, map_one, rescaleMap_es, RingHom.coe_coe, ← this]
    simp only [map_mul, hkth, Matrix.map_apply]
  have hA : ((Φ.map k).map fun f => PowerSeries.X * PowerSeries.derivative (R := z1.G.CC) f) + z1.T * Φ.map k =
      Φ.map k * (T'.map (onS z.G.io z.β)).map (mapRescaleRingHom (t.γ : z.G.CC →+* z1.G.CC) (z1.G.io (chi p t.y.σ))) := by
    refine Matrix.ext fun a b => ?_
    have := congrArg j (congrFun (congrFun (hg t1 u1 hL) a) b)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, map_add, map_sum, map_mul, hpsh] at this ⊢
    rw [hj (senDerivation₂ _ _ _ _ _ _), hE1, ← hj] at this
    simp only [PtAtEveryPrime.T, Matrix.map_apply, ← hj]
    exact this
  exact rank_comparison_final_step t.γ t.y.q.toEquiv t.γ_norm hn (beta_q_eq_chi_mul_gamma_atEveryPrime t)
    (fun f g hf hg => ⟨fun r hr => (hH r hr f g (hf r hr) (hg r hr)).1,
      fun r hr => (hH r hr f g (hf r hr) (hg r hr)).2.1⟩)
    (fun _ _ => hk _) (fun _ _ => hk _) a1 a2 hA hdd hsec x _ _ (hK x).2.1 (hK1 _).2.1
