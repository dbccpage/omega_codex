import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.JetsAtIdentity

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ Matrix
open AbsoluteGrothendieck.ConstantClassPlane hiding SrcAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.ConstantClassPlane (SrcAtEveryPrime)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 (chi)

noncomputable section

theorem planeJets_of_cuspStatement_atEveryPrime (p : ℕ) [Fact p.Prime] (hCu : CuspStatementAtEveryPrime p) : AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses.Jets_Cut_atEveryPrime p := by
  classical
  intro X M z s ho g α β y hM
  have hp : 2 ≤ p := X.P.hyp.1.1
  have hS : ∀ m ∈ M.up.D '' (ClosedSurfaceClasses.Up.L0.Rad X.P.x : Set X.P.F), ∃ f : padicIntMvPowerSeries p M.h, m = f • M.D (y 0) := by
    intro m hm
    have h1 : m ∈ M.C := Submodule.subset_span hm
    rw [((hCu X M).2 g 1 α β y hM.mark hM.cusp).2.2.2.2.2.1, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨f, hf⟩ := h1
    exact ⟨f 0, by rw [← hf, Fin.sum_univ_one]⟩
  have hc : cuPAtEveryPrime s (y 0) ⬝ᵥ cjDAtEveryPrime s = 0 := iwasawaToPlane_D_dotProduct_eq_zero_atEveryPrime s ho (y 0).2 (M.up.cap.2 _ hM.rad)
  have hd : ∀ r, co (cjDAtEveryPrime s r) 0 0 = 0 := fun r => by
    rw [cjDAtEveryPrime, ConstantClassPlane.Jets.planeCoeff_sub, co_ex]; simp [co]
  obtain ⟨y0, hy⟩ := exists_jet_family_moduloCuspVector_atEveryPrime s ho hS
  choose Hk hHk hG N L v0 v w hv h1 h2 h3 h4 using hy
  obtain ⟨HL, hHL, hfix⟩ := s.gal.2.2.2.2.1.2
  let t : s.Γ → s.G.CC := fun σ => s.G.io (padicLogLimit p (chi p (s.O.res σ : padicAbsGaloisGroup p)))
  refine ⟨HL ⊓ (Hk 0 ⊓ (Hk 1 ⊓ Hk 2)), planeLambdaCoeffAtEveryPrime s, fun σ => planeLambdaCoeffAtEveryPrime s * t σ,
    hHL.inter ((hHk 0).inter ((hHk 1).inter (hHk 2))), planeLambdaCoeff_mem_FF_atEveryPrime s, onP_lg_eq_planeLambdaCoeff_atEveryPrime s ho, fun H hH b hres => ?_⟩
  have hla : ∀ σ ∈ H, σ • planeLambdaCoeffAtEveryPrime s = planeLambdaCoeffAtEveryPrime s := fun σ hσ => smul_planeLambdaCoeff_eq_self_atEveryPrime s (hfix _ (hres σ hσ).1)
  refine ⟨hla, fun σ hσ τ hτ => ?_, fun k => ?_⟩
  · simp only [t]
    rw [smul_mul', hla σ hσ, smul_io_eq_io_res_smul_atEveryPrime, map_mul, padicLogLimit_chi_mul_atEveryPrime hp (hG 0 _ (hres σ hσ).2.1) (hG 0 _ (hres τ hτ).2.1), map_add,
      mul_add]
  obtain ⟨j, hj, hjC⟩ := ho.1
  let H' : Subgroup H := (Hk k).comap (s.O.res.comp H.subtype)
  have hfin : H'.FiniteIndex := by
    have := s.S.G_compact
    have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
    have : Finite (H ⧸ H') := Subgroup.quotient_finite_of_isOpen H'
      ((hHk k).preimage (s.O.res_cont.comp continuous_subtype_val))
    exact Subgroup.finiteIndex_of_finite_quotient
  have hb : s.β (Pi.single ⟨0, by simp [ClosedSurfaceClasses.Up.L0.ModAtEveryPrime.h]⟩ 1) ≠ 0 := fun h0 => by
    obtain ⟨c, hc, hl⟩ := b.β_low
    have := hl (Pi.single ⟨0, by simp [ClosedSurfaceClasses.Up.L0.ModAtEveryPrime.h]⟩ 1)
    rw [h0, norm_zero, Pi.norm_single, norm_one, mul_one] at this
    exact absurd hc (not_lt.mpr this)
  let yy : IteratedPowerSeries s.G.CC := PowerSeries.C PowerSeries.X
  let e := (finProdFinEquiv : Fin (k + 1) × Fin (N k) ≃ Fin ((k + 1) * N k))
  choose Y hY using fun σ : H => exp_mem_jetVanishingModulo_key k (L k) y0 hc hd (planeLambdaCoeffAtEveryPrime s) (t σ)
  refine ⟨H', hfin, fun hk => eq_top_iff.mpr fun σ _ => ?_, (k + 1) * N k,
    fun l => yy ^ ((e.symm l).1 : ℕ) • v k (e.symm l).2, fun l => w k (e.symm l).2, y0, Y,
    fun σ hσ l => Deg_wedge_of_mem_jetVanishingModulo ?_, fun l => Deg_wedge_of_mem_jetVanishingModulo ?_, fun x => ?_⟩
  · have := (hres σ σ.2).2
    have h6 : ∀ n ≤ 2, s.O.res σ ∈ Hk n := fun n hn => by
      interval_cases n
      exacts [this.1, this.2.1, this.2.2]
    exact h6 k hk
  · have hy : s.a2 σ yy = yy := by
      ext1 i
      rcases i with _ | i <;> simp [yy, ClosedSurfaceClasses.Up.ConstantClassPlane.SrcAtEveryPrime.a2, coeffMapRescale, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    have h5 := hY σ _ _ _ (h3 k (e.symm l).2) (h4 k σ hσ (e.symm l).2)
    rw [U_mulVec_a2_dotProduct_atEveryPrime s ho] at h5
    convert Submodule.smul_mem _ (yy ^ ((e.symm l).1 : ℕ)) h5 using 1
    funext r
    simp only [dP_eq_dotProduct_atEveryPrime, smul_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hy, mulVec]
    simp only [dotProduct, mul_left_comm _ (yy ^ _), ← Finset.mul_sum]
    ring
  · have hE : ∀ n : ℕ, PlaneEulerOperator (yy ^ n) = 0 := fun n => by rw [← map_pow]; exact eulerDerivation_C _
    have h5 : _ ∈ jetVanishingModulo k (cuPAtEveryPrime s (y 0)) := h2 k (e.symm l).2
    convert Submodule.smul_mem _ (yy ^ ((e.symm l).1 : ℕ)) h5 using 1
    funext r
    simp only [dP_eq_dotProduct_atEveryPrime, smul_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ThP, mulVec_smul, planeEulerOperator_mul, hE]
    ring
  · obtain ⟨a, ha⟩ := exists_sub_sum_mem_jetVanishingModulo (k := k) (cuPAtEveryPrime s (y 0)) j (v k) (fun u => by simp only [hj]; exact h1 k u) (v0 k)
      (fun l => by simpa only [hj] using hv k l) hb _ ((hj _).trans (ho.2.1 _)) x
    refine ⟨fun l => a (e.symm l), Deg_wedge_of_mem_jetVanishingModulo ?_⟩
    rw [Equiv.sum_comp e.symm (fun l => (kC (a l) : IteratedPowerSeries s.G.CC) • (yy ^ (l.1 : ℕ) • v k l.2))]
    exact ha

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
