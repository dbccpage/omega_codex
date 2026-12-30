import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.Flatness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.StableLines

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]
attribute [local irreducible] evZ

def IsFlatModWeightOne₂ {d e R m q : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
    (u : Fin e → padicComplexPowerSeries p (d + 1 + e)) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e)))
    (W : Matrix (Fin R) (Fin q) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (La' : Matrix (Fin q) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (g : padicIntMvPowerSeries p (d + 1 + e))
    (C : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (C' : Fin e → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (B' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  0 < m ∧ Inv2 E W La La' g ∧ (∀ j r r', Bd p (C j r r')) ∧
  (∀ ΘE, ΘE = (E.map (iA p)).map (senDerivation₂ p d e c t) + T * E.map (iA p) →
    La.map (iA p) * ΘE = ∑ j, t j • C j + ∑ l, u l • C' l ∧
    iA p g • ΘE = E.map (iA p) * (La.map (iA p) * ΘE) + W.map (iA p) * (La'.map (iA p) * ΘE) + ∑ l, u l • B' l) ∧
  ∀ j k, iA p g • (C j).map (auxiliaryDerivationDatum p (c k)) - auxiliaryDerivationDatum p (c k) (iA p g) • C j -
    (iA p g • (C k).map (auxiliaryDerivationDatum p (c j)) - auxiliaryDerivationDatum p (c j) (iA p g) • C k) + (C k * C j - C j * C k) = 0

variable {p} in
theorem inv2_map_of_ne_zero {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {R m q : ℕ} {E : Matrix (Fin R) (Fin m) S}
    {W : Matrix (Fin R) (Fin q) S} {La : Matrix (Fin m) (Fin R) S} {La' : Matrix (Fin q) (Fin R) S} {g : S}
    (h : Inv2 E W La La' g) (h0 : f g ≠ 0) : Inv2 (E.map f) (W.map f) (La.map f) (La'.map f) (f g) := by
  obtain ⟨-, i1, i2, i3, i4⟩ := h
  have h1 : ∀ n, (g • (1 : Matrix (Fin n) (Fin n) S)).map f = f g • (1 : Matrix (Fin n) (Fin n) S') := fun n =>
    Matrix.ext fun i k => by
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply, apply_ite f, map_one,
        map_zero]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> rw [← Matrix.map_mul]
  exacts [by rw [i1, h1], by rw [i2, Matrix.map_zero _ (map_zero f)], by rw [i3, Matrix.map_zero _ (map_zero f)],
    by rw [i4, h1]]

theorem fc_integralSystemSolution (hp : 3 ≤ p) (d e R : ℕ) (act c up U T) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) (S lam)
    (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam) (H : Subgroup (padicInertiaSubgroup p)) (q : ℕ)
    (W : Fin q → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (a : Fin q → Fin (d + 1) → ℂ_[p]) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hδ : ∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) (hW : TwV p act c U H W a)
    (hSW : Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) S = Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) (Set.range W))
    (hWd : ∀ i, dZ p δ (W i) = 0)
    (m0 : Fin R → padicIntMvPowerSeries p (d + 1 + e))
    (hi : LinearIndependent (padicIntMvPowerSeries p (d + 1 + e)) (Fin.cons m0 W : Fin (q + 1) → Fin R → padicIntMvPowerSeries p (d + 1 + e)))
    (hd0 : dZ p δ m0 = 0) (hw0 : IsWeightZeroModTwistedValues p T W m0) (t u) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (hWe : IsThetaEigenOneAtTorsion c t T W) :
    ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) _)
      (La' : Matrix (Fin q) (Fin R) _) (g : _) (C : _) (C' : _) (B' : _),
      (∀ j, dZ p δ (fun r => E r j) = 0) ∧ IsFlatModWeightOne₂ p c T t u E (Matrix.of W).transpose La La' g C C' B' := by
  have hS := torsionTranslationRingHom_main p
  have hD := divisionLeadingForm_holds₂ p
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  have hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _ := fun i j r hr => hSA.2.2.1 r hr i j
  have hU := (hSA.2.2.2.2.2 t u hL).1
  haveI : IsDomain (padicIntMvPowerSeries p (d + 1 + e)) := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin (d + 1 + e)) ℤ_[p])
  obtain ⟨m, E, La, La', g, hm, hI, hE, hmax⟩ := exists_maximal_independent_family_mod (weightZeroKernelSubmodule hS T δ W) (Matrix.of W).transpose m0 ⟨hd0, hw0⟩
    fun x z h => by
      have := Fintype.linearIndependent_iff.1 hi (Fin.cons x z) (by
        rw [← h, Fin.sum_univ_succ]
        funext r
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm])
      exact ⟨this 0, funext fun i => this i.succ⟩
  let ι := padicIntSeriesInclusion p (d + 1 + e)
  have hι : ∀ f, ι f ∈ boundedFunctionSubring₂ hD hp _ := fun f => Bd_iA f
  have hιH : ∀ f, ι f ∈ polydiscFunctionSubring p _ := fun f => (hS _).1 f
  have hgb : ι g ≠ 0 := fun h => hI.1 (by
    ext I
    have := congrArg (coeff I) h
    rw [coeff_map, map_zero, ps_ι_eq, _root_.map_eq_zero] at this
    rw [map_zero]
    exact Subtype.ext this)
  have h3 : ∀ σ f, inertiaActionPowerSeriesHom act σ (ι f) = ι (openActionSubst p act σ f) := polydiscAction_iA
  choose la hla hla1 hla2 using id hWe
  obtain ⟨y, hy⟩ := hW
  obtain ⟨Cc, Cc', b', k1, k2, k3⟩ := connection_flat_mod_weight_one hS hD hp hB hL (H ⊓ H1) (hH.inter hSA.1)
    (fun σ hσ => hG.1.2 (hSA.2.1 hσ.2)) (fun σ hσ => hU σ hσ.2) (E.map ι) ((Matrix.of W).transpose.map ι)
    (La.map ι) (La'.map ι) (ι g) (Matrix.diagonal la) (fun _ _ => hι _) (fun _ _ => hι _) (fun _ _ => hι _)
    (fun _ _ => hι _) (hι g) (inv2_map_of_ne_zero ι hI hgb) (fun σ hσ => Matrix.ext fun i j => by
      have h1 := hmax (auxiliaryActionDatum p act U σ fun r => E r j) ⟨by rw [hδ σ hσ.1, (hE j).1, OpenGroupFoxCalculus.openActionSubst_map_zero],
        weight_zero_mod_twisted_stable hS hHT hL hT σ (hU σ hσ.2) (fun i => ⟨_, (hy i σ hσ.1).1⟩) (hE j).2⟩
      have h2 := congrArg ι (congrFun h1 i)
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_sum,
        map_add] at h2
      simp only [cocycleOverPadicComplex, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, Matrix.add_apply, h3]
      exact h2)
    (fun σ hσ => ⟨Matrix.diagonal fun i => ι (C (inertiaCyclotomicCharVal p σ) * th p (y i σ)), fun i j => by
      rw [Matrix.diagonal_apply]
      split_ifs
      exacts [hιH _, zero_mem _], Matrix.ext fun r i => by
      have h2 := congrArg ι (congrFun (hy i σ hσ.1).1 r)
      rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm] at h2
      rw [Matrix.mul_diagonal]
      refine Eq.trans ?_ h2
      simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_mul, map_sum, cocycleOverPadicComplex, Matrix.mul_apply, Matrix.map_apply, h3]
      rfl⟩)
    (Matrix.ext fun r i => by
      rw [Matrix.mul_diagonal, mul_comm]
      exact hla2 i r)
    (TorsionPointFibre.dv p δ) (fun ζ hζ => by
      obtain ⟨Hz, n, π, w, dl, y0, -, h⟩ := TorsionPointFibre.exists_isFibreCoordinates_mod_stable_lines hp hB hH hδ hSW hWd (fun σ hσ i => ⟨_, (hy i σ hσ).1⟩) hζ
      refine ⟨Hz, n, π, w, dl, y0, ?_⟩
      rw [Matrix.range_mulVecLin]
      exact h)
    (fun ζ hζ x => by
      rw [mulVec_cols _ x, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := TorsionPointFibre.vz_dotProduct_dv hS hζ δ fun r => E r j
      rw [(hE j).1, iA, map_zero, evZ_zero hS hζ] at h
      rw [smul_dotProduct]
      exact smul_eq_zero_of_right _ h)
    (fun ζ hζ => map_evZ_mul_twisted_values_eq hS hHT hL hT hWe hζ)
    fun ζ hζ x => by
      choose z hz using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 ((hE j).2 ζ hζ)
      refine ⟨∑ j, x j • z j, ?_⟩
      rw [mulVec_cols _ x, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, mulVec_cols _ (z j)]
      exact congrArg (x j • ·) (hz j).symm
  exact ⟨m, E, La, La', g, Cc, Cc', b', fun j => (hE j).1, hm, hI, k1, k2, k3⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
