import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.DivisionByCoordinates

namespace AbsoluteGrothendieck.TransportRankOne.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

attribute [local irreducible] evZ

theorem matrix_mul_apply_mem {A : Type} [CommRing A] {S : Subring A} {l m n : ℕ} {M : Matrix (Fin l) (Fin m) A}
    {N : Matrix (Fin m) (Fin n) A} (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) (i : Fin l) (j : Fin n) :
    (M * N) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

abbrev padicIntSeriesInclusion (p : ℕ) [Fact p.Prime] (h : ℕ) : padicIntMvPowerSeries p h →+* padicComplexPowerSeries p h := MvPowerSeries.map (rankOneBaseCp p).ι

def weightZeroKernelVectors (hS : TorsionTranslationRingHom p) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]) : Submodule (padicIntMvPowerSeries p (d + 1 + e)) (Fin R → padicIntMvPowerSeries p (d + 1 + e)) where
  carrier := {v | dZ p δ v = 0 ∧ HasWeightZeroValues p T v}
  add_mem' := fun {a b} ha hb => ⟨by
    have := congrArg₂ (· + ·) ha.1 hb.1
    simpa only [dZ, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this, fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((a + b) r))) = (fun r => evZ p ζ (iA p (a r))) + fun r => evZ p ζ (iA p (b r)) :=
      funext fun r => by
        rw [Pi.add_apply, Pi.add_apply, ← evZ_add hS hζ ((hS _).1 _) ((hS _).1 _), iA, map_add]; rfl
    rw [e, Matrix.mulVec_add, ha.2 ζ hζ, hb.2 ζ hζ, add_zero]⟩
  zero_mem' := ⟨by simp [dZ], fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((0 : Fin R → padicIntMvPowerSeries p (d + 1 + e)) r))) = 0 :=
      funext fun r => by rw [Pi.zero_apply, iA, map_zero, evZ_zero hS hζ]; rfl
    rw [e, Matrix.mulVec_zero]⟩
  smul_mem' := fun a b hb => ⟨by
    have := congrArg (a * ·) hb.1
    simpa only [dZ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_zero] using this, fun ζ hζ => by
    have e : (fun r => evZ p ζ (iA p ((a • b) r))) = evZ p ζ (iA p a) • fun r => evZ p ζ (iA p (b r)) :=
      funext fun r => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← evZ_mul hS hζ ((hS _).1 _) ((hS _).1 _),
          iA, map_mul]; rfl
    rw [e, Matrix.mulVec_smul, hb.2 ζ hζ, smul_zero]⟩

theorem hasWeightZeroValues_stable (hS : TorsionTranslationRingHom p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (hT : ∀ i j, T i j ∈ polydiscFunctionSubring p _) {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))} (σ : padicInertiaSubgroup p)
    (hU : cocycleOverPadicComplex p U σ * T.map (semilinearSeriesAction₂ p act σ) = (cocycleOverPadicComplex p U σ).map (senDerivation₂ p d e c t) + T * cocycleOverPadicComplex p U σ)
    {v : Fin R → padicIntMvPowerSeries p (d + 1 + e)} (hv : HasWeightZeroValues p T v) : HasWeightZeroValues p T (auxiliaryActionDatum p act U σ v) := by
  intro ζ hζ
  obtain ⟨ζ0, h0, h1⟩ := ev_s_ex (act := act) hS hζ σ
  have hUH : ∀ i j, cocycleOverPadicComplex p U σ i j ∈ polydiscFunctionSubring p _ := fun i j => (hS _).1 _
  have e1 : (fun r => evZ p ζ (iA p (auxiliaryActionDatum p act U σ v r))) =
      ((cocycleOverPadicComplex p U σ).map (evZ p ζ)).mulVec fun r => σ • evZ p ζ0 (iA p (v r)) := by
    funext r
    have : iA p (auxiliaryActionDatum p act U σ v r) = ∑ k, cocycleOverPadicComplex p U σ r k * inertiaActionPowerSeriesHom act σ (iA p (v k)) := by
      simp only [polydiscAction_iA]
      exact (map_sum (padicIntSeriesInclusion p _) _ _).trans (Finset.sum_congr rfl fun k _ => map_mul (padicIntSeriesInclusion p _) _ _)
    rw [this, evZ_sum hS hζ _ fun k => mul_mem (hUH r k) (inertiaAction_mem_polydiscFunctionSubring hS σ ((hS _).1 _))]
    exact Finset.sum_congr rfl fun k _ => by
      rw [evZ_mul hS hζ (hUH r k) (inertiaAction_mem_polydiscFunctionSubring hS σ ((hS _).1 _)), h1 _ ((hS _).1 _)]; rfl
  have hsT : ∀ i j, T.map (semilinearSeriesAction₂ p act σ) i j ∈ polydiscFunctionSubring p _ := fun i j => by
    rw [Matrix.map_apply, actA_eq_inertiaActionPowerSeriesHom]; exact inertiaAction_mem_polydiscFunctionSubring hS σ (hT i j)
  have e2 : T.map (evZ p ζ) * (cocycleOverPadicComplex p U σ).map (evZ p ζ) =
      (cocycleOverPadicComplex p U σ).map (evZ p ζ) * (T.map (evZ p ζ0)).map fun a => σ • a := by
    have e3 : (T.map (evZ p ζ0)).map (fun a => σ • a) = (T.map (semilinearSeriesAction₂ p act σ)).map (evZ p ζ) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.map_apply]
      rw [actA_eq_inertiaActionPowerSeriesHom, h1 _ (hT i j)]
    rw [e3, ← matrix_map_evZ_mul hS hζ hT hUH, ← matrix_map_evZ_mul hS hζ hUH hsT, hU]
    refine Matrix.ext fun i j => ?_
    have := E_mem_polydiscFunctionSubring_and_evZ_eq_zero hS hHT hL hζ (hUH i j)
    exact ((evZ_add hS hζ this.1 (matrix_mul_apply_mem hT hUH i j)).trans (by rw [this.2, zero_add]; rfl)).symm
  rw [e1, Matrix.mulVec_mulVec, e2, ← Matrix.mulVec_mulVec, ← AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.inertia_smul_mulVec₃, hv ζ0 h0]
  have : (fun j : Fin R => σ • (0 : Fin R → ℂ_[p]) j) = 0 := funext fun _ => AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂.inertia_smul_zero₄ σ
  rw [this, Matrix.mulVec_zero]

theorem matrix_map_E_eq_sum_smul_map_dth {l n : ℕ} (M : Matrix (Fin l) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) :
    M.map (senDerivation₂ p d e c t) = ∑ j, t j • M.map (auxiliaryDerivationDatum p (c j)) := by
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sz_E_eq]

theorem gauge_identity_combination {A : Type} [CommRing A] {n e R m : ℕ} (t : Fin n → A) (u : Fin e → A) (g χ : A) (dg : Fin n → A)
    (Ub T sT : Matrix (Fin R) (Fin R) A) (E sE : Matrix (Fin R) (Fin m) A) (cc : Matrix (Fin m) (Fin m) A)
    (dU : Fin n → Matrix (Fin R) (Fin R) A) (dE dsE : Fin n → Matrix (Fin R) (Fin m) A)
    (dc : Fin n → Matrix (Fin m) (Fin m) A) (a sa : Fin n → Matrix (Fin R) (Fin m) A)
    (a' sa' : Fin e → Matrix (Fin R) (Fin m) A)
    (h3 : ∑ j, t j • dsE j + sT * sE = ∑ j, (χ * t j) • sa j + ∑ l, u l • sa' l)
    (hΘ : ∑ j, t j • dE j + T * E = ∑ j, t j • a j + ∑ l, u l • a' l)
    (hU : Ub * sT = ∑ j, t j • dU j + T * Ub)
    (h4 : ∀ j, g • (Ub * dsE j + dU j * sE) + dg j • (Ub * sE) = E * dc j + dE j * cc)
    (hg : g • (Ub * sE) = E * cc) :
    ∑ j, t j • (dg j • (Ub * sE) + (g * χ) • (Ub * sa j) - (a j * cc + E * dc j)) +
      ∑ l, u l • (g • (Ub * sa' l) - a' l * cc) = 0 := by
  have b1 := congrArg (Ub * ·) h3
  have b2 := congrArg (· * cc) hΘ
  have b3 := congrArg (· * sE) hU
  have b4 := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => congrArg (t j • ·) (h4 j)
  have b5 := congrArg (T * ·) hg
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_smul, smul_comm (t _) g, smul_comm (u _) g, smul_comm (t _) χ, ← Finset.smul_sum] at b1 b2 b3 b4 b5 ⊢
  linear_combination (norm := module) b4 - g • b1 + b2 + g • b3 + b5

theorem gauge_rule_connection_matrix {A : Type} [CommRing A] [IsDomain A] {R m : ℕ} (g sg χ dg : A) (hg0 : g ≠ 0)
    (U : Matrix (Fin R) (Fin R) A) (E sE a sa : Matrix (Fin R) (Fin m) A) (La : Matrix (Fin m) (Fin R) A)
    (cc dc C sC : Matrix (Fin m) (Fin m) A) (h1 : La * E = g • (1 : Matrix (Fin m) (Fin m) A))
    (h2 : dg • (U * sE) + (g * χ) • (U * sa) = a * cc + E * dc) (h3 : g • (U * sE) = E * cc)
    (h4 : g • a = E * C) (h5 : sg • sa = sE * sC) :
    g • (cc * (χ • sC)) = sg • (C * cc + g • dc - dg • cc) := by
  have b3 := congrArg (· * sC) h3
  have b4 := congrArg (· * cc) h4
  have b5 := congrArg (U * ·) h5
  have h6 : E * (g • (cc * (χ • sC))) = E * (sg • (C * cc + g • dc - dg • cc)) := by
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at b3 b4 b5 ⊢
    linear_combination (norm := module) (g * sg) • h2 - (g * χ) • b3 - (g * g * χ) • b5 + sg • b4 - (sg * dg) • h3
  have h7 := congrArg (La * ·) h6
  simp only [← Matrix.mul_assoc La E, h1, Matrix.smul_mul, Matrix.one_mul] at h7
  exact smul_right_injective _ hg0 h7

theorem ev_smulM (hS : TorsionTranslationRingHom p) {h l n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {a : padicComplexPowerSeries p h}
    {M : Matrix (Fin l) (Fin n) (padicComplexPowerSeries p h)} (ha : a ∈ polydiscFunctionSubring p h) (hM : ∀ i j, M i j ∈ polydiscFunctionSubring p h) :
    (a • M).map (evZ p ζ) = evZ p ζ a • M.map (evZ p ζ) :=
  Matrix.ext fun i j => evZ_mul hS hζ ha (hM i j)

theorem ev_addM (hS : TorsionTranslationRingHom p) {h l n : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)
    {M N : Matrix (Fin l) (Fin n) (padicComplexPowerSeries p h)} (hM : ∀ i j, M i j ∈ polydiscFunctionSubring p h) (hN : ∀ i j, N i j ∈ polydiscFunctionSubring p h) :
    (M + N).map (evZ p ζ) = M.map (evZ p ζ) + N.map (evZ p ζ) :=
  Matrix.ext fun i j => evZ_add hS hζ (hM i j) (hN i j)

theorem gauge_rule_coefficients (hD : PowerSeriesDivisionStep p) (hp : 3 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ act.G) (Ub : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (hU : Ub * T.map (semilinearSeriesAction₂ p act σ) = Ub.map (senDerivation₂ p d e c t) + T * Ub)
    (E : Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e))) (cc : Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (g : padicComplexPowerSeries p (d + 1 + e)) (a : Fin (d + 1) → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin R) (Fin m) (padicComplexPowerSeries p (d + 1 + e)))
    (hUB : ∀ i j, Ub i j ∈ boundedFunctionSubring₂ hD hp _) (hEB : ∀ i j, E i j ∈ boundedFunctionSubring₂ hD hp _) (hcB : ∀ i j, cc i j ∈ boundedFunctionSubring₂ hD hp _)
    (hgB : g ∈ boundedFunctionSubring₂ hD hp _) (haB : ∀ k i j, a k i j ∈ boundedFunctionSubring₂ hD hp _) (haB' : ∀ k i j, a' k i j ∈ boundedFunctionSubring₂ hD hp _)
    (hΘ : E.map (senDerivation₂ p d e c t) + T * E = ∑ j, t j • a j + ∑ l, u l • a' l)
    (hg : g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc) (j : Fin (d + 1)) :
    auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) + (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) =
      a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j)) := by
  obtain ⟨h1, h2⟩ := action_logarithmSolution_eq_cyclotomic hHT hL σ hσ
  simp only [actA_eq_inertiaActionPowerSeriesHom] at h1 h2
  have h1' : ∀ j, inertiaActionPowerSeriesHom act σ (t j) = C (chi p (σ : padicAbsGaloisGroup p)) * t j := h1
  have hT : T.map (semilinearSeriesAction₂ p act σ) = T.map (inertiaActionPowerSeriesHom act σ) := Matrix.ext fun _ _ => actA_eq_inertiaActionPowerSeriesHom _ _
  have h3 : ∑ j, t j • (E.map (inertiaActionPowerSeriesHom act σ)).map (auxiliaryDerivationDatum p (c j)) + T.map (inertiaActionPowerSeriesHom act σ) * E.map (inertiaActionPowerSeriesHom act σ) =
      ∑ j, (C (chi p (σ : padicAbsGaloisGroup p)) * t j) • (a j).map (inertiaActionPowerSeriesHom act σ) + ∑ l, u l • (a' l).map (inertiaActionPowerSeriesHom act σ) := by
    rw [matrix_map_E_eq_sum_smul_map_dth] at hΘ
    refine Matrix.ext fun i k => ?_
    have := congrArg (inertiaActionPowerSeriesHom act σ) (congrFun (congrFun hΘ i) k)
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul, map_add, map_sum, map_mul, h1', h2, dth_polydiscAction hHT σ hσ] at this ⊢
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∀ j, g • (Ub * (E.map (inertiaActionPowerSeriesHom act σ)).map (auxiliaryDerivationDatum p (c j)) + Ub.map (auxiliaryDerivationDatum p (c j)) * E.map (inertiaActionPowerSeriesHom act σ)) +
      auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) = E * cc.map (auxiliaryDerivationDatum p (c j)) + E.map (auxiliaryDerivationDatum p (c j)) * cc := fun j => by
    rw [← matrix_map_dth_mul, ← matrix_map_dth_smul, hg, matrix_map_dth_mul]
  have h5 : ∑ j, t j • (auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) +
      (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) - (a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j)))) +
      ∑ l, u l • (g • (Ub * (a' l).map (inertiaActionPowerSeriesHom act σ)) - a' l * cc) = 0 := by
    rw [hT, matrix_map_E_eq_sum_smul_map_dth] at hU
    rw [matrix_map_E_eq_sum_smul_map_dth] at hΘ
    exact gauge_identity_combination t u g _ _ Ub T _ E _ cc _ _ _ _ a _ a' _ h3 hΘ hU h4 hg
  have hs : ∀ {f}, f ∈ boundedFunctionSubring₂ hD hp _ → inertiaActionPowerSeriesHom act σ f ∈ boundedFunctionSubring₂ hD hp _ := fun hf => bounded_twisted_substitution _ _ hf
  rw [← sub_eq_zero]
  refine Matrix.ext fun i k => ?_
  refine eq_zero_of_sum_coordinates_mul_eq_zero hD hp hHT hL (fun j => (auxiliaryDerivationDatum p (c j) g • (Ub * E.map (inertiaActionPowerSeriesHom act σ)) +
      (g * C (chi p (σ : padicAbsGaloisGroup p))) • (Ub * (a j).map (inertiaActionPowerSeriesHom act σ)) - (a j * cc + E * cc.map (auxiliaryDerivationDatum p (c j))) :
        Matrix (Fin R) (Fin m) _) i k)
    (fun l => (g • (Ub * (a' l).map (inertiaActionPowerSeriesHom act σ)) - a' l * cc : Matrix (Fin R) (Fin m) _) i k) (fun j => ?_) (fun l => ?_) ?_ j
  · exact sub_mem (add_mem (mul_mem (dth_mem_B_of_mem hD hp _ hgB) (matrix_mul_apply_mem hUB (fun _ _ => hs (hEB _ _)) i k))
      (mul_mem (mul_mem hgB (bounded_C₂ _)) (matrix_mul_apply_mem hUB (fun _ _ => hs (haB j _ _)) i k)))
      (add_mem (matrix_mul_apply_mem (haB j) hcB i k) (matrix_mul_apply_mem hEB (fun _ _ => dth_mem_B_of_mem hD hp _ (hcB _ _)) i k))
  · exact sub_mem (mul_mem hgB (matrix_mul_apply_mem hUB (fun _ _ => hs (haB' l _ _)) i k)) (matrix_mul_apply_mem (haB' l) hcB i k)
  · have := congrFun (congrFun h5 i) k
    rwa [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply] at this

end
end AbsoluteGrothendieck.TransportRankOne.Fl
