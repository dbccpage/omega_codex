import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.TwistedPureWeight
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.PureWeightSpan

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_tw_atEveryPrime (hp3 : 2 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (Z : Submodule (padicComplexPowerSeries p (d + 1 + e)) (Fin R → padicComplexPowerSeries p (d + 1 + e)))
    (hk : ∀ x ∈ vectorsVanishingToOrder (p := p) (d + 1 + e) R k, x ∈ Z) (hρ : ∀ σ ∈ H, ∀ x ∈ Z, semilinearVectorAction₂ p act U σ x ∈ Z)
    (hΘ : ∀ x ∈ Z, senThetaOperator c t T x ∈ Z) (w : ℤ) (x : Fin R → padicComplexPowerSeries p (d + 1 + e))
    (hx : ∀ σ ∈ H, senThetaOperator c t T (semilinearVectorAction₂ p act U σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) -
      (w : ℂ_[p]) • (semilinearVectorAction₂ p act U σ x - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) • x) ∈ Z) :
    senThetaOperator c t T x - (w : ℂ_[p]) • x ∈ Z := by
  obtain ⟨Hz, N, M, wt, hHz, h1, h2, h3⟩ := exists_pure_weight_jet_family_atEveryPrime hp3 hB hL k
  have hH' : IsOpen ((H ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter hHz
  refine weight_of_weight_modulo_weight_vectors_atEveryPrime (by omega) (Z.restrictScalars ℂ_[p]) hH'
    (fun σ => AddMonoidHom.ofMapSub (semilinearVectorAction₂ p act U σ) fun a b => (actV_sub act U σ a b).symm)
    (fun σ _ a y => ?_) (fun σ hσ y hy => hρ σ hσ.1 y hy) (senThetaOperator c t T) hΘ M wt
    (fun σ hσ l => hk _ fun r => ?_) (fun l => hk _ fun r => ?_) (fun y => ?_) w x (fun σ hσ => hx σ hσ.1)
  · show semilinearVectorAction₂ p act U σ (a • y) = (σ • a) • semilinearVectorAction₂ p act U σ y
    rw [smul_eq_C_smul_vector, vectorAction_smul, seriesAction_C₂, ← smul_eq_C_smul_vector]
  · rw [smul_eq_C_smul_vector]
    exact h1 σ hσ.2 l r
  · rw [smul_eq_C_smul_vector]
    exact h2 l r
  · obtain ⟨a, ha⟩ := h3 y
    refine ⟨a, hk _ fun r => ?_⟩
    have := ha r
    simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul] using this

theorem senOperator_eigen_mod_of_twisted_pure_weight_atEveryPrime (hp3 : 2 ≤ p) {d e R : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))}
    {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))} (hB : Bare p d e R act c up U T)
    {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)} {u : Fin e → padicComplexPowerSeries p (d + 1 + e)}
    (hL : isLogHodgeTateDecomposition p d e c up t u) (k : ℕ) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (Z : Submodule (padicComplexPowerSeries p (d + 1 + e)) (Fin R → padicComplexPowerSeries p (d + 1 + e)))
    (hk : ∀ x ∈ vectorsVanishingToOrder (p := p) (d + 1 + e) R k, x ∈ Z) (hρ : ∀ σ ∈ H, ∀ x ∈ Z, semilinearVectorAction₂ p act U σ x ∈ Z)
    (hΘ : ∀ x ∈ Z, senThetaOperator c t T x ∈ Z)
    (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p])
    (hy : ∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • a j - a j)
    (w : ℤ) (v : Fin R → padicComplexPowerSeries p (d + 1 + e))
    (hv : ∀ σ ∈ H, semilinearVectorAction₂ p act U σ v - (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) *
      MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ))) • v ∈ Z) :
    senThetaOperator c t T v - (C (w : ℂ_[p]) + ∑ j, C (a j) * t j) • v ∈ Z := by
  have hHT := hB.1
  have hH' : IsOpen ((H ⊓ act.G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hH.inter act.G_open
  have hB0 : constantCoeff (∑ j, C (-a j) * t j) = 0 := constantCoeff_sum_C_mul_eq_zero _ (constantCoeff_th_coordinate hHT hL)
  obtain ⟨g, hg⟩ : ∃ g, g = formalSeriesExp (∑ j, C (-a j) * t j) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = senThetaOperator c t T (g • v) - (w : ℂ_[p]) • (g • v) := ⟨_, rfl⟩
  have hlin : ∀ F, senDerivation₂ p d e c t F = 0 →
      senThetaOperator c t T (F • g • v) - (w : ℂ_[p]) • (F • g • v) = F • D := by
    intro F hF
    funext r
    rw [hD, smul_eq_C_smul_vector, smul_eq_C_smul_vector]
    simp only [Pi.sub_apply, senThetaOperator_smul c t T F, hF, Pi.smul_apply, smul_eq_mul]
    ring
  have hThZ : ∀ x ∈ Z, senThetaOperator c t T x - (w : ℂ_[p]) • x ∈ Z :=
    fun x hx => Z.sub_mem (hΘ x hx) (by rw [smul_eq_C_smul_vector]; exact Z.smul_mem _ hx)
  have key : ∀ (n : ℕ) (L : List (Fin e)), k + 1 ≤ L.length + n →
      (L.map u).prod • D ∈ Z := by
    intro n
    induction n with
    | zero =>
      intro L hLk
      refine hk _ fun r => ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      refine mvSeriesVanishesToOrder_mul_left k _ _ ((mvSeriesVanishesToOrder_iff_le_order k _).2 (le_trans ?_ (monomial_invariant_and_length_le_order hHT hL L).2.2))
      exact_mod_cast hLk
    | succ n ih =>
      intro L hLk
      obtain ⟨hm1, hm2, -⟩ := monomial_invariant_and_length_le_order hHT hL L
      rw [← hlin _ hm1]
      refine tr_tw_atEveryPrime hp3 hB hL k hH' Z hk (fun σ hσ => hρ σ hσ.1) hΘ w _ fun σ hσ => ?_
      have hκ := exp_factor_mul_map_th_eq hHT hL σ hσ.2 (y σ) a (hy σ hσ.1)
      rw [← hg] at hκ
      have hU0 := constantCoeff_sum_C_mul_eq_zero (fun l => up l (toV p (y σ))) (u_const hHT hL)
      have hE := senDerivation_formalSeriesExp c t hU0
      rw [E_lin_u hHT hL, mul_zero] at hE
      obtain ⟨G, hG⟩ := exists_formalSeriesExp_eq_one_add_mul hU0
      generalize formalSeriesExp (∑ l, C (up l (toV p (y σ))) * u l) = κ at hκ hE hG
      have hz := hv σ hσ.1
      generalize (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w = x at hz ⊢
      generalize MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) = Y at hz hκ
      have e1 : semilinearVectorAction₂ p act U σ ((L.map u).prod • g • v) - x • ((L.map u).prod • g • v) =
          ((L.map u).prod * semilinearSeriesAction₂ p act σ g) • (semilinearVectorAction₂ p act U σ v - (C x * Y) • v) +
            ((L.map u).prod * C x * (κ - 1)) • g • v := by
        rw [vectorAction_smul, vectorAction_smul, hm2 σ hσ.2, smul_eq_C_smul_vector]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination ((L.map u).prod * C x * v r) * hκ
      have e2 : senDerivation₂ p d e c t ((L.map u).prod * C x * (κ - 1)) = 0 := by
        have h1 : senDerivation₂ p d e c t 1 = 0 := by simpa using senDerivation_C c t 1
        rw [senDerivation_mul, senDerivation_mul, hm1, senDerivation_C, senDerivation_sub, hE, h1]
        ring
      rw [e1, map_add, smul_add, add_sub_add_comm, hlin _ e2]
      refine Submodule.add_mem _ (hThZ _ (Z.smul_mem _ hz)) ?_
      have e3 : ((L.map u).prod * C x * (κ - 1)) • D =
          ∑ l, (C x * C (up l (toV p (y σ))) * G) • ((l :: L).map u).prod • D := by
        rw [hG, add_sub_cancel_left, Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [smul_smul, List.map_cons, List.prod_cons]
        congr 1
        ring
      rw [e3]
      exact Submodule.sum_mem _ fun l _ => Z.smul_mem _ (ih (l :: L) (by rw [List.length_cons]; omega))
  have hD0 := Z.smul_mem (formalSeriesExp (-∑ j, C (-a j) * t j)) (key (k + 1) [] (by simp))
  have hinv := formalSeriesExp_mul_formalSeriesExp_neg hB0
  have hEg := senDerivation_formalSeriesExp c t hB0
  rw [E_lin_t hHT hL, ← hg] at hEg
  rw [← hg] at hinv
  have hneg : ∑ j, C (-a j) * t j = -∑ j, C (a j) * t j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_neg, neg_mul]
  generalize formalSeriesExp (-∑ j, C (-a j) * t j) = g' at hD0 hinv
  rw [hneg] at hEg
  convert hD0 using 1
  funext r
  rw [hD, smul_eq_C_smul_vector]
  simp only [Pi.sub_apply, senThetaOperator_smul c t T g, hEg, Pi.smul_apply, smul_eq_mul, List.map_nil, List.prod_nil]
  linear_combination (-(senThetaOperator c t T v r - (C (w : ℂ_[p]) + ∑ j, C (a j) * t j) * v r)) * hinv

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
