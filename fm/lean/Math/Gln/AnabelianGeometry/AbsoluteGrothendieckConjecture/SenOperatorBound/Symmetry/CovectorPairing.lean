import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Symmetry.CharacterSlope

namespace AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
  AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem semilinearMatrixAction_const_eq_smul (σ : padicInertiaSubgroup p) (a : ℂ_[p]) :
    semilinearMatrixAction p (repMatrixComplexPadic p (log_B1 p)) σ (fun _ => a) = fun _ => σ • a := by
  funext i
  fin_cases i
  simp only [semilinearMatrixAction, repMatrixComplexPadic, log_B1, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  show padicIntToComplexPadic p ((1 : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0) * _ = _
  simp

theorem left_key {I : Type} [Fintype I] [DecidableEq I] (H H' : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (s : I → ℂ_[p]) (k : ℤ) (hHo : IsOpen (H' : Set (padicInertiaSubgroup p)))
    (hs : ∀ σ ∈ H', ∀ j', ∑ j, s j * repMatrixComplexPadic p B σ j j' = cyclotomicCharPow p σ k * (σ • s j'))
    (u w : I → ℂ_[p]) (hd : hasSenDerivAt p H (repMatrixComplexPadic p B) u w) :
    hasSenDerivAt p H' (repMatrixComplexPadic p (log_B1 p)) (fun _ => ∑ i, s i * u i)
      (fun _ => ∑ i, s i * w i - (k : ℂ_[p]) * ∑ i, s i * u i) := by
  obtain ⟨-, Hv, hHv, -, hfix, hlim⟩ := hd
  set a := ∑ i, s i * u i with ha
  have hrho : ∀ σ ∈ H', ∑ i, s i * semilinearMatrixAction p (repMatrixComplexPadic p B) σ u i =
      cyclotomicCharPow p σ k * (σ • a) := by
    intro σ hσ
    simp only [semilinearMatrixAction, tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ j, ∑ i, s i * (repMatrixComplexPadic p B σ i j * σ • u j) =
        (∑ i, s i * repMatrixComplexPadic p B σ i j) * σ • u j := by
      intro j; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e, hs σ hσ, ha]
    have hsum : σ • (∑ i, s i * u i) = ∑ i, σ • (s i * u i) :=
      map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show σ • (s j * u j) = σ • s j * σ • u j from
        map_mul (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _]; ring
  have hX : Tendsto (fun σ => (cyclotomicCharCp p σ - 1)⁻¹ * (cyclotomicCharPow p σ k * (σ • a) - a))
      (𝓝[{σ | σ ∈ Hv ⊓ H' ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 (∑ i, s i * w i)) := by
    have t := (tendsto_vectorSupNorm_sub_iff p _ w).1 hlim
    have t2 := tendsto_finsetSum Finset.univ (fun i _ => ((tendsto_pi_nhds.1 t i).const_mul (s i)))
    refine (t2.mono_left (nhdsWithin_mono _ fun σ hσ => ⟨hσ.1.1, hσ.2⟩)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [← hrho σ hσ.1.2, ha, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hv ⊓ H', by rw [Subgroup.coe_inf]; exact hHv.inter hHo, inf_le_right,
    fun σ hσ h1 => ?_, ?_⟩
  · rw [semilinearMatrixAction_const_eq_smul]
    have e := hrho σ hσ.2
    rw [hfix σ hσ.1 h1] at e
    have : cyclotomicCharPow p σ k = 1 := by simp [cyclotomicCharPow, h1]
    rw [this, one_mul] at e
    funext i; exact e.symm
  · refine (tendsto_vectorSupNorm_sub_iff p _ _).2 (tendsto_pi_nhds.2 fun i => ?_)
    simp only [semilinearMatrixAction_const_eq_smul]
    set S := {σ | σ ∈ Hv ⊓ H' ∧ inertiaCyclotomicChar p σ ≠ 1}
    have hsl := tendsto_cyclotomicCharCp_zpow_slope p (-k) S fun σ hσ => hσ.2
    have hpw : Tendsto (fun σ => (cyclotomicCharCp p σ) ^ (-k)) (𝓝[S] 1) (𝓝 1) := by
      have := (chiC_tendsto p S).zpow₀ (-k) (Or.inl one_ne_zero)
      rwa [one_zpow] at this
    have hT := (hsl.mul_const a).add (hpw.mul hX)
    have hv : ((-k : ℤ) : ℂ_[p]) * a + 1 * ∑ i, s i * w i = ∑ i, s i * w i - (k : ℂ_[p]) * a := by
      push_cast; ring
    rw [hv] at hT
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hne := cyclotomicCharCp_sub_one_ne_zero p hσ.2
    have hx0 : cyclotomicCharCp p σ ≠ 0 := by
      simp only [cyclotomicCharCp, ne_eq, map_eq_zero, PadicInt.coe_eq_zero]
      exact Units.ne_zero _
    have hkk : cyclotomicCharCp p σ ^ (-k) * cyclotomicCharCp p σ ^ k = 1 := by
      rw [← zpow_add₀ hx0]; simp
    rw [cyclotomicCharPow_eq_zpow₂]
    generalize cyclotomicCharCp p σ ^ (-k) = y at hkk ⊢
    generalize cyclotomicCharCp p σ ^ k = z at hkk ⊢
    generalize (cyclotomicCharCp p σ - 1)⁻¹ = q
    linear_combination (q * (σ • a)) * hkk

end
end AbsoluteGrothendieck.SenOperatorTraceBound.SymmetryWeightVectors
