import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.HorizontalForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.DifferentiableVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
  AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Du AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.OpenSubgroupModule.Sec (hasCyclotomicDeriv hasCyclotomicDeriv_map hasCyclotomicDeriv_add hasCyclotomicDeriv_smul hasCyclotomicDeriv_sum sc_S sc_S_span)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem continuous_of_preserves_vanishing_order (L : padicComplexPowerSeries p h →ₗ[ℂ_[p]] padicComplexPowerSeries p h) (hL : ∀ k f, mvSeriesVanishesToOrder k f → mvSeriesVanishesToOrder k (L f)) : Continuous L := by
  classical
  refine continuous_iff_continuousAt.2 fun f0 => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun I => ?_
  have e : ∀ f : padicComplexPowerSeries p h, coeff I (L f) =
      ∑ K ∈ multiIndicesDegreeLe h (multiIndexTotalDegree I), coeff K f * coeff I (L (monomial K 1)) := fun f => by
    have h1 := hL (multiIndexTotalDegree I) (f - ∑ K ∈ multiIndicesDegreeLe h (multiIndexTotalDegree I), coeff K f • (monomial K 1 : padicComplexPowerSeries p h))
      (fun K hK => by
        simp only [map_sub, map_sum, map_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, if_pos (mem_multiIndicesDegreeLe_iff.2 hK), sub_self]) I le_rfl
    simpa only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] using h1
  have hc : Continuous fun f : padicComplexPowerSeries p h => coeff I (L f) := (continuous_finsetSum _ fun K _ =>
    (WithPiTopology.continuous_coeff ℂ_[p] K).mul continuous_const).congr fun f => (e f).symm
  exact hc.continuousAt

def inversionLinearMap (p : ℕ) [Fact p.Prime] (h : ℕ) : padicComplexPowerSeries p h →ₗ[ℂ_[p]] padicComplexPowerSeries p h where
  toFun := inversionRingHom
  map_add' := map_add _
  map_smul' := fun c f => by
    rw [RingHom.id_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, inversionHom_apply_eq_invA (C c), invA_C]

theorem continuous_iL : Continuous (inversionLinearMap p h) := continuous_of_preserves_vanishing_order _ fun k f hf => inversion_mem_higherOrderIdeal (k := k) f hf

theorem PD_apply {a : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} {x w : Fin R → padicComplexPowerSeries p h} (ha : hasCyclotomicDeriv a x w) (r : Fin R) :
    hasCyclotomicDeriv (fun σ => a σ r) (x r) (w r) :=
  hasCyclotomicDeriv_map (LinearMap.proj r : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] padicComplexPowerSeries p h) (continuous_apply r) ha

theorem PD_dotProduct {a b : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} {x y w z : Fin R → padicComplexPowerSeries p h} (ha : hasCyclotomicDeriv a x w)
    (hb : hasCyclotomicDeriv b y z) : hasCyclotomicDeriv (fun σ => a σ ⬝ᵥ b σ) (x ⬝ᵥ y) (w ⬝ᵥ y + x ⬝ᵥ z) := by
  have := hasCyclotomicDeriv_sum Finset.univ fun r _ => hasCyclotomicDeriv_smul (PD_apply ha r) (PD_apply hb r)
  simpa only [smul_eq_mul, Finset.sum_add_distrib, dotProduct] using this

theorem PD_const_dotProduct (φ : Fin R → padicComplexPowerSeries p h) {b : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} {y z : Fin R → padicComplexPowerSeries p h}
    (hb : hasCyclotomicDeriv b y z) : hasCyclotomicDeriv (fun σ => φ ⬝ᵥ b σ) (φ ⬝ᵥ y) (φ ⬝ᵥ z) := by
  simpa only [zero_dotProduct, zero_add] using PD_dotProduct (OpenSubgroupModule.Sec.hasCyclotomicDeriv_const φ) hb

theorem exists_PD_koszulVector (φ : Fin R → padicComplexPowerSeries p h) {a b : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h} {x y w z : Fin R → padicComplexPowerSeries p h}
    (ha : hasCyclotomicDeriv a x w) (hb : hasCyclotomicDeriv b y z) : ∃ t, hasCyclotomicDeriv (fun σ => koszulVector₂ φ (a σ) (b σ)) (koszulVector₂ φ x y) t := by
  have e : ∀ a b, koszulVector₂ φ a b = (φ ⬝ᵥ a) • b + ((-φ) ⬝ᵥ b) • a := fun a b => by
    rw [neg_dotProduct, neg_smul, ← sub_eq_add_neg, koszulVector₂]
  simp only [e]
  exact ⟨_, hasCyclotomicDeriv_add (hasCyclotomicDeriv_smul (PD_const_dotProduct φ ha) hb) (hasCyclotomicDeriv_smul (PD_const_dotProduct (-φ) hb) ha)⟩

theorem PD_form_leibniz (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) {a b : padicInertiaSubgroup p → Fin R → padicComplexPowerSeries p h}
    {x y w z : Fin R → padicComplexPowerSeries p h} (ha : hasCyclotomicDeriv a x w) (hb : hasCyclotomicDeriv b y z) :
    hasCyclotomicDeriv (fun σ => (inversionRingHom ∘ b σ) ⬝ᵥ (B *ᵥ a σ)) ((inversionRingHom ∘ y) ⬝ᵥ (B *ᵥ x))
      ((inversionRingHom ∘ z) ⬝ᵥ (B *ᵥ x) + (inversionRingHom ∘ y) ⬝ᵥ (B *ᵥ w)) :=
  PD_dotProduct (a := fun σ => inversionRingHom ∘ b σ) (b := fun σ => B *ᵥ a σ)
    (OpenSubgroupModule.Sec.hasCyclotomicDeriv_pi fun r => hasCyclotomicDeriv_map (inversionLinearMap p h) continuous_iL (PD_apply hb r))
    (OpenSubgroupModule.Sec.hasCyclotomicDeriv_pi fun r => PD_const_dotProduct (B r) ha)

theorem exists_differentiable_vectors_span_jets {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    (hS : OpenSubgroupModule.Sen p act N U T) (k : ℕ) : ∃ (n : Fin R → ℕ) (M : (Σ r : Fin R, Fin (n r)) → Fin R → padicComplexPowerSeries p h),
      (∀ l, M l ∈ sc_S act N U T) ∧ spansModIdeal (higherOrderIdeal h k) M := by
  classical
  choose s hs hZ using fun r : Fin R => sc_S_span hS k (Pi.single r 1)
  choose n f g hg using fun r => Submodule.mem_span_set'.1 (hs r)
  refine ⟨n, fun l => (g l.1 l.2).1, fun l => (g l.1 l.2).2, fun a => ⟨fun l => a l.1 * C (f l.1 l.2), fun i => ?_⟩⟩
  have e : a i - ∑ l : (Σ r : Fin R, Fin (n r)), a l.1 * C (f l.1 l.2) * (g l.1 l.2).1 i =
      ∑ r, a r * ((Pi.single r 1 : Fin R → padicComplexPowerSeries p h) i - s r i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Fintype.sum_sigma]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [← hg r, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, smul_eq_C_mul, mul_assoc]
  rw [e]
  exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (hZ r i)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.FormLeibnizRule₂
