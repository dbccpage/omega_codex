import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  (Y : leafFunctionData S L)

theorem taylorCharOfLift_eq (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) (n : ℕ)
    (f : S.PS) : taylorCharOfLift Y χ n f = AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (Y.jt n f) :=
  AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ _

theorem taylorCharOfLift_sF_mul_ds (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {f : S.PS} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n)) :
    taylorCharOfLift Y χ n (Y.sF * Y.ds f) = X 0 * pderiv (R := ℂ_[p]) 0 (taylorCharOfLift Y χ n f) := by
  have hsF := Y.leafCoord_mem _ (Y.rho_mem n)
  have hds : Y.ds f ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n) := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf
  have hT := (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionRingHom_holds S L Y) χ hχ
  simp only [taylorCharOfLift]
  rw [Y.jt_mul n hn _ hsF _ hds, hT.2.1, Y.levelRestriction_leafCoord n hn, Y.levelRestriction_leafDeriv n hn f hf, hT.2.2.2, hT.2.2.1,
    AddChar.map_zero_eq_one, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero,
    map_one, one_mul, one_mul]
  have hp0 : ((p : ℂ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  calc C (((p : ℂ_[p]) ^ n)⁻¹) * X 0 * (C ((p : ℂ_[p]) ^ n) * pderiv (R := ℂ_[p]) 0 (taylorExpansionAtChar S χ (Y.jt n f)))
      = (C (((p : ℂ_[p]) ^ n)⁻¹) * C ((p : ℂ_[p]) ^ n)) * (X 0 * pderiv (R := ℂ_[p]) 0 (taylorExpansionAtChar S χ (Y.jt n f))) := by
        ring
    _ = X 0 * pderiv (R := ℂ_[p]) 0 (taylorExpansionAtChar S χ (Y.jt n f)) := by
        rw [← map_mul, inv_mul_cancel₀ hp0, map_one, one_mul]

theorem coeff_semilinearActPowerSeries (σ : padicInertiaSubgroup p) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    coeff I (S.semilinearActPowerSeries σ f) = S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f := rfl

theorem semilinearActPowerSeries_C (σ : padicInertiaSubgroup p) (c : ℂ_[p]) : S.semilinearActPowerSeries σ (C c) = C (σ • c) := by
  ext I
  rw [coeff_semilinearActPowerSeries, coeff_C, coeff_C]
  split_ifs with h
  · rw [h]; simp
  · show _ * MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ 0 = 0
    rw [(MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ).map_zero, mul_zero]

theorem tay_act (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) (n : ℕ)
    (σ : padicInertiaSubgroup p) (hσ : ∀ a ∈ S.lat n, χ (S.act σ a) = σ • χ a) :
    ∀ x ∈ S.A n ⊤, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (L.actA σ x) =
      S.semilinearActPowerSeries σ (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ x) := by
  intro x hx
  let f1 : S.Ainf →+* S.PS := (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ).comp (L.actA σ).toRingHom
  let f2 : S.Ainf →+* S.PS := (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom S σ).comp (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ)
  have hle : S.A n ⊤ ≤ f1.eqLocus f2 := by
    apply Subring.closure_le.2
    rintro _ ⟨a, ha, f, _hf, rfl⟩
    show AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (L.actA σ (S.mono a f)) =
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom S σ (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (S.mono a f))
    rw [L.actA_mono, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, map_mul, map_mul,
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom_eq, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom_eq, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom_eq,
      AbsoluteGrothendieck.LeafBundles.LeafBundleExample.semilinearActPowerSeries_expLin, hσ a ha, semilinearActPowerSeries_C]
  have h := hle hx
  simp only [RingHom.mem_eqLocus, f1, f2, RingHom.comp_apply, AbsoluteGrothendieck.LeafBundles.LeafBundleExample.twistedPowerSeriesActionHom_eq] at h
  exact h

theorem taylorCharOfLift_act (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) (σ : padicInertiaSubgroup p) (hσ : ∀ a ∈ S.lat n, χ (S.act σ a) = σ • χ a) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n)) :
    taylorCharOfLift Y χ n (Y.act σ f) = S.semilinearActPowerSeries σ (taylorCharOfLift Y χ n f) := by
  rw [taylorCharOfLift_eq Y χ hχ, taylorCharOfLift_eq Y χ hχ, ← Y.jt_act n hn σ f hf]
  exact tay_act χ hχ n σ hσ _ (Y.levelRestriction_mem₂ n hn f hf)

theorem smul_rootOfUnity_eq_self_of_pow_dvd_chi_sub_one {K : ℕ} (hK : 1 ≤ K) {ζ : ℂ_[p]} (hζ : ζ ^ (p ^ K) = 1) (σ : padicInertiaSubgroup p)
    (hσ : (p : ℤ_[p]) ^ K ∣ (S.chi σ : ℤ_[p]) - 1) : σ • ζ = ζ := by
  refine (S.chi_cyc K ζ hζ σ).trans ?_
  have h1 : PadicInt.toZModPow K ((S.chi σ : ℤ_[p])) = 1 := by
    have h := (PadicInt.ker_toZModPow (p := p) K) ▸ (Ideal.mem_span_singleton.2 hσ)
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h
    exact h
  rw [h1]
  have : Fact (1 < p ^ K) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  rw [ZMod.val_one, pow_one]

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
