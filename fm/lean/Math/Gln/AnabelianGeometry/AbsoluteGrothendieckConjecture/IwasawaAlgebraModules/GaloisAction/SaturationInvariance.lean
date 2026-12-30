import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.GaloisAction.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
  AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)}

theorem rep_map_bin (c : ℤ_[p]) :
    MvPowerSeries.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) =
      padicBinomialSeries₂ (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) c := by
  ext I
  rw [coeff_map, coeff_padicBinomialSeries, coeff_padicBinomialSeries]
  rfl

theorem binomialPow_mul_eq_subst (i : Fin h) (a c : ℤ_[p]) :
    onePlusXPadicPow p i (c * a) = subst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) := by
  have hs : HasSubst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) :=
    hasSubst_one_of (by rw [map_sub, constantCoeff_padicBinomialPow_eq_one, map_one, sub_self])
  apply mvPowerSeries_map_padicInt_injective p
  rw [map_subst hs, map_binomialPower_eq_binomialPowerOver, rep_map_bin]
  simp only [map_sub, map_one, map_binomialPower_eq_binomialPowerOver]
  exact (binomialPowerOver_comp _ i a c).symm

theorem binomialPow_mul_sub_one_mem_span (i : Fin h) (a c : ℤ_[p]) :
    onePlusXPadicPow p i (c * a) - 1 ∈ Ideal.span {onePlusXPadicPow p i a - 1} := by
  have hs : HasSubst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) :=
    hasSubst_one_of (by rw [map_sub, constantCoeff_padicBinomialPow_eq_one, map_one, sub_self])
  obtain ⟨q, hq⟩ : (X 0 : MvPowerSeries (Fin 1) ℤ_[p]) ∣ padicBinomialSeries₂ (RingHom.id ℤ_[p]) c - 1 := by
    refine X_dvd_iff.2 fun m hm => ?_
    have hm0 : m = 0 := Finsupp.ext fun s => by rw [Subsingleton.elim s 0, hm]; rfl
    rw [hm0, map_sub, coeff_padicBinomialSeries, coeff_one, if_pos rfl]
    simp
  have e : padicBinomialSeries₂ (RingHom.id ℤ_[p]) c = 1 + X 0 * q := by rw [← hq]; ring
  rw [binomialPow_mul_eq_subst, e, ← coe_substAlgHom hs, map_add, map_one, map_mul, coe_substAlgHom hs,
    subst_X hs, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem omega_eq_binomialPow_sub_one (n : ℕ) (i : Fin h) : om p h n i = onePlusXPadicPow p i ((p ^ n : ℕ) : ℤ_[p]) - 1 := by
  rw [om, binomialPower_natCast]

theorem galoisSubst_omega_mem_span (hA : IsChi p act) (σ : padicInertiaSubgroup p) (n : ℕ) (i : Fin h) :
    latticeActionSubst p act σ (om p h n i) ∈ Ideal.span {om p h n i} := by
  rw [omega_eq_binomialPow_sub_one, ← rep_hom_apply, map_sub, map_one, rep_hom_apply, galoisSubst_binomialPow hA, mul_comm]
  exact binomialPow_mul_sub_one_mem_span i _ _

theorem map_galoisAction_omegaIdeal_le (hA : IsChi p act) (σ : padicInertiaSubgroup p) (n : ℕ) :
    Ideal.map (rep_hom act σ).toRingHom (OmegaIdeal p h n) ≤ OmegaIdeal p h n := by
  rw [OmegaIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨g, ⟨i, rfl⟩, rfl⟩
  have h1 := galoisSubst_omega_mem_span hA σ n i
  rw [← rep_hom_apply] at h1
  exact Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self i)) h1

theorem galoisSubst_mem_omegaIdeal_pow (hA : IsChi p act) (σ : padicInertiaSubgroup p) (n a : ℕ) {f : padicIntMvPowerSeries p h}
    (hf : f ∈ OmegaIdeal p h n ^ a) : latticeActionSubst p act σ f ∈ OmegaIdeal p h n ^ a := by
  have h1 : (rep_hom act σ).toRingHom f ∈ Ideal.map (rep_hom act σ).toRingHom (OmegaIdeal p h n ^ a) :=
    Ideal.mem_map_of_mem _ hf
  rw [Ideal.map_pow] at h1
  have h2 := Ideal.pow_right_mono (map_galoisAction_omegaIdeal_le hA σ n) a h1
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rep_hom_apply] at h2

theorem rep_sub_sat (hA : IsChi p act) (σ : padicInertiaSubgroup p) (n j : ℕ) {f : padicIntMvPowerSeries p h}
    (hf : ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • f ∈ OmegaIdeal p h n ^ j) :
    ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • latticeActionSubst p act σ f ∈ OmegaIdeal p h n ^ j := by
  obtain ⟨e, he⟩ := hf
  exact ⟨e, by rw [← rep_sub_smul]; exact galoisSubst_mem_omegaIdeal_pow hA σ n j he⟩

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetGaloisAction
