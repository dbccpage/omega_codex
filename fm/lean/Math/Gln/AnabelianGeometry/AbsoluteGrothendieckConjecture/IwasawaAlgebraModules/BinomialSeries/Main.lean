import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem map_coe_binomialSeries (c : ℤ_[p]) :
    MvPowerSeries.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) =
      padicBinomialSeries₂ (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) c := by
  ext I
  rw [coeff_map, coeff_padicBinomialSeries, coeff_padicBinomialSeries]
  rfl

theorem pw_mul_eq_subst_binomial {h : ℕ} (i : Fin h) (a c : ℤ_[p]) :
    onePlusXPadicPow p i (c * a) = subst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) c) := by
  have hs : HasSubst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) :=
    hasSubst_one_of (by rw [map_sub, constantCoeff_padicBinomialPow_eq_one, map_one, sub_self])
  apply mvPowerSeries_map_padicInt_injective p
  rw [map_subst hs, map_binomialPower_eq_binomialPowerOver, map_coe_binomialSeries]
  simp only [map_sub, map_one, map_binomialPower_eq_binomialPowerOver]
  exact (binomialPowerOver_comp _ i a c).symm

theorem pw_mul_sub_one_mem_span {h : ℕ} (i : Fin h) (a c : ℤ_[p]) :
    onePlusXPadicPow p i (c * a) - 1 ∈ Ideal.span {onePlusXPadicPow p i a - 1} := by
  have hs : HasSubst (fun _ : Fin 1 => onePlusXPadicPow p i a - 1) :=
    hasSubst_one_of (by rw [map_sub, constantCoeff_padicBinomialPow_eq_one, map_one, sub_self])
  obtain ⟨q, hq⟩ : (X 0 : MvPowerSeries (Fin 1) ℤ_[p]) ∣ padicBinomialSeries₂ (RingHom.id ℤ_[p]) c - 1 := by
    refine X_dvd_iff.2 fun m hm => ?_
    have hm0 : m = 0 := Finsupp.ext fun s => by rw [Subsingleton.elim s 0, hm]; rfl
    rw [hm0, map_sub, coeff_padicBinomialSeries, coeff_one, if_pos rfl]
    simp
  have e : padicBinomialSeries₂ (RingHom.id ℤ_[p]) c = 1 + X 0 * q := by rw [← hq]; ring
  rw [pw_mul_eq_subst_binomial, e, ← coe_substAlgHom hs, map_add, map_one, map_mul, coe_substAlgHom hs,
    subst_X hs, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem binomialCharacterProperties_holds : BinomialCharacterProperties p := by
  intro h
  refine ⟨fun a a' => ?_, ?_, fun i => ?_, fun n a ha => ?_⟩
  · simp only [th, Pi.add_apply, binomialPower_add, Finset.prod_mul_distrib]
  · simp only [th, Pi.zero_apply, binomialPower_zero, Finset.prod_const_one]
  · rw [th, Finset.prod_eq_single i (fun j _ hj => by
        rw [Pi.single_eq_of_ne hj, binomialPower_zero]) (fun hi => absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same]
    have := binomialPower_natCast p i 1
    simpa using this
  · rw [← Ideal.Quotient.eq, th, map_prod, map_one]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← map_one (Ideal.Quotient.mk (OmegaIdeal p h n)), Ideal.Quotient.eq]
    obtain ⟨c, hc⟩ := ha j
    have e : a j = c * ((p ^ n : ℕ) : ℤ_[p]) := by rw [hc, Nat.cast_pow, mul_comm]
    rw [e]
    refine Ideal.span_le.2 ?_ (pw_mul_sub_one_mem_span p j _ c)
    rintro _ rfl
    refine Ideal.subset_span ⟨j, ?_⟩
    rw [om, binomialPower_natCast]

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter
