import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.TorsionSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.TaylorIdentity
namespace AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules
  MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime] {h : ℕ} {z : Fin h → ℂ_[p]} (hz : ∀ i, ‖z i‖ < 1)

theorem jet_T_C (c : ℤ_[p]) : taylorRingHom z hz (C c) = C (padicIntToComplexPadic p c) := by
  ext I
  rw [taylorRingHom_apply, polydisc_tay_coeff, map_C, sub_tzC]

theorem jet_T_X (i : Fin h) : taylorRingHom z hz (X i) = X i + C (z i) := by
  classical
  ext I
  rw [taylorRingHom_apply, polydisc_tay_coeff, map_X, X_def, taylorCoeffAt_monomial₂, one_mul]
  congr 1
  unfold translatedMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finsupp.single_eq_same, pow_one]
  rw [Finset.prod_eq_one (fun j hj => by
    rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero]), mul_one, X_def]

theorem jet_ord {n : ℕ} (hn : ∀ i, (1 + z i) ^ (p ^ n) = 1) (a : ℕ) :
    ∀ f ∈ OmegaIdeal p h n ^ a, coeffVanishBelow (taylorRingHom z hz f) a := by
  have hadd : ∀ (F G : MvPowerSeries (Fin h) ℂ_[p]) b, coeffVanishBelow F b → coeffVanishBelow G b →
      coeffVanishBelow (F + G) b := fun F G b hF hG K hK => by rw [map_add, hF K hK, hG K hK, add_zero]
  have h0 : ∀ F : MvPowerSeries (Fin h) ℂ_[p], coeffVanishBelow F 0 := fun _ _ hK => absurd hK (Nat.not_lt_zero _)
  have h1 : ∀ f ∈ OmegaIdeal p h n, coeffVanishBelow (taylorRingHom z hz f) 1 := by
    intro f hf K hK
    obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
    rw [eq_zero_of_multiIndexTotalDegree_eq_zero (show multiIndexTotalDegree K = 0 by omega), coeff_zero_eq_constantCoeff_apply]
    simp only [map_sum, map_mul, om, map_sub, map_pow, map_add, map_one, jet_T_X, constantCoeff_X,
      constantCoeff_C, zero_add, hn, sub_self, mul_zero, Finset.sum_const_zero]
  induction a with
  | zero => exact fun f _ => h0 _
  | succ a ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun u hu v hv => ?_) fun f g hf hg => ?_
    · rw [map_mul]; exact coeffVanishBelow_mul (ih u hu) (h1 v hv)
    · rw [map_add]; exact hadd _ _ _ hf hg

theorem jet_mono (I : Fin h →₀ ℕ) :
    monomial I (1 : ℂ_[p]) ∈ Submodule.span ℂ_[p] (Set.range (taylorRingHom z hz)) := by
  set A := Submodule.span ℂ_[p] (Set.range (taylorRingHom z hz))
  have hmul : ∀ f ∈ A, ∀ f' ∈ A, f * f' ∈ A := by
    intro f hf f' hf'
    have h1 : A * A ≤ A := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨g * g', map_mul _ _ _⟩
    exact h1 (Submodule.mul_mem_mul hf hf')
  have h1A : (1 : MvPowerSeries (Fin h) ℂ_[p]) ∈ A := Submodule.subset_span ⟨1, map_one _⟩
  have hX : ∀ i, (X i : MvPowerSeries (Fin h) ℂ_[p]) ∈ A := fun i => by
    have h2 : X i + C (z i) ∈ A := Submodule.subset_span ⟨X i, jet_T_X p hz i⟩
    have h3 := A.sub_mem h2 (A.smul_mem (z i) h1A)
    rwa [smul_eq_C_mul, mul_one, add_sub_cancel_right] at h3
  have hXp : ∀ i k, (X i : MvPowerSeries (Fin h) ℂ_[p]) ^ k ∈ A := fun i k => by
    induction k with
    | zero => simpa using h1A
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ (hX i)
  rw [← Finsupp.univ_sum_single I, ← prod_X_pow_eq_monomial_sum_single]
  exact Finset.prod_induction _ (· ∈ A) (fun a b ha hb => hmul a ha b hb) h1A fun i _ => hXp i _

open Classical in
def jet_L (R k : ℕ) (r : Fin R) :
    MvPowerSeries (Fin h) ℂ_[p] →ₗ[ℂ_[p]] (Fin R → (Fin h →₀ ℕ) → ℂ_[p]) where
  toFun F := fun r' I => if r' = r ∧ multiIndexTotalDegree I ≤ k then coeff I F else 0
  map_add' F G := by funext r' I; simp only [Pi.add_apply, map_add]; split_ifs <;> simp
  map_smul' c F := by
    funext r' I
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem jet_main : JetMapSpans p := by
  classical
  intro h R n k z hn
  have hz := sub_root_norm n z hn
  have hj : ∀ (x : Fin R → padicIntMvPowerSeries p h) r I, padicSeriesVecJet p k z x r I =
      if multiIndexTotalDegree I ≤ k then coeff I (taylorRingHom z hz (x r)) else 0 := fun _ _ _ => rfl
  refine ⟨fun x y => ?_, fun c x => ?_, fun x hx => ?_, fun v hv => ?_⟩
  · funext r I
    simp only [hj, Pi.add_apply, map_add]
    split_ifs <;> simp
  · funext r I
    simp only [hj, Pi.smul_apply, smul_eq_C_mul, map_mul, jet_T_C, coeff_C_mul, smul_eq_mul]
    split_ifs <;> simp
  · funext r I
    rw [hj]
    split_ifs with hI
    · exact jet_ord p hz hn _ _ (hx r) I (by omega)
    · rfl
  · have e : v = ∑ r, ∑ I ∈ multiIndicesDegreeLe h k, v r I • jet_L p R k r (monomial I 1) := by
      funext r I
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jet_L, LinearMap.coe_mk,
        AddHom.coe_mk, coeff_monomial]
      by_cases hI : multiIndexTotalDegree I ≤ k
      · rw [Finset.sum_eq_single r (fun r' _ hr => by simp [Ne.symm hr]) (by simp),
          Finset.sum_eq_single I (fun J _ hJ => by simp [Ne.symm hJ])
            (fun hI' => absurd (mem_multiIndicesDegreeLe_iff.2 hI) hI')]
        simp [hI]
      · rw [hv r I (by omega)]
        simp [hI]
    rw [e]
    refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ ?_
    have h1 := Submodule.mem_map_of_mem (f := jet_L p R k r) (jet_mono p hz I)
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
    refine ⟨Pi.single r f, ?_⟩
    funext r' I
    simp only [hj, jet_L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    by_cases hr : r' = r <;> simp [hr]

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.PowerSeriesJets
