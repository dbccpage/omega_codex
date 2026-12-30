import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionContinuity

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem nonneg_and_lt_one_of_mem_admissibleNormRadii (r : ℝ) (hr : r ∈ admissibleNormRadii Cp p) : 0 ≤ r ∧ r < 1 :=
  ⟨(Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le.trans hr.1, hr.2.1⟩

theorem norm_cocycle_le_norm_chi_sub_one_mul_pow (P : discreteValuedGaloisData p Cp G) (k : ℕ) (i : Fin 2) (σ : (rankOneBaseClasses P k).H) :
    ‖(show padicRationalSpace p 1 from (rankOneBaseClasses P k).b i σ) 0‖ ≤
      ‖(((P.chi (σ : G) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ * (p : ℝ) ^ k := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  fin_cases i
  · show ‖(0 : ℚ_[p])‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hp.le _)
  · simp only [rankOneBaseClasses, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [norm_div, Padic.norm_p_pow, div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast]

theorem b_tend (P : discreteValuedGaloisData p Cp G) (k : ℕ) (i : Fin 2) :
    Tendsto (fun σ : (rankOneBaseClasses P k).H => integralCoordinate ((rankOneBaseClasses P k).b i σ)) (𝓝 1) (𝓝 0) := by
  have hc : Continuous fun σ : (rankOneBaseClasses P k).H =>
      ‖(((P.chi (σ : G) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ * (p : ℝ) ^ k :=
    ((continuous_norm.comp (((continuous_subtype_val.comp P.chi_cont).comp
      continuous_subtype_val).sub continuous_const)).mul continuous_const)
  have ht : Tendsto (fun σ : (rankOneBaseClasses P k).H =>
      ‖(((P.chi (σ : G) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ * (p : ℝ) ^ k) (𝓝 1) (𝓝 0) := by
    have := hc.tendsto 1
    simpa using this
  refine squeeze_zero_norm (fun σ => ?_) ht
  have h1 := norm_le_one_of_mem_lat_zero P _ ((rankOneBaseClasses P k).b_mem i σ)
  rw [PadicInt.norm_def, integralCoordinate_coe _ h1]
  exact norm_cocycle_le_norm_chi_sub_one_mul_pow P k i σ

def twoClassAnalyticData (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) (T : leafSectionData P K) (k : ℕ)
    (_hk : 1 ≤ k) : twoClassesAnalyticData (rankOneBase P) (rankOneLeafData P K) (multiplicativeLeaf P K T) where
  __ := rankOneBaseClasses P k
  c := max ((p : ℝ) ^ (1 / 2 : ℝ)) (max ‖(rankOneBaseClasses P k).x 0‖ ‖(rankOneBaseClasses P k).x 1‖)
  c_nn := le_max_of_le_right (le_max_of_le_left (norm_nonneg _))
  preserves_tateAlgebra := by
    intro r hr i f hf
    have hp : 0 < p := (Fact.out : p.Prime).pos
    obtain ⟨h1, h2⟩ := gaussNorm_twistedDerivation_le_max_sqrt_p p hp r hr ((rankOneBaseClasses P k).x i) f hf
    have e : (multiplicativeLeaf P K T).ds f + C ((rankOneBaseClasses P k).x i) * f =
        twistedInvariantDerivation ((rankOneBaseClasses P k).x i) f := by
      have e1 := mulInvariantDerivation_apply (Cp := Cp) (f : MvPowerSeries (Fin 1) Cp)
      exact congrArg (fun g => g + C ((rankOneBaseClasses P k).x i) * f) e1
    have hx : ‖(rankOneBaseClasses P k).x i‖ ≤ max ‖(rankOneBaseClasses P k).x 0‖ ‖(rankOneBaseClasses P k).x 1‖ := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have h3 := h2.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl hx) (discGaussNorm_nonneg r f))
    exact ⟨e ▸ h1, e ▸ h3⟩
  act_tate := by
    intro r hr i σ f hf
    obtain ⟨hr0, hr1⟩ := nonneg_and_lt_one_of_mem_admissibleNormRadii r hr
    exact tate_binomial_mul_formalAction_mem_and_gaussNorm_le P (σ : G) (integralCoordinate ((rankOneBaseClasses P k).b i σ)) r hr0 hr1 f hf
  act_add := fun σ f g => map_add (formalActionOnSeries P σ) f g
  act_mul := fun σ f g => map_mul (formalActionOnSeries P σ) f g
  act_C := fun σ a => formalActionOnSeries_C P σ a
  act_one := fun f => by
    show formalActionOnSeries P 1 f = f
    rw [formalActionOnSeries_one]
    rfl
  act_comp := fun σ τ f => by
    show formalActionOnSeries P (σ * τ) f = formalActionOnSeries P σ (formalActionOnSeries P τ f)
    rw [formalActionOnSeries_mul]
    rfl
  act_cont := by
    intro r hr i f hf ε hε
    obtain ⟨hr0, hr1⟩ := nonneg_and_lt_one_of_mem_admissibleNormRadii r hr
    exact act_cont_sub P (rankOneBaseClasses P k).H r hr0 hr1
      (fun σ => integralCoordinate ((rankOneBaseClasses P k).b i σ)) (b_tend P k i) f hf ε hε

theorem twoClassAnalyticData_x (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) (T : leafSectionData P K) (k : ℕ)
    (hk : 1 ≤ k) : (twoClassAnalyticData P K T k hk).x = (rankOneBaseClasses P k).x := rfl

theorem rankTwoLeafBundle_twoClassAnalyticData_spec (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (K : rankOneKummerData P) (T : leafSectionData P K) :
    W4Norm (rankOneBase P) ∧ (rankOneBase P).taAreMonomialVariables ∧ (rankOneBase P).h = 1 ∧
    ∃ N : leafBundle (rankOneBase P) (rankOneLeafData P K) (multiplicativeLeaf P K T), N.B.m = 2 ∧
      (∀ i j : Fin 2, i ≠ j → (twoClassAnalyticData P K T k hk).x i - (twoClassAnalyticData P K T k hk).x j ∉
        leafClassLattice (rankOneBase P)) ∧
      ∀ (i : Fin 2) (w : Fin 2 → MvPowerSeries (Fin (rankOneBase P).g) Cp), (∀ j, j ≠ i → w j = 0) →
        (∀ j, j ≠ i → (rankTwoLeafBundle (twoClassAnalyticData P K T k hk)).B.na w j = 0) ∧
        (∀ (σ : (twoClassAnalyticData P K T k hk).H) j, j ≠ i →
          (rankTwoLeafBundle (twoClassAnalyticData P K T k hk)).B.ρ σ w j = 0) ∧
        (rankTwoLeafBundle (twoClassAnalyticData P K T k hk)).B.na w i =
          (multiplicativeLeaf P K T).ds (w i) + C ((twoClassAnalyticData P K T k hk).x i) * w i :=
  exists_rankTwoLeafBundle_witness P hp2 k hk K T (twoClassAnalyticData P K T k hk) (twoClassAnalyticData_x P K T k hk)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm
