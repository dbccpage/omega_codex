import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.LeafFunctions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.LogExpSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.DerivationCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.TateAlgebraImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def levelRestrictionInjective : Prop :=
  ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = 0 → x = 0

def levelRestrictionSurjective : Prop :=
  ∀ n, ∀ f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n), ∃ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = f

def levelRestrictionNormLower : Prop :=
  ∀ n, ∀ x ∈ (rankOneBase P).A n ⊤,
    (rankOneBase P).snorm x ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n x)

open Classical in
def restrictionSection (n : ℕ) (f : MvPowerSeries (Fin 1) Cp) : (rankOneBase P).Ainf :=
  if h : ∃ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = f then Classical.choose h else 0

theorem restrictionSection_mem_and_eq (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (h : ∃ x ∈ (rankOneBase P).A n ⊤, levelRestriction P n x = f) :
    restrictionSection P n f ∈ (rankOneBase P).A n ⊤ ∧ levelRestriction P n (restrictionSection P n f) = f := by
  rw [restrictionSection, dif_pos h]
  exact Classical.choose_spec h

theorem restrictionSection_levelRestriction (hI : levelRestrictionInjective P) (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    restrictionSection P n (levelRestriction P n x) = x := by
  have h := restrictionSection_mem_and_eq P n _ ⟨x, hx, rfl⟩
  have h0 := hI n _ (sub_mem h.1 hx) (by rw [map_sub, h.2, sub_self])
  exact sub_eq_zero.mp h0

theorem restrictionSection_mem (hO : levelRestrictionSurjective P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) : restrictionSection P n f ∈ (rankOneBase P).A n ⊤ :=
  (restrictionSection_mem_and_eq P n f (hO n f hf)).1

theorem levelRestriction_restrictionSection (hO : levelRestrictionSurjective P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) : levelRestriction P n (restrictionSection P n f) = f :=
  (restrictionSection_mem_and_eq P n f (hO n f hf)).2

theorem restrictionSection_add (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) (f' : MvPowerSeries (Fin 1) Cp)
    (hf' : f' ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    restrictionSection P n (f + f') = restrictionSection P n f + restrictionSection P n f' := by
  have e := restrictionSection_levelRestriction P hI n _ (add_mem (restrictionSection_mem P hO n f hf) (restrictionSection_mem P hO n f' hf'))
  rw [map_add, levelRestriction_restrictionSection P hO n f hf, levelRestriction_restrictionSection P hO n f' hf'] at e
  exact e

theorem restrictionSection_mul (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) (f' : MvPowerSeries (Fin 1) Cp)
    (hf' : f' ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    restrictionSection P n (f * f') = restrictionSection P n f * restrictionSection P n f' := by
  have e := restrictionSection_levelRestriction P hI n _ (mul_mem (restrictionSection_mem P hO n f hf) (restrictionSection_mem P hO n f' hf'))
  rw [map_mul, levelRestriction_restrictionSection P hO n f hf, levelRestriction_restrictionSection P hO n f' hf'] at e
  exact e

theorem rankOneBase_C_mem_OP (c : Cp) : (MvPowerSeries.C c : (rankOneBase P).PS) ∈ (rankOneBase P).PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

theorem rankOneBase_mono_zero_mem_A (n : ℕ) {f : (rankOneBase P).PS} (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    (rankOneBase P).mono 0 f ∈ (rankOneBase P).A n ⊤ :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP ((rankOneBase P).lat n).zero_mem hf

theorem levelRestriction_mono_zero_C (n : ℕ) (c : Cp) :
    levelRestriction P n ((rankOneBase P).mono 0 (MvPowerSeries.C c)) = MvPowerSeries.C c := by
  rw [levelRestriction_mono₂]
  have h0 : ((p : Cp) ^ n * P.ιq ((0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩)) = 0 := by
    rw [show ((0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩) = 0 from rfl, map_zero,
      mul_zero]
  rw [h0, expMulLog_zero, one_mul]
  show MvPowerSeries.subst (baseScaledLogFamily P n) _ = _
  rw [MvPowerSeries.subst_C]

theorem restrictionSection_C (hI : levelRestrictionInjective P) (n : ℕ) (c : Cp) :
    restrictionSection P n (MvPowerSeries.C c) = (rankOneBase P).mono 0 (MvPowerSeries.C c) := by
  have e := restrictionSection_levelRestriction P hI n _ (rankOneBase_mono_zero_mem_A P n (rankOneBase_C_mem_OP P c))
  rw [levelRestriction_mono_zero_C] at e
  exact e

theorem rankOneBase_inv_pow_smul_mem_lat (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (ha : a ∈ (rankOneBase P).lat 0) :
    ((p : ℚ_[p]) ^ n)⁻¹ • a ∈ (rankOneBase P).lat n := by
  show ∀ i, ‖(((p : ℚ_[p]) ^ n)⁻¹ • a) i‖ ≤ (p : ℝ) ^ n
  intro i
  have h : ‖a i‖ ≤ (p : ℝ) ^ 0 := ha i
  rw [pow_zero] at h
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  calc (p : ℝ) ^ n * ‖a i‖ ≤ (p : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (p : ℝ) ^ n := mul_one _

theorem restrictionSection_binomialUnit (hI : levelRestrictionInjective P) (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (ha : a ∈ (rankOneBase P).lat 0) :
    restrictionSection P n (binomialUnit P a) = (rankOneBase P).mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1 := by
  have e := restrictionSection_levelRestriction P hI n _
    (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP (rankOneBase_inv_pow_smul_mem_lat P n a ha) ((rankOneBase P).PolydiscTateAlgebra ⊤).one_mem)
  rw [levelRestriction_mono_eq_binomial P n a ha] at e
  convert e using 2
  unfold binomialUnit
  congr 1
  exact Subtype.ext (integralCoordinate_coe a (norm_le_one_of_mem_lat_zero P a ha))

theorem rankOneBase_C_inv_pow_mul_X_mem_OP (n : ℕ) :
    (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0 : (rankOneBase P).PS) ∈
      (rankOneBase P).PolydiscTateAlgebra ⊤ :=
  Subring.mul_mem _ (rankOneBase_C_mem_OP P _)
    (Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_monomial _ _ _, fun _ => Subfield.mem_top _⟩)

theorem restrictionSection_mulFormalLog (hI : levelRestrictionInjective P) (n : ℕ) :
    restrictionSection P n mulFormalLog =
      (rankOneBase P).mono 0 (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0) := by
  have e := restrictionSection_levelRestriction P hI n _ (rankOneBase_mono_zero_mem_A P n (rankOneBase_C_inv_pow_mul_X_mem_OP P n))
  rw [levelRestriction_mono_zero_eq_logOneAddSeries] at e
  exact e

theorem snorm_restrictionSection_le_gaussNorm (hO : levelRestrictionSurjective P) (hN : levelRestrictionNormLower P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    (rankOneBase P).snorm (restrictionSection P n f) ≤ polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) f := by
  have h := hN n _ (restrictionSection_mem P hO n f hf)
  rw [levelRestriction_restrictionSection P hO n f hf] at h
  exact h

theorem rankOneBase_ainfAction_mem_A (σ : G) {n : ℕ} {x : (rankOneBase P).Ainf} (hx : x ∈ (rankOneBase P).A n ⊤) :
    ainfAction (rankOneBase P) σ x ∈ (rankOneBase P).A n ⊤ := by
  have hle : (rankOneBase P).A n ⊤ ≤
      ((rankOneBase P).A n ⊤).comap (ainfAction (rankOneBase P) σ).toRingHom := by
    refine Subring.closure_le.2 ?_
    rintro y ⟨a, ha, f, hf, rfl⟩
    show ainfAction (rankOneBase P) σ ((rankOneBase P).mono a f) ∈ (rankOneBase P).A n ⊤
    rw [ainfAction_mono₂]
    exact Subring.subset_closure ⟨(rankOneBase P).act σ a,
      AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_lat _ σ ha, (rankOneBase P).semilinearActPowerSeries σ f,
      AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.semilinearActPowerSeries_mem_restricted_top _ σ hf, rfl⟩
  exact hle hx

theorem ainfAction_restrictionSection (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (σ : G)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    ainfAction (rankOneBase P) σ (restrictionSection P n f) = restrictionSection P n (formalActionOnSeries P σ f) := by
  have e := restrictionSection_levelRestriction P hI n _ (rankOneBase_ainfAction_mem_A P σ (restrictionSection_mem P hO n f hf))
  rw [levelRestriction_ainfAction, levelRestriction_restrictionSection P hO n f hf] at e
  exact e.symm

theorem restrictionSection_succ_subst_multiplicativePSeries (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    restrictionSection P (n + 1) (MvPowerSeries.subst (multiplicativePSeries (rankOneBase P)) f) = restrictionSection P n f := by
  have hx := restrictionSection_mem P hO n f hf
  have e := restrictionSection_levelRestriction P hI (n + 1) _ ((rankOneBase P).A_mono (Nat.le_succ n) ⊤ hx)
  rw [levelRestriction_succ_eq_subst_one_add_X_pow_sub_one, levelRestriction_restrictionSection P hO n f hf] at e
  rw [multiplicativePSeries_eq_mulFormalPSeries]
  exact e

theorem ainfDerivation_mem_A (n m : ℕ) {x : (rankOneBase P).Ainf} (hx : x ∈ (rankOneBase P).A m ⊤) :
    ainfDerivation (rankOneBase P) n x ∈ (rankOneBase P).A m ⊤ := by
  obtain ⟨N, a, f, h, rfl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.exists_eq_sum_fin_mono (rankOneBase P) m ⊤ hx
  rw [map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [ainfDerivation_mono]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP (h i).1 (Subring.mul_mem _ (rankOneBase_C_mem_OP P _)
    (Subring.add_mem _ (Subring.mul_mem _ (rankOneBase_C_mem_OP P _) (h i).2)
      (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pderiv_OP (h i).2)))

theorem restrictionSection_mulInvariantDerivation (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n)) :
    restrictionSection P n (mulInvariantDerivation f) = ainfDerivation (rankOneBase P) n (restrictionSection P n f) := by
  have hx := restrictionSection_mem P hO n f hf
  have e := restrictionSection_levelRestriction P hI n _ (ainfDerivation_mem_A P n n hx)
  rw [levelRestriction_ainfDerivation, levelRestriction_restrictionSection P hO n f hf] at e
  exact e

theorem levelRestriction_succ_eq_subst_multiplicativePSeries (n : ℕ) (x : (rankOneBase P).Ainf) :
    levelRestriction P (n + 1) x = MvPowerSeries.subst (multiplicativePSeries (rankOneBase P)) (levelRestriction P n x) := by
  rw [levelRestriction_succ_eq_subst_one_add_X_pow_sub_one, multiplicativePSeries_eq_mulFormalPSeries]
  rfl

theorem integralPowerSeries_mem_tateAlgebra_levelRadius (n : ℕ) (f : (rankOneBase P).integralPowerSeries) :
    f.1 ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n) :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mem_tateAlgebraEqualRadius_of_integralPowerSeries (levelRadius_mem_admissibleNormRadii p (rankOneBase P).norm_p n) f.2

def integralRestrictionSection (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) :
    (rankOneBase P).integralPowerSeries →+* (rankOneBase P).A n ⊤ where
  toFun f := ⟨restrictionSection P n f.1, restrictionSection_mem P hO n f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f)⟩
  map_one' := Subtype.ext (by
    have e := restrictionSection_levelRestriction P hI n 1 ((rankOneBase P).A n ⊤).one_mem
    rw [map_one] at e
    exact e)
  map_mul' f g := Subtype.ext
    (restrictionSection_mul P hI hO n f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f) g.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n g))
  map_zero' := Subtype.ext (by
    have e := restrictionSection_levelRestriction P hI n 0 ((rankOneBase P).A n ⊤).zero_mem
    rw [map_zero] at e
    exact e)
  map_add' f g := Subtype.ext
    (restrictionSection_add P hI hO n f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f) g.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n g))

theorem restrictionSection_int (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (f : (rankOneBase P).integralPowerSeries) :
    restrictionSection P n f.1 = ((integralRestrictionSection P hI hO n f : (rankOneBase P).A n ⊤) : (rankOneBase P).Ainf) := rfl

theorem integralRestrictionSection_equiv (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (σ : G)
    (f : (rankOneBase P).integralPowerSeries) :
    ainfAction (rankOneBase P) σ (integralRestrictionSection P hI hO n f : (rankOneBase P).Ainf) =
      (integralRestrictionSection P hI hO n (formalActionOnIntegral P σ f) : (rankOneBase P).Ainf) := by
  show ainfAction (rankOneBase P) σ (restrictionSection P n f.1) = restrictionSection P n (formalActionOnIntegral P σ f).val
  rw [formalActionOnIntegral_coe]
  exact ainfAction_restrictionSection P hI hO n σ f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f)

theorem integralRestrictionSection_lin (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (c : Cp)
    (f g : (rankOneBase P).integralPowerSeries) (_hc : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      MvPowerSeries.C c * (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)) :
    (integralRestrictionSection P hI hO n g : (rankOneBase P).Ainf) =
      (rankOneBase P).mono 0 (MvPowerSeries.C c) * (integralRestrictionSection P hI hO n f : (rankOneBase P).Ainf) := by
  show restrictionSection P n g.1 = _ * restrictionSection P n f.1
  have hC : (MvPowerSeries.C c : MvPowerSeries (Fin 1) Cp) ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n) :=
    MvPowerSeries.isRestricted_C _ _
  have hg' : (g.1 : MvPowerSeries (Fin 1) Cp) =
      (MvPowerSeries.C c : MvPowerSeries (Fin 1) Cp) * (show MvPowerSeries (Fin 1) Cp from f.1) := hg
  have hm := restrictionSection_mul P hI hO n _ hC _ (integralPowerSeries_mem_tateAlgebra_levelRadius P n f)
  rw [restrictionSection_C P hI n c] at hm
  exact (congrArg (restrictionSection P n) hg').trans hm

theorem gaussNorm_levelRadius_integralPowerSeries_le_one (n : ℕ) (f : (rankOneBase P).integralPowerSeries) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) f.1 ≤ 1 := by
  have hr := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.radii_pos' (levelRadius_mem_admissibleNormRadii p (rankOneBase P).norm_p n)
  have hf : ∀ I, ‖MvPowerSeries.coeff I f.1‖ ≤ 1 := f.2
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_
  exact mul_le_one₀ (hf t) (Finset.prod_nonneg fun i _ => pow_nonneg hr.1.le _)
    (Finset.prod_le_one₀ (fun i _ => pow_nonneg hr.1.le _) fun i _ => pow_le_one₀ hr.1.le hr.2.le)

theorem integralRestrictionSection_norm (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (hN : levelRestrictionNormLower P) (n : ℕ)
    (f : (rankOneBase P).integralPowerSeries) :
    (rankOneBase P).snorm (integralRestrictionSection P hI hO n f : (rankOneBase P).Ainf) ≤ 1 :=
  (snorm_restrictionSection_le_gaussNorm P hO hN n f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f)).trans (gaussNorm_levelRadius_integralPowerSeries_le_one P n f)

theorem integralRestrictionSection_ev (hI : levelRestrictionInjective P) (hO : levelRestrictionSurjective P) (n : ℕ) (f : (rankOneBase P).integralPowerSeries) :
    ainfConstantTermEval (rankOneBase P) (integralRestrictionSection P hI hO n f : (rankOneBase P).Ainf) =
      MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) := by
  show ainfConstantTermEval (rankOneBase P) (restrictionSection P n f.1) = _
  rw [← constantCoeff_levelRestriction P n, levelRestriction_restrictionSection P hO n f.1 (integralPowerSeries_mem_tateAlgebra_levelRadius P n f)]
  rfl

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionSections
