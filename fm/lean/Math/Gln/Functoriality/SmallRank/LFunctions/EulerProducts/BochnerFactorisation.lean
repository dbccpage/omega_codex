import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FactorisationStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
section
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
def P (i : Fin 4) (z : ℂ) : ℝ := max (![z.re, -z.re, z.im, -z.im] i) 0
def ee : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
theorem decomp (z : ℂ) : z = ∑ i, ee i * P i z := by
  apply Complex.ext <;> simp [Fin.sum_univ_four, P, ee] <;> linarith [max_zero_sub_eq_self z.re, max_zero_sub_eq_self z.im]
theorem P_cont (i : Fin 4) : Continuous (P i) := by
  unfold P
  fin_cases i <;> simp <;> fun_prop
theorem P_nonneg (i : Fin 4) (z : ℂ) : 0 ≤ P i z := le_max_right _ _
theorem P_le (i : Fin 4) (z : ℂ) : P i z ≤ ‖z‖ := by
  unfold P
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  fin_cases i <;> simp <;> linarith [le_abs_self z.re, neg_abs_le z.re, le_abs_self z.im, neg_abs_le z.im]
variable {X : Type} [MeasurableSpace X]
theorem part {g : X → ℂ} {μ : Measure X} (hg : Integrable g μ) (i : Fin 4) :
    Integrable (fun x => P i (g x)) μ ∧ ∫⁻ x, ENNReal.ofReal (P i (g x)) ∂μ ≠ ⊤ ∧
      ∫ x, P i (g x) ∂μ = (∫⁻ x, ENNReal.ofReal (P i (g x)) ∂μ).toReal := by
  have hm : AEStronglyMeasurable (fun x => P i (g x)) μ := (P_cont i).comp_aestronglyMeasurable hg.1
  have hi : Integrable (fun x => P i (g x)) μ := hg.norm.mono' hm (.of_forall fun x => by
    rw [Real.norm_of_nonneg (P_nonneg i _)]; exact P_le i _)
  exact ⟨hi, hi.lintegral_lt_top.ne, integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => P_nonneg i _) hm⟩
theorem int_decomp {g : X → ℂ} {μ : Measure X} (hg : Integrable g μ) :
    ∫ x, g x ∂μ = ∑ i, ee i * ((∫ x, P i (g x) ∂μ : ℝ) : ℂ) := by
  conv_lhs => rw [show g = fun x => ∑ i, ee i * ((P i (g x) : ℝ) : ℂ) from funext fun x => decomp (g x)]
  rw [integral_finsetSum _ fun i _ => ((part hg i).1.ofReal).const_mul _]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_complex_ofReal]
variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
theorem bil {m : Measure Z} {ν : Measure X} {ρ : Measure Y} {π1 : Z → X} {π2 : Z → Y} {c0 : ℝ≥0∞} (hc : c0 ≠ ⊤)
    {f : X → ℂ} {Φ : Y → ℂ}
    (H : ∀ p q : ℂ → ℝ≥0∞, Measurable p → Measurable q →
      ∫⁻ z, p (f (π1 z)) * q (Φ (π2 z)) ∂m = c0 * (∫⁻ x, p (f x) ∂ν) * ∫⁻ y, q (Φ y) ∂ρ)
    (h1 : AEStronglyMeasurable (fun z => f (π1 z)) m) (h2 : AEStronglyMeasurable (fun z => Φ (π2 z)) m)
    (hf : Integrable f ν) (hΦ : Integrable Φ ρ) :
    Integrable (fun z => f (π1 z) * Φ (π2 z)) m ∧
      ∫ z, f (π1 z) * Φ (π2 z) ∂m = c0.toReal * (∫ x, f x ∂ν) * ∫ y, Φ y ∂ρ := by
  have mp : ∀ i, Measurable fun z : ℂ => ENNReal.ofReal (P i z) := fun i => ENNReal.measurable_ofReal.comp (P_cont i).measurable
  have gij : ∀ i j, Integrable (fun z => P i (f (π1 z)) * P j (Φ (π2 z))) m ∧
      ∫ z, P i (f (π1 z)) * P j (Φ (π2 z)) ∂m = c0.toReal * (∫ x, P i (f x) ∂ν) * ∫ y, P j (Φ y) ∂ρ := fun i j => by
    have hm : AEStronglyMeasurable (fun z => P i (f (π1 z)) * P j (Φ (π2 z))) m :=
      ((P_cont i).comp_aestronglyMeasurable h1).mul ((P_cont j).comp_aestronglyMeasurable h2)
    have nn : ∀ z, 0 ≤ P i (f (π1 z)) * P j (Φ (π2 z)) := fun z => mul_nonneg (P_nonneg _ _) (P_nonneg _ _)
    have L : ∫⁻ z, ENNReal.ofReal (P i (f (π1 z)) * P j (Φ (π2 z))) ∂m =
        c0 * (∫⁻ x, ENNReal.ofReal (P i (f x)) ∂ν) * ∫⁻ y, ENNReal.ofReal (P j (Φ y)) ∂ρ := by
      rw [← H _ _ (mp i) (mp j)]
      exact lintegral_congr fun z => ENNReal.ofReal_mul (P_nonneg _ _)
    have fin : ∫⁻ z, ENNReal.ofReal (P i (f (π1 z)) * P j (Φ (π2 z))) ∂m ≠ ⊤ := by
      rw [L]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hc (part hf i).2.1) (part hΦ j).2.1
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · rw [HasFiniteIntegral]
      refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) fin.lt_top
      rw [Real.enorm_eq_ofReal (nn z)]
    · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall nn) hm, L, (part hf i).2.2, (part hΦ j).2.2,
        ENNReal.toReal_mul, ENNReal.toReal_mul]
  have e : (fun z => f (π1 z) * Φ (π2 z)) = fun z => ∑ i, ∑ j, ee i * ee j *
      ((P i (f (π1 z)) * P j (Φ (π2 z)) : ℝ) : ℂ) := funext fun z => by
    conv_lhs => rw [decomp (f (π1 z)), decomp (Φ (π2 z))]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  have ii : ∀ i j, Integrable (fun z => ee i * ee j * ((P i (f (π1 z)) * P j (Φ (π2 z)) : ℝ) : ℂ)) m :=
    fun i j => ((gij i j).1.ofReal).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j, int_decomp hf, int_decomp hΦ,
    mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ii i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_complex_ofReal, (gij i j).2]
  push_cast; ring
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} [RCLike E]
theorem inN_fst_of_uniT_jG {u : G K n} (h : UniT (jG u)) : IsArchimedeanUnitriangular u.1 :=
  ⟨fun w => h.map (eR w), fun w => h.map (eC w)⟩
def phi (F : ∀ v : Pl K, GLv (Fin n) v → E) (y : GL (Fin n) (FiniteAdeles₄ K)) : E := ∏ᶠ v, F v (cp v y)
def Gd (S : Finset (Pl K)) (F : ∀ v : Pl K, GLv (Fin n) v → E) : Prop :=
  ∀ v ∉ S, F v 1 = 1 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, F v (g * k) = F v g
theorem Gd.one {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) {v} (hv : v ∉ S)
    {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : F v k = 1 := by
  rw [← one_mul k, (h v hv).2 k hk, (h v hv).1]
theorem of_aeS {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : RankinSelbergTheory.AeS F) : ∃ S : Finset (Pl K), Gd S F := by
  refine ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv => ?_⟩
  simpa using hv
theorem Gd.norm {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) :
    Gd S fun v g => ‖F v g‖ := fun v hv => ⟨by simp [(h v hv).1], fun k hk g => by simp only [(h v hv).2 k hk g]⟩
theorem Gd.mono {S T : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (hT : S ⊆ T) : Gd T F :=
  fun v hv => h v fun h' => hv (hT h')
theorem phi_eq {S T : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (hST : S ⊆ T)
    {y : GL (Fin n) (FiniteAdeles₄ K)} (hy : ∀ v ∉ T, cp v y ∈ IntegralGLSubgroup v (Fin n)) : phi F y = ∏ v ∈ T, F v (cp v y) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
    by_contra hc
    exact hv (h.one (fun h' => hc (hST h')) (hy v hc))
def bad (y : GL (Fin n) (FiniteAdeles₄ K)) : Finset (Pl K) := (Filter.eventually_cofinite.1 (eventually_localComponent_mem_integral₂ y)).toFinset
theorem not_bad {y : GL (Fin n) (FiniteAdeles₄ K)} {v : Pl K} (h : v ∉ bad y) : cp v y ∈ IntegralGLSubgroup v (Fin n) := by
  simpa [bad] using h
theorem phi_eq' {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (y : GL (Fin n) (FiniteAdeles₄ K)) :
    phi F y = ∏ v ∈ S ∪ bad y, F v (cp v y) :=
  phi_eq h Finset.subset_union_left fun v hv => not_bad fun h' => hv (Finset.mem_union_right _ h')
theorem phi_norm {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (y : GL (Fin n) (FiniteAdeles₄ K)) :
    ‖phi F y‖ = phi (fun v g => ‖F v g‖) y := by
  rw [phi_eq' h, phi_eq' h.norm, norm_prod]
theorem phi_cont {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (hc : ∀ v, Continuous (F v)) :
    Continuous (phi F) := continuous_iff_continuousAt.2 fun y0 => by
  set T := S ∪ bad y0
  have hU : IsOpen {y : GL (Fin n) (FiniteAdeles₄ K) | y0⁻¹ * y ∈ Kf K (Fin n)} :=
    LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.preimage (continuous_const.mul continuous_id)
  have e : ∀ y ∈ {y : GL (Fin n) (FiniteAdeles₄ K) | y0⁻¹ * y ∈ Kf K (Fin n)}, phi F y = ∏ v ∈ T, F v (cp v y) := fun y hy =>
    phi_eq h Finset.subset_union_left fun v hv => by
      have h1 := AutomorphicRepresentationsGL.Loc.mem_Kf.1 hy v
      have h2 := not_bad fun h' => hv (Finset.mem_union_right _ h')
      rw [map_mul, map_inv] at h1
      simpa using mul_mem h2 h1
  have hp : Continuous fun y : GL (Fin n) (FiniteAdeles₄ K) => ∏ v ∈ T, F v (cp v y) :=
    continuous_finsetProd _ fun v _ => (hc v).comp (continuous_localComponent₂ v)
  refine hp.continuousAt.congr ?_
  filter_upwards [hU.mem_nhds (by simp [one_mem])] with y hy
  exact (e y hy).symm
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {E : Type} [RCLike E]
def LocalCellTerm (F : ∀ v : Pl K, GLv (Fin n) v → E) (v : Pl K) (m : Fin n → ℤ) : E :=
  ((δnh v m ^ 2)⁻¹ : ℝ) • ∫ k : IntegralGLSubgroup v (Fin n), F v (tμ n v m * k.1) ∂normalizedHaar (IntegralGLSubgroup v (Fin n)) univ
theorem δnh_zero (v : Pl K) : δnh v (0 : Fin n → ℤ) = 1 := by simp [δnh]
theorem Av_zero_eq_one_of_notMem {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) {v} (hv : v ∉ S) :
    LocalCellTerm F v 0 = 1 := by
  simp only [LocalCellTerm, δnh_zero, tμ_zero, one_mul, one_pow, inv_one, one_smul]
  rw [integral_congr_ae (.of_forall fun k => h.one hv k.2)]
  simp
theorem cell {S : Finset (Pl K)} {F : ∀ v : Pl K, GLv (Fin n) v → E} (h : Gd S F) (hc : ∀ v, Continuous (F v))
    (a : Eu.IwasawaCellIndex K n) :
    (Eu.dA a).toReal • ∫ k, phi F (Eu.tA a * k.1) ∂normalizedHaar (Kf K (Fin n)) univ = ∏ᶠ v, LocalCellTerm F v (a v) := by
  set T := S ∪ a.support
  have e1 : ∀ k : Kf K (Fin n), phi F (Eu.tA a * k.1) = ∏ v ∈ T, F v (tμ n v (a v) * cp v k.1) := fun k => by
    rw [phi_eq h Finset.subset_union_left (fun v hv => ?_)]
    · exact Finset.prod_congr rfl fun v _ => by rw [map_mul, Eu.cp_tA_eq_torus_element]
    · rw [map_mul, Eu.cp_tA_eq_torus_element, Finsupp.notMem_support_iff.1 (fun h' => hv (Finset.mem_union_right _ h')), tμ_zero,
        one_mul]
      exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 k.2 v
  simp_rw [e1]
  rw [Eu.kf_int T (fun v g => F v (tμ n v (a v) * g)) (fun v => (hc v).comp (continuous_const.mul continuous_id)),
    SymplecticTransfer.AbstractUnfolding.fp_eq (T := S) (fun v hv => Av_zero_eq_one_of_notMem h hv) Finset.subset_union_left Finset.subset_union_right]
  simp only [LocalCellTerm, Algebra.smul_def, Finset.prod_mul_distrib]
  rw [← map_prod]
  congr 2
  rw [Eu.dA, ENNReal.toReal_ofReal (inv_nonneg.2 (Eu.wt_pos a).le), Eu.wt, ← Finset.prod_inv_distrib]
  exact Finset.prod_subset Finset.subset_union_right fun v _ hv => by
    rw [Finsupp.notMem_support_iff.1 hv, δnh_zero]; simp
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG eR eC)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
def mf : Measure (GL (Fin n) (FiniteAdeles₄ K)) := Measure.sum fun a : Eu.IwasawaCellIndex K n =>
  Eu.dA a • (normalizedHaar (Kf K (Fin n)) univ).map fun k => Eu.tA a * k.1
theorem mt (a : Eu.IwasawaCellIndex K n) : Measurable fun k : Kf K (Fin n) => Eu.tA a * k.1 :=
  (continuous_const.mul continuous_subtype_val).measurable
theorem lintegral_mf_eq_tsum {q : GL (Fin n) (FiniteAdeles₄ K) → ℝ≥0∞} (hq : Measurable q) :
    ∫⁻ y, q y ∂mf K n = ∑' a, Eu.dA a * ∫⁻ k, q (Eu.tA a * k.1) ∂normalizedHaar (Kf K (Fin n)) univ := by
  rw [mf, lintegral_sum_measure]
  exact tsum_congr fun a => by rw [lintegral_smul_measure, lintegral_map hq (mt a)]; rfl
theorem hasSum_integral_mf {Φ : GL (Fin n) (FiniteAdeles₄ K) → ℂ} (hΦ : Continuous Φ) (hi : Integrable Φ (mf K n)) :
    HasSum (fun a => (Eu.dA a).toReal • ∫ k, Φ (Eu.tA a * k.1) ∂normalizedHaar (Kf K (Fin n)) univ) (∫ y, Φ y ∂mf K n) := by
  have := hasSum_integral_measure hi
  refine this.congr_fun fun a => ?_
  rw [integral_smul_measure, integral_map (mt a).aemeasurable hΦ.aestronglyMeasurable]
theorem uniT_snd_of_uniT_jG {u : G K n} (h : UniT (jG u)) : UniT u.2 := h.map (RingHom.snd _ _)
theorem phi_inv {E : Type} [RCLike E] {F : ∀ v : Pl K, GLv (Fin n) v → E}
    (hF : ∀ v u, UniT u → ∀ g, F v (u * g) = F v g) (u : GL (Fin n) (FiniteAdeles₄ K)) (hu : UniT u) (y) :
    phi F (u * y) = phi F y := finprod_congr fun v => by rw [map_mul, hF v _ (hu.map _)]
theorem setLIntegral_mul_eq_mul_lintegral_mul_lintegral (hM : Mid) (μ : Measure (G K n)) (DN : Set (G K n)) (ν : Measure (ArchimedeanGL₃ K n)) (hμ : μ.IsHaarMeasure)
    (hD : IsRationalFundamentalDomain 0 μ DN) (hν : IsSec ν) : ∃ c0 : ℝ≥0∞, c0 ≠ 0 ∧ c0 ≠ ⊤ ∧ ∀ (f : ArchimedeanGL₃ K n → ℂ) (Φ : GL (Fin n) (FiniteAdeles₄ K) → ℂ),
      Continuous f → Continuous Φ → (∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) = f x) → (∀ u, UniT u → ∀ y, Φ (u * y) = Φ y) →
      ∀ p q : ℂ → ℝ≥0∞, Measurable p → Measurable q →
        ∫⁻ g in DN, p (f g.1) * q (Φ g.2) ∂μ = c0 * (∫⁻ x, p (f x) ∂ν) * ∫⁻ y, q (Φ y) ∂mf K n := by
  obtain ⟨c0, h0, h1, H⟩ := hM K n μ DN ν hμ hD hν
  refine ⟨c0, h0, h1, fun f Φ hf hΦ hfN hΦN p q hp hq => ?_⟩
  have m1 : Measurable fun g : G K n => p (f g.1) * q (Φ g.2) :=
    (hp.comp (hf.comp continuous_fst).measurable).mul (hq.comp (hΦ.comp continuous_snd).measurable)
  rw [H _ m1 fun u hu g => by
    simp only [Prod.fst_mul, Prod.snd_mul, hfN _ (inN_fst_of_uniT_jG hu), hΦN _ (uniT_snd_of_uniT_jG hu)]]
  have mq : ∀ a : Eu.IwasawaCellIndex K n, Measurable fun k : Kf K (Fin n) => q (Φ (Eu.tA a * k.1)) :=
    fun a => hq.comp (hΦ.measurable.comp (mt a))
  simp_rw [lintegral_const_mul _ (mq _), mul_left_comm (Eu.dA _), ENNReal.tsum_mul_left]
  rw [lintegral_mul_const _ (show Measurable fun x => p (f x) from hp.comp hf.measurable), lintegral_mf_eq_tsum (show Measurable fun y => q (Φ y) from hq.comp hΦ.measurable), mul_assoc]
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance compactSpace_localMaximalCompact (v : Pl K) : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
theorem int_cpt {H : Type} [TopologicalSpace H] [T2Space H] [CompactSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μ : Measure H} [IsFiniteMeasureOnCompacts μ] {E : Type} [RCLike E] {h : H → E} (hc : Continuous h) :
    Integrable h μ :=
  integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)
theorem summable_iff_tsum_ofReal_ne_top {ι : Type} {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : Summable f ↔ ∑' i, ENNReal.ofReal (f i) ≠ ⊤ :=
  ⟨fun hs => by rw [← ENNReal.ofReal_tsum_of_nonneg h hs]; exact ENNReal.ofReal_ne_top,
   fun ht => (ENNReal.summable_toReal ht).congr fun i => ENNReal.toReal_ofReal (h i)⟩
variable {F : ∀ v : Pl K, GLv (Fin n) v → ℂ}
abbrev LocalCellNormTerm (F : ∀ v : Pl K, GLv (Fin n) v → ℂ) (v : Pl K) (m : Fin n → ℤ) : ℝ := LocalCellTerm (fun v g => ‖F v g‖) v m
theorem zero_le_Bv (v : Pl K) (m : Fin n → ℤ) : 0 ≤ LocalCellNormTerm F v m :=
  smul_nonneg (inv_nonneg.2 (sq_nonneg _)) (integral_nonneg fun k => norm_nonneg _)
theorem ofReal_Bv_eq_mul_lintegral (hc : ∀ v, Continuous (F v)) (v : Pl K) (m : Fin n → ℤ) : ENNReal.ofReal (LocalCellNormTerm F v m) =
    ENNReal.ofReal (δnh v m ^ 2)⁻¹ * ∫⁻ k : IntegralGLSubgroup v (Fin n), ‖F v (tμ n v m * k.1)‖ₑ ∂normalizedHaar _ univ := by
  rw [LocalCellNormTerm, LocalCellTerm, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal (f := fun k : IntegralGLSubgroup v (Fin n) => ‖F v (tμ n v m * k.1)‖)
      (int_cpt ((hc v).comp (continuous_const.mul continuous_subtype_val)).norm)
      (.of_forall fun k => norm_nonneg _)]
  congr 1
  exact lintegral_congr fun k => ofReal_norm_eq_enorm _
theorem lintegral_enorm_mN_eq_tsum_localCellNormTerm (hc : ∀ v, Continuous (F v)) (v : Pl K) :
    ∫⁻ g, ‖F v g‖ₑ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v = ∑' m, ENNReal.ofReal (LocalCellNormTerm F v m) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lm _ (hc v).measurable.enorm]
  exact tsum_congr fun m => (ofReal_Bv_eq_mul_lintegral hc v m).symm
theorem integrable_iff (hc : ∀ v, Continuous (F v)) (v : Pl K) :
    Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) ↔ Summable (LocalCellNormTerm F v) := by
  rw [summable_iff_tsum_ofReal_ne_top fun m => zero_le_Bv (F := F) v m, ← lintegral_enorm_mN_eq_tsum_localCellNormTerm hc v]
  exact ⟨fun h => h.2.ne, fun h => ⟨(hc v).aestronglyMeasurable, h.lt_top⟩⟩
theorem norm_int (hc : ∀ v, Continuous (F v)) (v : Pl K) (hi : Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) :
    ∫ g, ‖F v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v = ∑' m, LocalCellNormTerm F v m := by
  rw [integral_norm_eq_lintegral_enorm (hc v).aestronglyMeasurable, lintegral_enorm_mN_eq_tsum_localCellNormTerm hc v,
    ← ENNReal.ofReal_tsum_of_nonneg (fun m => zero_le_Bv (F := F) v m) ((integrable_iff hc v).1 hi),
    ENNReal.toReal_ofReal (tsum_nonneg fun m => zero_le_Bv (F := F) v m)]
theorem intN_eq_tsum_localCellTerm (v : Pl K) : AutomorphicRepresentationsGL.intN (F v) = ∑' m, LocalCellTerm F v m :=
  tsum_congr fun m => by rw [LocalCellTerm, Complex.real_smul]
theorem summable_Av_of_summable_Bv (v : Pl K) (hs : Summable (LocalCellNormTerm F v)) : Summable (LocalCellTerm F v) :=
  Summable.of_norm_bounded hs fun m => by
    rw [LocalCellNormTerm, LocalCellTerm, LocalCellTerm, norm_smul, smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 (sq_nonneg _))
theorem exists_Bv_pos (hc : ∀ v, Continuous (F v)) {v : Pl K} (hN : ∀ u, UniT u → ∀ g, F v (u * g) = F v g)
    (h0 : F v ≠ 0) : ∃ m, 0 < LocalCellNormTerm F v m := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨u, m, k, hk, hu, rfl⟩ := iwasawa_GL g
  rw [mul_assoc, hN u hu] at hg
  have hcont : Continuous fun k' : IntegralGLSubgroup v (Fin n) => ‖F v (tμ n v m * k'.1)‖ :=
    ((hc v).comp (continuous_const.mul continuous_subtype_val)).norm
  refine ⟨m, ?_⟩
  rw [LocalCellNormTerm, LocalCellTerm, smul_eq_mul]
  refine mul_pos (inv_pos.2 (pow_pos (LocalHarmonicAnalysis.Sph.δnh_pos _) 2)) ?_
  rw [integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) (int_cpt hcont)]
  exact hcont.isOpen_support.measure_pos _ ⟨⟨k, hk⟩, by simpa using hg⟩
theorem dA_mul_lintegral_eq_finprod_localCellNormTerm {S : Finset (Pl K)} (h : Gd S F) (hc : ∀ v, Continuous (F v)) (a : Eu.IwasawaCellIndex K n) :
    Eu.dA a * ∫⁻ k, ‖phi F (Eu.tA a * k.1)‖ₑ ∂normalizedHaar (Kf K (Fin n)) univ =
      ENNReal.ofReal (∏ᶠ v, LocalCellNormTerm F v (a v)) := by
  have hcn : ∀ v, Continuous fun g => ‖F v g‖ := fun v => (hc v).norm
  have hk : Continuous fun k : Kf K (Fin n) => phi (fun v g => ‖F v g‖) (Eu.tA a * k.1) :=
    (phi_cont h.norm hcn).comp (continuous_const.mul continuous_subtype_val)
  rw [← cell h.norm hcn a, smul_eq_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg, Eu.dA,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top,
    ofReal_integral_eq_lintegral_ofReal (int_cpt hk) (.of_forall fun k => by
      show 0 ≤ phi (fun v g => ‖F v g‖) (Eu.tA a * k.1); rw [← phi_norm h]; exact norm_nonneg _)]
  congr 1
  exact lintegral_congr fun k => by rw [← phi_norm h, ofReal_norm_eq_enorm]
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : ∀ v : Pl K, GLv (Fin n) v → ℂ}
def ast (S : Finset (Pl K)) (mm : Pl K → Fin n → ℤ) : Eu.IwasawaCellIndex K n :=
  Finsupp.onFinset S (fun v => if v ∈ S then mm v else 0) fun v hv => by by_contra hc; simp [hc] at hv
theorem exponentExtendByZero_apply (S : Finset (Pl K)) (mm : Pl K → Fin n → ℤ) (v : Pl K) :
    ast S mm v = if v ∈ S then mm v else 0 := rfl
theorem support_exponentExtendByZero_subset (S : Finset (Pl K)) (mm : Pl K → Fin n → ℤ) : (ast S mm).support ⊆ S :=
  Finsupp.support_onFinset_subset
theorem finprod_localCellNormTerm_nonneg (a : Eu.IwasawaCellIndex K n) : 0 ≤ ∏ᶠ v, LocalCellNormTerm F v (a v) := finprod_nonneg fun v => zero_le_Bv v _
theorem glob_pos {S : Finset (Pl K)} (hS : Gd S F) (mm : Pl K → Fin n → ℤ) (hmm : ∀ v, 0 < LocalCellNormTerm F v (mm v)) :
    0 < ∏ᶠ v, LocalCellNormTerm F v (ast S mm v) := by
  rw [SymplecticTransfer.AbstractUnfolding.fp_eq (T := S) (fun v hv => Av_zero_eq_one_of_notMem hS.norm hv) le_rfl (support_exponentExtendByZero_subset S mm)]
  exact Finset.prod_pos fun v hv => by rw [exponentExtendByZero_apply, if_pos hv]; exact hmm v
theorem glob {S : Finset (Pl K)} (hS : Gd S F) (mm : Pl K → Fin n → ℤ) (hmm : ∀ v, 0 < LocalCellNormTerm F v (mm v))
    (hs : Summable fun a : Eu.IwasawaCellIndex K n => ∏ᶠ v, LocalCellNormTerm F v (a v)) (v0 : Pl K) : Summable (LocalCellNormTerm F v0) := by
  set T := insert v0 S
  let b : (Fin n → ℤ) → Eu.IwasawaCellIndex K n := fun m => (ast S mm).update v0 m
  have hb : ∀ m v, b m v = if v = v0 then m else ast S mm v := fun m v => by
    simp only [b, Finsupp.coe_update, Function.update_apply]
  have bs : ∀ m, (b m).support ⊆ T := fun m => (Finsupp.support_update_subset _ _).trans
    (Finset.insert_subset_insert _ (support_exponentExtendByZero_subset S mm))
  set C := ∏ v ∈ T.erase v0, LocalCellNormTerm F v (ast S mm v)
  have hC : 0 < C := Finset.prod_pos fun v hv => by
    have h1 := Finset.ne_of_mem_erase hv
    have h2 : v ∈ S := (Finset.mem_insert.1 (Finset.mem_of_mem_erase hv)).resolve_left h1
    rw [exponentExtendByZero_apply, if_pos h2]; exact hmm v
  have e : ∀ m, ∏ᶠ v, LocalCellNormTerm F v (b m v) = LocalCellNormTerm F v0 m * C := fun m => by
    rw [SymplecticTransfer.AbstractUnfolding.fp_eq (T := S) (fun v hv => Av_zero_eq_one_of_notMem hS.norm hv) (Finset.subset_insert _ _) (bs m),
      ← Finset.mul_prod_erase T _ (Finset.mem_insert_self _ _), hb, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun v hv => by rw [hb, if_neg (Finset.ne_of_mem_erase hv)]
  have inj : Function.Injective b := fun m m' h => by
    have := congrArg (fun a : Eu.IwasawaCellIndex K n => a v0) h
    simpa only [hb, if_pos rfl, if_true] using this
  have := hs.comp_injective inj
  simp only [Function.comp_def, e] at this
  exact (summable_mul_right_iff hC.ne').1 this
end RankinSelbergTheory.IntegralFactorisation
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.IntegralFactorisation
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
theorem ennreal_ne_top_left_of_mul_ne_top {a b : ℝ≥0∞} (h : a * b ≠ ⊤) (hb : b ≠ 0) : a ≠ ⊤ := fun ha => h (by rw [ha, ENNReal.top_mul hb])
theorem ennreal_ne_top_right_of_mul_ne_top {a b : ℝ≥0∞} (h : a * b ≠ ⊤) (ha : a ≠ 0) : b ≠ ⊤ := fun hb => h (by rw [hb, ENNReal.mul_top ha])
theorem euler (hM : Mid) : Euler := by
  intro K _ _ n μ DN ν hμ hD hν
  obtain ⟨c0, h0, h1, H⟩ := setLIntegral_mul_eq_mul_lintegral_mul_lintegral hM μ DN ν hμ hD hν
  refine ⟨c0.toReal, ENNReal.toReal_pos h0 h1, fun f F hf hfN hFc hFN hAe => ?_⟩
  obtain ⟨S, hS⟩ := of_aeS hAe
  have hΦ : Continuous (phi F) := phi_cont hS hFc
  have HH := H f (phi F) hf hΦ hfN (phi_inv hFN)
  have L : ∫⁻ g in DN, ‖pW f F g‖ₑ ∂μ = c0 * (∫⁻ x, ‖f x‖ₑ ∂ν) * ∫⁻ y, ‖phi F y‖ₑ ∂mf K n := by
    rw [← HH _ _ measurable_enorm measurable_enorm]
    exact lintegral_congr fun g => enorm_mul _ _
  have LΦ : ∫⁻ y, ‖phi F y‖ₑ ∂mf K n = ∑' a : Eu.IwasawaCellIndex K n, ENNReal.ofReal (∏ᶠ v, LocalCellNormTerm F v (a v)) := by
    rw [lintegral_mf_eq_tsum hΦ.measurable.enorm]
    exact tsum_congr fun a => dA_mul_lintegral_eq_finprod_localCellNormTerm hS hFc a
  have hpW : Continuous (pW f F) := (hf.comp continuous_fst).mul (hΦ.comp continuous_snd)
  constructor
  · intro hI hf0 hF0
    have fin : c0 * (∫⁻ x, ‖f x‖ₑ ∂ν) * ∫⁻ y, ‖phi F y‖ₑ ∂mf K n ≠ ⊤ := L ▸ hI.2.ne
    have pf : ∫⁻ x, ‖f x‖ₑ ∂ν ≠ 0 := by
      obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hf0
      have hp := ((RankinSelbergTheory.L1.sec K n).2 ν hν).2.1 _ hf.isOpen_support ⟨x0, hx0⟩
      refine ((lintegral_pos_iff_support hf.measurable.enorm).2 (hp.trans_le (measure_mono ?_))).ne'
      rintro g ⟨u, hu, ρ, hρ, rfl⟩
      simpa [Function.mem_support, hfN u hu] using hρ
    choose mm hmm using fun v => exists_Bv_pos hFc (hFN v) (hF0 v)
    have pΦ : ∫⁻ y, ‖phi F y‖ₑ ∂mf K n ≠ 0 := by
      rw [LΦ]
      exact ((ENNReal.ofReal_pos.2 (glob_pos hS mm hmm)).trans_le (ENNReal.le_tsum (f := fun a : Eu.IwasawaCellIndex K n => ENNReal.ofReal (∏ᶠ v, LocalCellNormTerm F v (a v))) (ast S mm))).ne'
    have f1 : c0 * ∫⁻ x, ‖f x‖ₑ ∂ν ≠ ⊤ := ennreal_ne_top_left_of_mul_ne_top fin pΦ
    have ff : ∫⁻ x, ‖f x‖ₑ ∂ν ≠ ⊤ := ennreal_ne_top_right_of_mul_ne_top f1 h0
    have fΦ : ∫⁻ y, ‖phi F y‖ₑ ∂mf K n ≠ ⊤ := ennreal_ne_top_right_of_mul_ne_top fin (mul_ne_zero h0 pf)
    have hfi : Integrable f ν := ⟨hf.aestronglyMeasurable, ff.lt_top⟩
    have hΦi : Integrable (phi F) (mf K n) := ⟨hΦ.aestronglyMeasurable, fΦ.lt_top⟩
    have hsP : Summable fun a : Eu.IwasawaCellIndex K n => ∏ᶠ v, LocalCellNormTerm F v (a v) := (summable_iff_tsum_ofReal_ne_top finprod_localCellNormTerm_nonneg).2 (LΦ ▸ fΦ)
    have hB : ∀ v, Summable (LocalCellNormTerm F v) := glob hS mm hmm hsP
    have hsum : HasSum (fun a : Eu.IwasawaCellIndex K n => ∏ᶠ v, LocalCellTerm F v (a v)) (∫ y, phi F y ∂mf K n) := by
      have := hasSum_integral_mf hΦ hΦi
      simp_rw [cell hS hFc] at this
      exact this
    refine ⟨hfi, fun v => (integrable_iff hFc v).2 (hB v), ∫ y, phi F y ∂mf K n, ?_, ?_⟩
    · simp_rw [intN_eq_tsum_localCellTerm]
      rw [← hsum.tsum_eq]
      exact SymplecticTransfer.AbstractUnfolding.hasProd_finsupp (fun v => summable_Av_of_summable_Bv v (hB v)) (fun v hv => Av_zero_eq_one_of_notMem hS hv) hsum.summable
    · exact (bil (π1 := Prod.fst) (π2 := Prod.snd) h1 HH (hf.comp continuous_fst).aestronglyMeasurable
        (hΦ.comp continuous_snd).aestronglyMeasurable hfi hΦi).2
  · intro hfi hFi hsum
    have hB : ∀ v, Summable (LocalCellNormTerm F v) := fun v => (integrable_iff hFc v).1 (hFi v)
    obtain ⟨C, hC⟩ := SymplecticTransfer.AbstractUnfolding.prod_bdd (B := fun v => ∑' m, LocalCellNormTerm F v m) (u := fun v => (∑' m, LocalCellNormTerm F v m) - 1)
      (fun v => tsum_nonneg fun m => zero_le_Bv v m) (hsum.congr fun v => by rw [norm_int hFc v (hFi v)])
      (.of_forall fun v => by linarith)
    obtain ⟨hsP, -⟩ := SymplecticTransfer.AbstractUnfolding.finsupp_bd (A := LocalCellNormTerm F) (T := S) (fun v x => zero_le_Bv v x) hB
      (fun v hv => Av_zero_eq_one_of_notMem hS.norm hv) (fun v => le_rfl) hC
    have fΦ : ∫⁻ y, ‖phi F y‖ₑ ∂mf K n ≠ ⊤ := by rw [LΦ]; exact (summable_iff_tsum_ofReal_ne_top finprod_localCellNormTerm_nonneg).1 hsP
    refine ⟨hpW.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, L]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top h1.lt_top hfi.2) fΦ.lt_top
end RankinSelbergTheory.IntegralFactorisation
end
end
