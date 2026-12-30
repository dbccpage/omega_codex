import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.UnfoldingFromIntegrability
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.EqualRankIntegrands
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.DualGauge
section
open NumberField Matrix MeasureTheory Filter Topology Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G GF AdelicRowVector IsRationalFundamentalDomain ad lr PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix Rap ΓR)
open LocalHarmonicAnalysis.FlathNumberField (jG)
namespace UnipotentFoldingMellin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem detA_unitriangular_mul (u : G K n) (hu : SymplecticTransfer.UniT (jG u)) (g : G K n) : adelicDet (u * g) = adelicDet g := by
  have : (jG u).val.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j h => (hu i j (le_of_lt h)).trans (one_apply_ne (ne_of_gt h)))]
    simp [fun i => hu i i le_rfl]
  rw [adelicDet_mul, show AutomorphicRepresentationsGL.adelicDet u = 1 from LocalHarmonicAnalysis.FlathNumberField.injective_vI (by rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, this, map_one]), one_mul]
theorem fold (hn : 0 < n) {μ : Measure (G K n)} [μ.IsHaarMeasure] {D} (hD : IsRationalFundamentalDomain 0 μ D) {φ φ' : G K n → ℂ} (s1 : IsSmoothBoundedCuspidal φ) (s2 : IsSmoothBoundedCuspidal φ')
    {ρ : G K n → ℂ} (mρ : Measurable ρ) (nρ : RankinSelbergTheory.IsAdelicUnipotentInvariant ρ)
    (hi : IntegrableOn (fun z => ‖PartialWhittakerCoefficient (χb K true) 1 φ z‖ * ‖ρ z‖) D μ) :
    ∫ z in D, PartialWhittakerCoefficient (χb K true) 1 φ z * φ' z * ρ z ∂μ =
      ∫ z in D, PartialWhittakerCoefficient (χb K true) 1 φ z * PartialWhittakerCoefficient (χb K false) 1 φ' z * ρ z ∂μ := by
  obtain ⟨B, hB⟩ := s2.bd 0
  have b' : ∀ g, ‖φ' g‖ ≤ B := RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hB
  have h1 := RankinSelbergTheory.C2.ps_b (F := K) true
  have hA := RankinSelbergTheory.C2.pa_of_au s1.toAu
  have Wc := RankinSelbergTheory.C2.W_cont (n := n) h1 s1.cont 1
  set W := PartialWhittakerCoefficient (χb K true) 1 φ with hW
  set f : G K n → ℂ := fun z => W z * φ' z * ρ z with hf'
  have hm : Measurable f := (Wc.measurable.mul s2.cont.measurable).mul mρ
  have hf : ∀ δ ∈ ΓR K n 0, ∀ z, f (δ * z) = f z := by
    intro δ hδ z
    obtain ⟨γ, hγ, rfl⟩ := id hδ
    simp only [hf']
    rw [show W (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * z) = W z from RankinSelbergTheory.C2.W_inv h1 hA (k := 0) hn _ hδ z, s2.inv, nρ _ (UnitaryConverseTheorem.UnfoldingMajorants.uni_rat hδ)]
  have fi : IntegrableOn f D μ := by
    refine (hi.const_mul B).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [hf', norm_mul]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b' z) (norm_nonneg (W z))) (norm_nonneg (ρ z))
    linarith
  rw [← UnitaryConverseTheorem.UnfoldingMajorants.setIntegral_unipotent_average_eq_setIntegral hD hm hf fi]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ e : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1, f (e.1.1 * z) =
      (W z * ρ z) * (φ' (e.1.1 * z) * conj (χb K false (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA e.1))) := fun e => by
    simp only [hf']
    rw [show W (e.1.1 * z) = _ from RankinSelbergTheory.C2.W_V h1 hA e.2 z, RankinSelbergTheory.C2.apply_VV_mul_of_nInv nρ e z,
      show conj (χb K false (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA e.1)) = χb K true (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA e.1) from UnitaryConverseTheorem.UnfoldingMajorants.conj_chi true _]
    ring
  simp only [e]
  rw [integral_const_mul]
  have ew : PartialWhittakerCoefficient (χb K false) 1 φ' z = ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, φ' (u.1.1 * z) * conj (χb K false (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 := rfl
  rw [ew]
  ring
theorem side (hn : 0 < n) {μ : Measure (G K n)} [μ.IsHaarMeasure] {D} (hD : IsRationalFundamentalDomain 0 μ D) {χ : IdeleGroup₃ K →* ℂˣ} (cχ : Continuous χ)
    (uχ : ∀ a, ‖(χ a : ℂ)‖ = 1) {φ φ' : G K n → ℂ} (s : IsSmoothBoundedCuspidal φ) (s' : IsSmoothBoundedCuspidal φ') {Φ : AdelicRowVector K (Fin n) → ℂ} (r : Rap Φ) {A : ℝ}
    (hI : IntegrableOn (fun z => ‖PartialWhittakerCoefficient (χb K true) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ (1 / 2 + A)) D μ) :
    Integrable (fun x => (χ (adelicDet x) : ℂ) * (PartialWhittakerCoefficient (χb K true) 1 φ x * φ' x * Φ (lr x)) *
      cexp ((1 / 2 + (A : ℂ)) * Real.log (ad x))) (μ.restrict D) ∧
    ∀ t : ℝ, ∫ z in D, (χ (adelicDet z) : ℂ) * (PartialWhittakerCoefficient (χb K true) 1 φ z * φ' z * Φ (lr z)) * (ad z : ℂ) ^ (1 / 2 + ((A : ℂ) + t * I)) ∂μ =
      Zad χ μ D (PartialWhittakerCoefficient (χb K true) 1 φ) (PartialWhittakerCoefficient (χb K false) 1 φ') Φ (1 / 2 + ((A : ℂ) + t * I)) := by
  obtain ⟨B, hB⟩ := s'.bd 0
  have b' : ∀ g, ‖φ' g‖ ≤ B := RankinSelbergTheory.EqualRankIntegral.norm_le_of_rightDerivativesBounded_zero hB
  have h1 := RankinSelbergTheory.C2.ps_b (F := K) true
  have Wc := RankinSelbergTheory.C2.W_cont (n := n) h1 s.cont 1
  set W := PartialWhittakerCoefficient (χb K true) 1 φ with hW
  have mΦ : Measurable fun z : G K n => Φ (lr z) := (r.1.comp RankinSelbergTheory.C2.lr_cont).measurable
  have mχ : Measurable fun z : G K n => (χ (adelicDet z) : ℂ) := (Units.continuous_val.comp (cχ.comp continuous_adelicDet)).measurable
  have ad0 := fun z : G K n => RankinSelbergTheory.ad_pos z
  constructor
  · have mm : Measurable fun x : G K n => (χ (adelicDet x) : ℂ) * (W x * φ' x * Φ (lr x)) * cexp ((1 / 2 + (A : ℂ)) * Real.log (ad x)) := by
      refine (mχ.mul ((Wc.measurable.mul s'.cont.measurable).mul mΦ)).mul (Complex.measurable_exp.comp (measurable_const.mul ?_))
      exact Complex.measurable_ofReal.comp (RankinSelbergTheory.ad_cont.measurable.log)
    refine (hI.const_mul B).mono' mm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [← ofReal_cpow_eq_exp_mul_log (ad0 z), norm_mul, norm_mul, uχ, one_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad0 z)]
    have e : (1 / 2 + (A : ℂ)).re = 1 / 2 + A := by simp
    rw [e]
    have p := Real.rpow_nonneg (ad0 z).le (1 / 2 + A)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b' z) (norm_nonneg (W z))) (norm_nonneg (Φ (lr z)))) p
    linarith
  · intro t
    set w : ℂ := 1 / 2 + ((A : ℂ) + t * I) with hw
    have wr : w.re = 1 / 2 + A := by simp [hw]
    have := fold hn hD s s' (ρ := fun z => Φ (lr z) * ((χ (adelicDet z) : ℂ) * (ad z : ℂ) ^ w))
      (mΦ.mul (mχ.mul (RankinSelbergTheory.ad_cont.measurable.complex_ofReal.pow_const _)))
      (fun u hu g => by beta_reduce; rw [RankinSelbergTheory.C2.lr_N hn u hu g, detA_unitriangular_mul u hu g, RankinSelbergTheory.C2.ad_N u hu g])
      (Integrable.congr hI (.of_forall fun z => by
        simp only [norm_mul, uχ, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad0 z), wr]
        ring))
    simp only [Zad]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; ext z; ring
    · congr 1; ext z; ring
end UnipotentFoldingMellin
open UnipotentFoldingMellin in
theorem UnipotentFoldingMellin.foldingMellin_of_whittaker_L1 (h : WhittakerL1Bound) : FoldingMellinInversion := by
  intro K _ _ n hn
  obtain ⟨σ, hσ⟩ := h K n hn
  refine ⟨σ, fun C μ D κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ A hA hμ hD hκ s1 s1' s2 s2' r1 r2 => ?_⟩
  have := hμ
  obtain ⟨U₁, o₁, f₁⟩ := s1.lev
  obtain ⟨U₂, o₂, f₂⟩ := s2.lev
  obtain ⟨m₁, c₁, h₁⟩ := hσ μ D U₁ Φ₁ hμ hD o₁ r1 (1 / 2 + A) (by linarith)
  obtain ⟨m₂, c₂, h₂⟩ := hσ μ D U₂ Φ₂ hμ hD o₂ r2 (1 / 2 + A) (by linarith)
  obtain ⟨B₁, b₁⟩ := s1.bd m₁
  obtain ⟨B₂, b₂⟩ := s2.bd m₂
  have S₁ := side hn hD C.c₁ C.u₁ s1 s1' r1 (h₁ true φ₁ B₁ s1 f₁ b₁).1
  have S₂ := side hn hD C.c₂ C.u₂ s2 s2' r2 (h₂ true φ₂ B₂ s2 f₂ b₂).1
  have F := mellin_integral_fubini (ν := μ.restrict D) hκ A RankinSelbergTheory.ad_cont.measurable RankinSelbergTheory.ad_pos S₁.1 S₂.1
  simp only [S₁.2, S₂.2] at F
  rw [← F]
  simp only [Lam]
  congr 1; ext z
  congr 1; ext y
  simp only [FourVectorIntegrand, wt]
  ring
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G IsRationalFundamentalDomain ad lr iT ti PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal ΓR)
open LocalHarmonicAnalysis.FlathNumberField (jG φK AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (GG jH rG AdelicColumnRadical sA)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
namespace UnipotentFoldingMellin
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (n) in
def tt (A : Type) [CommRing A] (i : Fin n) : Aˣ := (-1) ^ (i : ℕ)
theorem tt_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (i : Fin n) :
    Units.map f.toMonoidHom (tt n A i) = tt n B i := by simp [tt]
theorem tt_alt {A : Type} [CommRing A] {i j : Fin n} (h : (j : ℕ) = i + 1) :
    (tt n A i).val * ((tt n A j)⁻¹).val = -1 := by
  have e : tt n A i = -1 * tt n A j := by simp [tt, h, pow_succ]
  rw [e]
  simp
def cj (a : GG K n) : GG K n ≃ₜ* GG K n :=
  { MulAut.conj a with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
theorem conjugation_apply₂ (a u : GG K n) : cj a u = a * u * a⁻¹ := rfl
theorem mem_Gamma1_iff_cj_mem (γ : GL (Fin n) K) (u : GG K n) : u ∈ Γ1 K (Fin n) ↔ cj (rG γ) u ∈ Γ1 K (Fin n) := by
  have ha : (rG γ : GG K n) ∈ Γ1 K (Fin n) := LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_ΓL.2 ⟨γ, rfl⟩
  rw [conjugation_apply₂, Subgroup.mul_mem_cancel_right _ (inv_mem ha), Subgroup.mul_mem_cancel_left _ ha]
abbrev a1 (K : Type) [Field K] [NumberField K] (n : ℕ) : GG K n := rG (SymplecticTransfer.dg (tt n K))
theorem jH_cj_eq_dg_mul_mul_inv (u : GG K n) : jH (cj (a1 K n) u) = SymplecticTransfer.dg (tt n (AdeleRingProduct K)) * jH u * (SymplecticTransfer.dg (tt n (AdeleRingProduct K)))⁻¹ := by
  rw [conjugation_apply₂, map_mul, map_mul, map_inv, LocalHarmonicAnalysis.StrongMultiplicityOne₂.jH_rG_eq_map, SymplecticTransfer.map_diagonalGL₂]
  simp only [tt_map]
theorem mem_VV_iff_cj_mem (u : GG K n) : u ∈ AdelicColumnRadical n K 1 ↔ cj (a1 K n) u ∈ AdelicColumnRadical n K 1 := by
  rw [RankinSelbergTheory.L2.mem_unipotent_iff_unitriangular₂, RankinSelbergTheory.L2.mem_unipotent_iff_unitriangular₂, jH_cj_eq_dg_mul_mul_inv]
  refine ⟨fun h => h.conj_diagonalGL _, fun h => ?_⟩
  have := h.conj_diagonalGL (tt n (AdeleRingProduct K))⁻¹
  simpa [SymplecticTransfer.diagonalGL_inv₃, mul_assoc] using this
theorem superdiagonalSum_conjugation_eq_neg (u : GG K n) : sA (cj (a1 K n) u) = -sA u := by
  rw [sA, sA, jH_cj_eq_dg_mul_mul_inv, SymplecticTransfer.superdiagonalSum_fin, SymplecticTransfer.superdiagonalSum_fin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [SymplecticTransfer.diagonalGL_conj_val]
    linear_combination ((jH u).val i j) * tt_alt (A := AdeleRingProduct K) h
  · simp
theorem whittakerCoeff_inv_char_translate {φ : G K n → ℂ} (hφ : RankinSelbergTheory.Au φ) {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (g : G K n) :
    PartialWhittakerCoefficient χ⁻¹ 1 φ ((rationalToAdelicGL₄ K _ (SymplecticTransfer.dg (tt n K)))⁻¹ * g) = PartialWhittakerCoefficient χ 1 φ g := by
  obtain ⟨ν', E', q', h⟩ : ∃ ν' E', SymplecticTransfer.IsQ (Γ1 K (Fin n)) (AdelicColumnRadical n K 1) ν' E' ∧ ∀ F : AdelicColumnRadical n K 1 → ℂ,
      ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, F ⟨cj (a1 K n) u.1, (mem_VV_iff_cj_mem _).1 u.2⟩ ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 = ∫ v in E', F v ∂ν' :=
    ⟨_, _, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1).iso (restrictContinuousMulEquiv (cj (a1 K n)) mem_VV_iff_cj_mem) (fun u => mem_Gamma1_iff_cj_mem _ u.1),
      fun F => (setInt_iso (restrictContinuousMulEquiv (cj (a1 K n)) mem_VV_iff_cj_mem) F).symm⟩
  let Φ : GG K n → ℂ := res1 (SymplecticTransfer.rt g φ)
  have hΦ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Aut Φ := ⟨(hφ.cont.comp ((continuous_subtype_val).mul continuous_const)), fun γ x => by
    show φ (rationalToAdelicGL₄ K _ γ * x.1 * _) = φ (x.1 * _)
    rw [mul_assoc, hφ.inv]⟩
  let f : AdelicColumnRadical n K 1 → ℂ := fun v => Φ (v.1 * 1) * conj (χ (sA v.1))
  have h2 := h f
  have h3 := q'.integral_eq (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1) (f := f) fun γ a u => by
    simpa [f] using LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicWhittakerIntegrand_rational_mul hχ hΦ 1 _ a γ.2 _ u.2
  have h4 : PartialWhittakerCoefficient χ 1 φ g = ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K 1, f u ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K 1 := RankinSelbergTheory.WK_eq_Wk_res1_rt χ 1 φ _
  rw [h4, ← h3, ← h2, PartialWhittakerCoefficient]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show φ (u.1.1 * ((rationalToAdelicGL₄ K _ (SymplecticTransfer.dg (tt n K)))⁻¹ * g)) * conj (χ⁻¹ (sA u.1)) =
    φ ((cj (a1 K n) u.1 * 1).1 * g) * conj (χ (sA (cj (a1 K n) u.1)))
  rw [superdiagonalSum_conjugation_eq_neg, AddChar.inv_apply, mul_one]
  congr 1
  show _ = φ (rationalToAdelicGL₄ K _ (SymplecticTransfer.dg (tt n K)) * u.1.1 * (rationalToAdelicGL₄ K _ (SymplecticTransfer.dg (tt n K)))⁻¹ * g)
  rw [mul_assoc, mul_assoc, hφ.inv]
variable (K n) in
def bt : GL (Fin n) K := SymplecticTransfer.starGL (SymplecticTransfer.dg (tt n K))⁻¹
theorem exists_signMatrix_eq_diagonal : ∃ τ : Fin n → Kˣ, bt K n = SymplecticTransfer.dg τ := ⟨_, by rw [bt, ← SymplecticTransfer.diagonalGL_inv₃, SymplecticTransfer.starGL_diagonalGL]⟩
theorem star_rational_eq_diagonal_inv : adelicOuterInvolution (rationalToAdelicGL₄ K _ (bt K n)) = (rationalToAdelicGL₄ K _ (SymplecticTransfer.dg (tt n K)))⁻¹ := by
  rw [bt, ← adelicOuterInvolution_rational, adelicOuterInvolution_involutive, map_inv]
theorem bt_mem_rowGrp (hn : 0 < n) : bt K n ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n (n - 1) K := by
  intro i j hi hj
  rw [bt, SymplecticTransfer.starGL_val, inv_inv, SymplecticTransfer.diagonalGL_val, diagonal_apply]
  by_cases e : j = i
  · subst e
    have : (j.rev : ℕ) = 0 := by
      have := j.2
      simp only [Fin.val_rev]
      omega
    have t1 : tt n K j.rev = 1 := by unfold tt; rw [this, pow_zero]
    simp [t1]
  · have : j.rev ≠ i.rev := fun h => e (Fin.rev_injective h)
    simp [this, e]
theorem tilde_whittaker_bt_mul {φ : G K n → ℂ} (hφ : RankinSelbergTheory.Au φ) (c : Bool) (x : G K n) :
    dualWhittaker₃ (PartialWhittakerCoefficient (χb K c) 1 φ) (rationalToAdelicGL₄ K _ (bt K n) * x) = PartialWhittakerCoefficient (χb K c) 1 (ti φ) x := by
  have e : (χb K (!c))⁻¹ = χb K c := by cases c <;> simp [χb]
  have A := whittakerCoeff_inv_char_translate hφ (RankinSelbergTheory.C2.ps_b (F := K) (!c)) (RankinSelbergTheory.L2.LongWeylElement₂ K n * iT x)
  have B := RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose hφ (RankinSelbergTheory.C2.ps_b (F := K) (!c)) x
  rw [e] at A B
  rw [UnitaryConverseTheorem.Cp.LocalGauges.dualWhittaker_mul, star_rational_eq_diagonal_inv]
  exact A.trans B.symm
theorem dual_whittaker_rational_invariant (hn : 0 < n) {φ : G K n → ℂ} (hφ : RankinSelbergTheory.Au φ) (c : Bool) {δ : G K n} (hδ : δ ∈ ΓR K n 0) (x : G K n) :
    dualWhittaker₃ (PartialWhittakerCoefficient (χb K c) 1 φ) (δ * x) = dualWhittaker₃ (PartialWhittakerCoefficient (χb K c) 1 φ) x := by
  obtain ⟨γ, hγ, rfl⟩ := id hδ
  have m : adelicOuterInvolution (rationalToAdelicGL₄ K _ γ) ∈ ΓR K n 0 := by
    refine ⟨SymplecticTransfer.starGL γ, RankinSelbergTheory.Eu.rat_uni.1 ?_, (adelicOuterInvolution_rational γ).symm⟩
    rw [SymplecticTransfer.map_starGL]
    exact (RankinSelbergTheory.Eu.rat_uni.2 hγ).star
  rw [UnitaryConverseTheorem.Cp.LocalGauges.dualWhittaker_mul]
  exact RankinSelbergTheory.C2.W_inv (RankinSelbergTheory.C2.ps_b c) (RankinSelbergTheory.C2.pa_of_au hφ) (k := 0) hn _ m _
theorem conj_mem {τ : Fin n → Kˣ} {δ : G K n} (hδ : δ ∈ ΓR K n 0) :
    rationalToAdelicGL₄ K _ (SymplecticTransfer.dg τ) * δ * (rationalToAdelicGL₄ K _ (SymplecticTransfer.dg τ))⁻¹ ∈ ΓR K n 0 := by
  obtain ⟨γ, hγ, rfl⟩ := id hδ
  refine ⟨SymplecticTransfer.dg τ * γ * (SymplecticTransfer.dg τ)⁻¹, RankinSelbergTheory.Eu.rat_uni.1 ?_, by simp⟩
  rw [map_mul, map_mul, map_inv, SymplecticTransfer.map_diagonalGL₂]
  exact (RankinSelbergTheory.Eu.rat_uni.2 hγ).conj_diagonalGL _
theorem translate {μ : Measure (G K n)} [μ.IsHaarMeasure] {D} (hD : IsRationalFundamentalDomain 0 μ D) (τ : Fin n → Kˣ) {F : G K n → ℂ}
    (hF : ∀ δ ∈ ΓR K n 0, ∀ x, F (δ * x) = F x) :
    ∫ x in D, F (rationalToAdelicGL₄ K _ (SymplecticTransfer.dg τ) * x) ∂μ = ∫ x in D, F x ∂μ := by
  set b := rationalToAdelicGL₄ K _ (SymplecticTransfer.dg τ) with hb
  have binv : b⁻¹ = rationalToAdelicGL₄ K _ (SymplecticTransfer.dg τ⁻¹) := by rw [hb, SymplecticTransfer.diagonalGL_inv₃, map_inv]
  have : SMulInvariantMeasure (ΓR K n 0) (G K n) μ := ⟨fun c s hs => by
    simpa [Subgroup.smul_def] using measure_preimage_mul μ c.1 s⟩
  let e' : ΓR K n 0 → ΓR K n 0 := fun g => ⟨b⁻¹ * g.1 * b, by
    have := conj_mem (τ := τ⁻¹) g.2
    rwa [← binv, inv_inv] at this⟩
  let e : ΓR K n 0 → ΓR K n 0 := fun g => ⟨b * g.1 * b⁻¹, conj_mem g.2⟩
  have eb : Function.Bijective e := Function.bijective_iff_has_inverse.2 ⟨e',
    fun g => Subtype.ext (by simp [e, e', mul_assoc]), fun g => Subtype.ext (by simp [e, e', mul_assoc])⟩
  have hD' : IsFundamentalDomain (ΓR K n 0) ((b⁻¹ * ·) ⁻¹' D) μ :=
    hD.preimage_of_equiv (measurePreserving_mul_left μ b⁻¹).quasiMeasurePreserving (e := e) eb
      (fun g x => by
        show b⁻¹ * (b * g.1 * b⁻¹ * x) = g.1 * (b⁻¹ * x)
        simp [mul_assoc])
  have e0 : (b * ·) ⁻¹' ((b⁻¹ * ·) ⁻¹' D) = D := by ext x; simp
  have e1 := (measurePreserving_mul_left μ b).setIntegral_preimage_emb (measurableEmbedding_mulLeft b) F ((b⁻¹ * ·) ⁻¹' D)
  rw [e0] at e1
  rw [e1]
  exact hD'.setIntegral_eq hD fun γ x => hF γ.1 γ.2 x
end UnipotentFoldingMellin
open UnipotentFoldingMellin in
theorem UnipotentFoldingMellin.additiveCharacterChange₃ : AdditiveCharacterChange := by
  intro K _ _ n hn
  refine ⟨(GeneralLinearGroup.det (bt K n))⁻¹, fun χ μ D φ φ' Φ s cχ hμ hD s1 s2 cΦ => ?_⟩
  have := hμ
  obtain ⟨τ, hτ⟩ := exists_signMatrix_eq_diagonal (K := K) (n := n)
  set F : G K n → ℂ := fun x => dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ) x * dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ') x * Φ (lr x) *
    ((χ (adelicDet x) : ℂ) * (ad x : ℂ) ^ s) with hF
  set c : ℂ := (χ (principalIdele₂ K (GeneralLinearGroup.det (bt K n))) : ℂ) with hc
  have pt : ∀ x, F (rationalToAdelicGL₄ K _ (bt K n) * x) = c * (PartialWhittakerCoefficient (χb K true) 1 (ti φ) x * PartialWhittakerCoefficient (χb K false) 1 (ti φ') x * Φ (lr x) *
      ((χ (adelicDet x) : ℂ) * (ad x : ℂ) ^ s)) := fun x => by
    simp only [hF]
    rw [tilde_whittaker_bt_mul s1.toAu, tilde_whittaker_bt_mul s2.toAu, RankinSelbergTheory.C2.lr_P hn _ ⟨bt K n, bt_mem_rowGrp hn, rfl⟩ x, RankinSelbergTheory.C2.ad_G, adelicDet_mul, adelicDet_rational, map_mul, Units.val_mul]
    ring
  have inv : ∀ δ ∈ ΓR K n 0, ∀ x, F (δ * x) = F x := fun δ hδ x => by
    have u := UnitaryConverseTheorem.UnfoldingMajorants.uni_rat hδ
    simp only [hF]
    rw [dual_whittaker_rational_invariant hn s1.toAu _ hδ, dual_whittaker_rational_invariant hn s2.toAu _ hδ, RankinSelbergTheory.C2.lr_N hn δ u x, RankinSelbergTheory.C2.ad_N δ u x, detA_unitriangular_mul δ u x]
  have T := translate hD τ inv
  rw [← hτ] at T
  simp only [pt] at T
  rw [integral_const_mul] at T
  have c0 : c ≠ 0 := Units.ne_zero _
  have : (χ (principalIdele₂ K (GeneralLinearGroup.det (bt K n))⁻¹) : ℂ) = c⁻¹ := by
    rw [map_inv, map_inv, Units.val_inv_eq_inv_val]
  rw [this]
  simp only [Zad]
  rw [show (∫ x in D, dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ) x * dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ') x * Φ (lr x) * ((χ (adelicDet x) : ℂ) * (ad x : ℂ) ^ s) ∂μ) = ∫ x in D, F x ∂μ from rfl, ← T]
  field_simp
end CyclicBaseChange.E.S
end
end
section
noncomputable section
namespace CyclicBaseChange.E.S
theorem foldingMellinInversion_of_whittakerL1Bound (h : WhittakerL1Bound) : FoldingMellinInversion := UnipotentFoldingMellin.foldingMellin_of_whittaker_L1 h
theorem flip : AdditiveCharacterChange := UnipotentFoldingMellin.additiveCharacterChange₃
theorem shift : ContourShift := UnipotentFoldingMellin.shiftA
end CyclicBaseChange.E.S
end
end
