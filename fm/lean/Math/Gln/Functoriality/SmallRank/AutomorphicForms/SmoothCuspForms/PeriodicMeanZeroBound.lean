import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2

def Per {r : ℕ} (g : (Fin r → ℝ) → ℂ) : Prop := ∀ (k : Fin r → ℤ) x, g (x + fun i => (k i : ℝ)) = g x

theorem frac_mem {r : ℕ} (x : Fin r → ℝ) : ∃ k : Fin r → ℤ, x + (fun i => (k i : ℝ)) ∈ Icc (0 : Fin r → ℝ) 1 := by
  refine ⟨fun i => -⌊x i⌋, fun i => ?_, fun i => ?_⟩ <;>
    simp only [Pi.add_apply, Int.cast_neg, Pi.zero_apply, Pi.one_apply]
  · linarith [Int.floor_le (x i)]
  · linarith [Int.lt_floor_add_one (x i)]

theorem dist_le {r : ℕ} {x z : Fin r → ℝ} (hx : x ∈ Icc (0 : Fin r → ℝ) 1) (hz : z ∈ Icc (0 : Fin r → ℝ) 1) :
    ‖x - z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    have a1 := hx.1 i; have a2 := hx.2 i; have a3 := hz.1 i; have a4 := hz.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at a1 a2 a3 a4
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith

theorem vol_Icc {r : ℕ} : volume (Icc (0 : Fin r → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

theorem exists_zero {r : ℕ} {h : (Fin r → ℝ) → ℝ} (hc : Continuous h) (h0 : ∫ x in Icc (0 : Fin r → ℝ) 1, h x = 0) :
    ∃ z ∈ Icc (0 : Fin r → ℝ) 1, h z = 0 := by
  have hK : IsCompact (Icc (0 : Fin r → ℝ) 1) := isCompact_Icc
  have hne : (Icc (0 : Fin r → ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hpre : IsPreconnected (Icc (0 : Fin r → ℝ) 1) := (convex_Icc 0 1).isPreconnected
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hne hc.continuousOn
  obtain ⟨b, hb, hbmax⟩ := hK.exists_isMaxOn hne hc.continuousOn
  have hint : IntegrableOn h (Icc (0 : Fin r → ℝ) 1) := hc.continuousOn.integrableOn_compact hK
  have hc' : ∀ c : ℝ, IntegrableOn (fun _ => c) (Icc (0 : Fin r → ℝ) 1) := fun c =>
    continuous_const.continuousOn.integrableOn_compact hK
  have lo : h a ≤ 0 := by
    have := setIntegral_mono_on (hc' (h a)) hint measurableSet_Icc (fun x hx => hamin hx)
    rw [setIntegral_const, h0] at this
    simpa [Measure.real, vol_Icc] using this
  have hi : 0 ≤ h b := by
    have := setIntegral_mono_on hint (hc' (h b)) measurableSet_Icc (fun x hx => hbmax hx)
    rw [setIntegral_const, h0] at this
    simpa [Measure.real, vol_Icc] using this
  obtain ⟨z, hz, e⟩ := hpre.intermediate_value ha hb hc.continuousOn ⟨lo, hi⟩
  exact ⟨z, hz, e⟩

theorem bd1 {r : ℕ} {g : (Fin r → ℝ) → ℂ} (hd : Differentiable ℝ g) (hp : Per g)
    (h0 : ∫ x in Icc (0 : Fin r → ℝ) 1, g x = 0) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (x) : ‖g x‖ ≤ 2 * M := by
  have hK : IsCompact (Icc (0 : Fin r → ℝ) 1) := isCompact_Icc
  have hint : IntegrableOn g (Icc (0 : Fin r → ℝ) 1) := hd.continuous.continuousOn.integrableOn_compact hK
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨zr, hzr, er⟩ := exists_zero (h := fun x => (g x).re) (Complex.continuous_re.comp hd.continuous) (by
    have := integral_re hint; simp only [RCLike.re_to_complex] at this; rw [this, h0]; rfl)
  obtain ⟨zi, hzi, ei⟩ := exists_zero (h := fun x => (g x).im) (Complex.continuous_im.comp hd.continuous) (by
    have := integral_im hint; simp only [RCLike.im_to_complex] at this; rw [this, h0]; rfl)
  obtain ⟨k, hk⟩ := frac_mem x
  rw [← hp k x]
  set y := x + fun i => (k i : ℝ)
  have mvt : ∀ z ∈ Icc (0 : Fin r → ℝ) 1, ‖g y - g z‖ ≤ M := fun z hz => by
    have := (convex_Icc (0 : Fin r → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hd w) (fun w _ => hM w) hz hk
    exact this.trans (mul_le_of_le_one_right M0 (dist_le hk hz))
  calc ‖g y‖ ≤ |(g y).re| + |(g y).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |(g y - g zr).re| + |(g y - g zi).im| := by
        simp only [Complex.sub_re, Complex.sub_im]; rw [er, ei, sub_zero, sub_zero]
    _ ≤ ‖g y - g zr‖ + ‖g y - g zi‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
    _ ≤ M + M := add_le_add (mvt zr hzr) (mvt zi hzi)
    _ = 2 * M := by ring

theorem e1 (m : ℕ) : (volume.restrict (Icc (0 : Fin m → ℝ) 1)) = Measure.pi fun _ => volume.restrict (Icc (0 : ℝ) 1) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]; rfl

theorem split {n : ℕ} (i : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℂ} (hF : Continuous F) :
    ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, F x =
      ∫ y in Icc (0 : Fin n → ℝ) 1, ∫ t in (0 : ℝ)..1, F (Fin.insertNth i t y) := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume.restrict (Icc (0 : ℝ) 1)) i
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hi : Integrable (fun p => F (e.symm p)) ((volume.restrict (Icc (0 : ℝ) 1)).prod
      (Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))) := by
    refine (hp.integrable_comp_emb e.measurableEmbedding).1 ?_
    have : (fun p => F (e.symm p)) ∘ e = F := funext fun x => by simp
    rw [this, ← e1]
    exact hF.continuousOn.integrableOn_compact isCompact_Icc
  have h1 : ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, F x = ∫ p, F (e.symm p) ∂((volume.restrict (Icc (0 : ℝ) 1)).prod
      (Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [e1, ← hp.integral_comp' (g := fun p => F (e.symm p))]; simp
  rw [h1, integral_prod_symm _ hi, e1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rfl

end RankinSelbergTheory.A2
end
end
section
open MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2

theorem insertNth_add₂ {n : ℕ} (i : Fin (n + 1)) (t s : ℝ) (y : Fin n → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i t y + Pi.single i s = Fin.insertNth (α := fun _ => ℝ) i (t + s) y := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp

theorem single_int {r : ℕ} (i : Fin r) : (fun j => (((Pi.single i (1 : ℤ) : Fin r → ℤ) j : ℤ) : ℝ)) = Pi.single i (1 : ℝ) := by
  funext j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem Per.single {r : ℕ} {g : (Fin r → ℝ) → ℂ} (hp : Per g) (i : Fin r) (x) : g (x + Pi.single i 1) = g x := by
  have := hp (Pi.single i 1) x; rwa [single_int] at this

theorem Per.shift {r : ℕ} {g : (Fin r → ℝ) → ℂ} (hp : Per g) (a : Fin r → ℝ) : Per fun x => g (x + a) := fun k x => by
  simp only; rw [add_right_comm, hp]

theorem shift1 {n : ℕ} (i : Fin (n + 1)) {G : (Fin (n + 1) → ℝ) → ℂ} (hG : Continuous G)
    (hp : ∀ x, G (x + Pi.single i 1) = G x) (s : ℝ) :
    ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, G (x + Pi.single i s) = ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, G x := by
  refine (split i (F := fun x => G (x + Pi.single i s)) (by fun_prop)).trans (Eq.trans ?_ (split i hG).symm)
  refine integral_congr_ae (.of_forall fun y => ?_)
  have per : Function.Periodic (fun t => G (Fin.insertNth i t y)) 1 := fun t => by
    simp only; rw [← insertNth_add₂]; exact hp _
  simp only [insertNth_add₂]
  rw [intervalIntegral.integral_comp_add_right (fun t => G (Fin.insertNth i t y)), zero_add, add_comm 1 s,
    per.intervalIntegral_add_eq s 0, zero_add]

theorem shift {r : ℕ} {G : (Fin r → ℝ) → ℂ} (hG : Continuous G) (hp : Per G) (a : Fin r → ℝ) :
    ∫ x in Icc (0 : Fin r → ℝ) 1, G (x + a) = ∫ x in Icc (0 : Fin r → ℝ) 1, G x := by
  cases r with
  | zero => congr 1; funext x; congr 1; exact Subsingleton.elim _ _
  | succ n =>
    have key : ∀ S : Finset (Fin (n + 1)), ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, G (x + ∑ i ∈ S, Pi.single i (a i)) =
        ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, G x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [← ih, Finset.sum_insert hi]
        have := shift1 i (G := fun x => G (x + ∑ i ∈ S, Pi.single i (a i))) (hG.comp (continuous_id.add continuous_const))
          (fun x => (hp.shift _).single i x) (a i)
        rw [← this]
        congr 1; funext x; congr 1; abel
    have := key Finset.univ
    rwa [Finset.univ_sum_single] at this

theorem integral_fderiv_periodic_eq_zero {n : ℕ} (i : Fin (n + 1)) {g : (Fin (n + 1) → ℝ) → ℂ} (hg : ContDiff ℝ 1 g) (hp : Per g) :
    ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, fderiv ℝ g x (Pi.single i 1) = 0 := by
  rw [split i ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)]
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have : ∀ y : Fin n → ℝ, ∫ t in (0 : ℝ)..1, fderiv ℝ g (Fin.insertNth i t y) (Pi.single i 1) = 0 := fun y => by
    have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) i t y) (Pi.single i 1) t := fun t => by
      have e : (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) i t y) = fun t => Fin.insertNth i 0 y + t • Pi.single i 1 := by
        funext t; rw [show t • (Pi.single i 1 : Fin (n + 1) → ℝ) = Pi.single i t by simp [← Pi.single_smul],
          insertNth_add₂, zero_add]
      rw [e]
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)).const_add (Fin.insertNth i 0 y)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (Fin.insertNth i t y))
      (fun t _ => (hd _).hasFDerivAt.comp_hasDerivAt t (hpath t))
      ((((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_iff_continuousAt.2 fun t => (hpath t).continuousAt)).intervalIntegrable _ _)]
    rw [← zero_add (1 : ℝ), ← insertNth_add₂, hp.single, sub_self]
  simp [this]

theorem opNorm_le_sum_norm_single {r : ℕ} (L : (Fin r → ℝ) →L[ℝ] ℂ) : ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ :=
  L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => by
    calc ‖L v‖ = ‖∑ i, v i • L (Pi.single i 1)‖ := by
          congr 1; conv_lhs => rw [← Finset.univ_sum_single v]
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [← map_smul]; congr 1; simp [← Pi.single_smul]
      _ ≤ ∑ i, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖L (Pi.single i 1)‖ * ‖v‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]

theorem per_bd {r : ℕ} (j : ℕ) : ∀ g : (Fin r → ℝ) → ℂ, ContDiff ℝ ∞ g → Per g →
    ∫ x in Icc (0 : Fin r → ℝ) 1, g x = 0 →
    ∀ M : ℝ, (∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) → ∀ x, ‖g x‖ ≤ (2 * r) ^ j * M := by
  induction j with
  | zero => intro g _ _ _ M hM x; simpa using hM x
  | succ j ih =>
    intro g hg hp h0 M hM x
    have hd := contDiff_infty_iff_fderiv.1 hg
    have key : ∀ i : Fin r, ∀ y, ‖fderiv ℝ g y (Pi.single i 1)‖ ≤ (2 * r) ^ j * M := by
      intro i y
      cases r with
      | zero => exact i.elim0
      | succ n =>
        refine ih (fun x => fderiv ℝ g x (Pi.single i 1)) (hd.2.clm_apply contDiff_const) ?_
          (integral_fderiv_periodic_eq_zero i (hg.of_le (by exact_mod_cast le_top)) hp) M ?_ y
        · intro k x
          have e : (fun y => g (y + fun i => (k i : ℝ))) = g := funext (hp k)
          simp only; rw [← fderiv_comp_add_right, e]
        · intro x
          have h1 : ‖ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
            rw [ContinuousLinearMap.apply_apply, one_mul]
            exact (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
              ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
                by_cases h : j = i
                · subst h; simp
                · simp [Pi.single_eq_of_ne h]))
          have h2 := (ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)).norm_iteratedFDeriv_comp_left
            hd.2.contDiffAt (n := j) (x := x) (by exact_mod_cast le_top)
          refine (h2.trans (mul_le_of_le_one_left (norm_nonneg _) h1)).trans ?_
          rw [norm_iteratedFDeriv_fderiv]; exact hM x
    have hD : ∀ y, ‖fderiv ℝ g y‖ ≤ r * ((2 * r) ^ j * M) := fun y =>
      (opNorm_le_sum_norm_single _).trans ((Finset.sum_le_sum fun i _ => key i y).trans (by simp))
    refine (bd1 hd.1 hp h0 hD x).trans (le_of_eq ?_)
    ring

end RankinSelbergTheory.A2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
instance measurableSpace_finiteAdele : MeasurableSpace (FiniteAdeles₄ K) := borel _
instance borelSpace_finiteAdele : BorelSpace (FiniteAdeles₄ K) := ⟨rfl⟩
instance (priority := high) measurableSpace_infiniteAdele : MeasurableSpace (IdeleGroup₃ K) := borel _
instance borelSpace_infiniteAdele : BorelSpace (IdeleGroup₃ K) := ⟨rfl⟩
abbrev AdelicRowVector (K : Type) [Field K] [NumberField K] (ι : Type) := ι → AdeleRingProduct K
abbrev ArchimedeanRowVector (K : Type) [Field K] (ι : Type) := ι → ArchimedeanCompletionProduct K
def rv (ξ : ι → K) : AdelicRowVector K ι := fun i => φK K (ξ i)
def inf (x : AdelicRowVector K ι) : ArchimedeanRowVector K ι := fun i => (x i).1
def fin (x : AdelicRowVector K ι) : ι → FiniteAdeles₄ K := fun i => (x i).2
def act (x : AdelicRowVector K ι) (g : GA K ι) : AdelicRowVector K ι := x ᵥ* adelicMatrixHom₂ g
def iT (g : GA K ι) : GA K ι := LocalHarmonicAnalysis.FlathNumberField.tG ⟨(adelicMatrixHom₂ g⁻¹)ᵀ, (adelicMatrixHom₂ g)ᵀ,
  by rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one],
  by rw [← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one]⟩
def ad (g : GA K ι) : ℝ := abI (adelicDet g)
variable (K) in
def bR : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ (ArchimedeanCompletionProduct K) := mixedEmbedding.latticeBasis K
variable (K) in
def μR : Measure (ArchimedeanCompletionProduct K) := (bR K).addHaar
variable (K) in
def μF : Measure (FiniteAdeles₄ K) := Measure.addHaarMeasure ⟨⟨IntegralFiniteAdeles₃ K, isCompact_integralFiniteAdeles₄⟩, by
  rw [isOpen_integralFiniteAdeles₄.interior_eq]; exact ⟨0, zero_mem _⟩⟩
instance : (μR K).IsAddHaarMeasure := by unfold μR; infer_instance
instance : (μF K).IsAddHaarMeasure := by unfold μF; infer_instance
variable (K ι) in
def μV : Measure (AdelicRowVector K ι) := Measure.pi fun _ => (μR K).prod (μF K)
variable (K ι) in
def μI : Measure (ArchimedeanRowVector K ι) := Measure.pi fun _ => μR K
variable (K ι) in
def μf : Measure (ι → FiniteAdeles₄ K) := Measure.pi fun _ => μF K
instance : BorelSpace (AdeleRingProduct K) := inferInstance
instance : MeasurableAdd (ArchimedeanCompletionProduct K) := inferInstance
instance : MeasurableAdd (AdeleRingProduct K) := inferInstance
instance : SigmaFinite (μR K) := inferInstance
instance : SigmaFinite (μF K) := inferInstance
instance : ((μR K).prod (μF K)).IsAddHaarMeasure := inferInstance
instance : (μV K ι).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (μI K ι).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (μf K ι).IsAddHaarMeasure := by unfold μf; infer_instance
def FT (Φ : AdelicRowVector K ι → ℂ) (y : AdelicRowVector K ι) : ℂ := ∫ x, Φ x * χK K (x ⬝ᵥ y) ∂μV K ι
def Lev (N : ℕ) (x : AdelicRowVector K ι) : Prop := ∀ i, (N : FiniteAdeles₄ K) * (x i).2 ∈ IntegralFiniteAdeles₃ K
def Bd (N : ℕ) (k C : ℝ) (Φ : AdelicRowVector K ι → ℂ) : Prop := ∀ x, ‖Φ x‖ ≤ C * (1 + ‖inf x‖) ^ (-k) ∧ (Φ x ≠ 0 → Lev N x)
def Rap (Φ : AdelicRowVector K ι → ℂ) : Prop := Continuous Φ ∧ ∃ N, 0 < N ∧ ∀ k, ∃ C, Bd N k C Φ
def RapidDecayWithFourier (Φ : AdelicRowVector K ι → ℂ) : Prop := Rap Φ ∧ Rap (FT Φ)
def pureTensor₃ (a : ArchimedeanRowVector K ι → ℂ) (b : (ι → FiniteAdeles₄ K) → ℂ) (x : AdelicRowVector K ι) : ℂ := a (inf x) * b (fin x)
def ArchimedeanFourierTransform₂ (a : ArchimedeanRowVector K ι → ℂ) (y : ArchimedeanRowVector K ι) : ℂ := ∫ x, a x * Circle.exp (2 * Real.pi * trI (x ⬝ᵥ y)) ∂μI K ι
def Ff (b : (ι → FiniteAdeles₄ K) → ℂ) (y : ι → FiniteAdeles₄ K) : ℂ := ∫ x, b x * finiteAdeleAddChar (x ⬝ᵥ y) ∂μf K ι
def th (Φ : AdelicRowVector K ι → ℂ) (g : GA K ι) : ℂ := ∑' ξ : {ξ : ι → K // ξ ≠ 0}, Φ (act (rv ξ.1) g)
def mv (g : GA K ι) : ℝ := sInf {r | ∃ ξ : ι → K, ξ ≠ 0 ∧ ∃ t ∈ I1 K, Lev 1 (act (rv ξ) (scA t * g)) ∧
  r = ‖inf (act (rv ξ) (scA t * g))‖}
def dd (g : GA K ι) : ℝ := mv (pj g).1
def dd' (g : GA K ι) : ℝ := dd (iT g)
variable (K ι) in
def nd : ℝ := Fintype.card ι * dK K
def E0 (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (g : GA K ι) : ℂ := ∫ τ : ℝ, th Φ (scA (aI τ) * g) * Complex.exp (w * τ)
def Ep (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (g : GA K ι) : ℂ := ∫ τ in Ioi (0 : ℝ), th Φ (scA (aI τ) * g) * Complex.exp (w * τ)
def E0c (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (g : GA K ι) : ℂ := Complex.exp (-w * tG g) *
  (Ep Φ w (pj g).1 + Ep (FT Φ) (nd K ι - w) (iT (pj g).1) + FT Φ 0 / (w - nd K ι) - Φ 0 / w)
instance instCountableUnits : Countable Kˣ := Units.val_injective.countable
instance : Countable (principalIdele₂ K).range :=
  (MonoidHom.rangeRestrict_surjective _).countable
theorem q1_ex : ∃ ν E, SymplecticTransfer.IsQ (principalIdele₂ K).range (I1 K) ν E := by
  have : DiscreteTopology (principalIdele₂ K).range := SymplecticTransfer.disc_of_inter fun C hC =>
    ((finite_principalIdele_mem_compact hC).image (principalIdele₂ K)).subset (by rintro _ ⟨h, γ, rfl⟩; exact ⟨γ, h, rfl⟩)
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := K)
  have hc : IsClosed (I1 K : Set (IdeleGroup₃ K)) := isClosed_eq continuous_ideleNorm₃ continuous_const
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hC) fun u => ?_
  obtain ⟨a, ha⟩ := h u.1 u.2
  exact ⟨⟨principalIdele₂ K a, ideleNorm_principal_eq_one a⟩, ⟨a, rfl⟩, ha⟩
variable (K) in
def ν1 : Measure (I1 K) := (q1_ex (K := K)).choose
variable (K) in
def D1 : Set (I1 K) := (q1_ex (K := K)).choose_spec.choose
theorem q1 : SymplecticTransfer.IsQ (principalIdele₂ K).range (I1 K) (ν1 K) (D1 K) := (q1_ex (K := K)).choose_spec.choose_spec
variable (K) in
def νA : Measure (IdeleGroup₃ K) := ((volume : Measure ℝ).prod (ν1 K)).map fun p => aI p.1 * p.2.1
def splitCentreExponent (ω : Hecke K) : ℂ := ω.exp.choose
theorem hecke_splitCentre_eq_exp (ω : Hecke K) (t : ℝ) : (ω.χ (aI t) : ℂ) = Complex.exp (splitCentreExponent ω * t) := ω.exp.choose_spec t
def hinv (ω : Hecke K) : Hecke K := ⟨ω.χ⁻¹, ω.cont.inv, fun a => by simp [ω.triv]⟩
def dl (ω : Hecke K) : ℂ := if ∀ c ∈ I1 K, ω.χ c = 1 then 1 else 0
def Eis (Φ : AdelicRowVector K ι → ℂ) (ω : Hecke K) (s : ℂ) (g : GA K ι) : ℂ := (ad g : ℂ) ^ s *
  ∫ c in D1 K, (ω.χ c.1 : ℂ) * E0 Φ (nd K ι * s + splitCentreExponent ω) (scA c.1 * g) ∂ν1 K
def E1 (Φ : AdelicRowVector K ι → ℂ) (ω : Hecke K) (s : ℂ) (g : GA K ι) : ℂ := Complex.exp (-splitCentreExponent ω * tG g) *
  ∫ c in D1 K, (ω.χ c.1 : ℂ) * Ep Φ (nd K ι * s + splitCentreExponent ω) (scA c.1 * (pj g).1) ∂ν1 K
def EisensteinContinuation₄ (Φ : AdelicRowVector K ι → ℂ) (ω : Hecke K) (s : ℂ) (g : GA K ι) : ℂ :=
  E1 Φ ω s g + E1 (FT Φ) (hinv ω) (1 - s) (iT g) + Complex.exp (-splitCentreExponent ω * tG g) * dl ω *
    (FT Φ 0 / (nd K ι * (s - 1) + splitCentreExponent ω) - Φ 0 / (nd K ι * s + splitCentreExponent ω))
def fs (Φ : AdelicRowVector K ι → ℂ) (ω : Hecke K) (s : ℂ) (x : AdelicRowVector K ι) : ℂ :=
  ∫ t, Φ (ideleToAdele t • x) * (ω.χ t : ℂ) * (abI t : ℂ) ^ ((Fintype.card ι : ℂ) * s) ∂νA K
end RankinSelbergTheory
end
end
section
open NumberField MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

variable (K m) in
abbrev AdelicMatrix₃ := Matrix (Fin m) (Fin m) (AdeleRingProduct K)
variable (K m) in
abbrev ArchimedeanMatrix := Matrix (Fin m) (Fin m) (ArchimedeanCompletionProduct K)
variable (K m) in
abbrev FiniteAdelicMatrix := Matrix (Fin m) (Fin m) (FiniteAdeles₄ K)
def inc (x : ArchimedeanMatrix K m) : AdelicMatrix₃ K m := fun a c => (x a c, 0)
def finiteMatrixInclusion (y : FiniteAdelicMatrix K m) : AdelicMatrix₃ K m := fun a c => (0, y a c)
def rationalAdelicMatrix (q : Matrix (Fin m) (Fin m) K) : AdelicMatrix₃ K m := fun a c => φK K (q a c)
def EntriesDivisibleBy (N : ℕ) (y : FiniteAdelicMatrix K m) : Prop := ∀ a c, algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * y a c ∈ IntegralFiniteAdeles₃ K
theorem EntriesDivisibleBy.neg {N : ℕ} {y : FiniteAdelicMatrix K m} (h : EntriesDivisibleBy N y) : EntriesDivisibleBy N (-y) := fun a c => by
  simpa [mul_neg] using neg_mem (h a c)
theorem isOpen_finiteAdele_divisibleBy (N : ℕ) : IsOpen {x : FiniteAdeles₄ K | algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * x ∈ IntegralFiniteAdeles₃ K} :=
  isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul continuous_id)

variable (K m) in
abbrev κ := Fin m × Fin m × Module.Free.ChooseBasisIndex ℤ (𝓞 K)
variable (K m) in
def rk : ℕ := Fintype.card (κ K m)
def eκ : κ K m ≃ Fin (rk K m) := Fintype.equivFin _

variable (K m) in
def LLl (N : ℕ) : (Fin (rk K m) → ℝ) →ₗ[ℝ] ArchimedeanMatrix K m where
  toFun s := fun a c => ∑ l, ((N : ℝ) * s (eκ (a, c, l))) • bR K l
  map_add' s t := by
    funext a c
    show ∑ l, ((N : ℝ) * (s + t) (eκ (a, c, l))) • bR K l =
      ∑ l, ((N : ℝ) * s (eκ (a, c, l))) • bR K l + ∑ l, ((N : ℝ) * t (eκ (a, c, l))) • bR K l
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' x s := by
    funext a c
    show ∑ l, ((N : ℝ) * (x • s) (eκ (a, c, l))) • bR K l = x • ∑ l, ((N : ℝ) * s (eκ (a, c, l))) • bR K l
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_left_comm]
variable (K m) in
def LL (N : ℕ) : (Fin (rk K m) → ℝ) →L[ℝ] ArchimedeanMatrix K m := LinearMap.toContinuousLinearMap (LLl K m N)
theorem latticeMap_apply (N : ℕ) (s) (a c : Fin m) : LL K m N s a c = ∑ l, ((N : ℝ) * s (eκ (a, c, l))) • bR K l := rfl

theorem LL_surjective {N : ℕ} (hN : 0 < N) (w : ArchimedeanMatrix K m) : ∃ s, LL K m N s = w := by
  refine ⟨fun i => (bR K).repr (w (eκ.symm i).1 (eκ.symm i).2.1) (eκ.symm i).2.2 / N, ?_⟩
  funext a c
  rw [latticeMap_apply]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  conv_rhs => rw [← (bR K).sum_repr (w a c)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [mul_div_cancel₀ _ hN']

theorem algebraMap_ringOfIntegers_mem_Ohat (a : 𝓞 K) : algebraMap K (FiniteAdeles₄ K) (a : K) ∈ IntegralFiniteAdeles₃ K :=
  mem_integralFiniteAdeles.2 fun v => by rw [ev_alg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one a

def fp (q : Matrix (Fin m) (Fin m) K) : FiniteAdelicMatrix K m := Matrix.of fun a c => (φK K (q a c)).2

theorem latticeMap_integer_eq_rational_sub (N : ℕ) (k : Fin (rk K m) → ℤ) : ∃ q : Matrix (Fin m) (Fin m) K,
    inc (LL K m N fun i => (k i : ℝ)) = rationalAdelicMatrix q - finiteMatrixInclusion (fp q) ∧ EntriesDivisibleBy N (fp q) := by
  let α : Fin m → Fin m → 𝓞 K := fun a c => ∑ l, (k (eκ (a, c, l)) : 𝓞 K) * RingOfIntegers.basis K l
  refine ⟨fun a c => (N : K) * (α a c : K), ?_, fun a c => ?_⟩
  · funext a c
    refine Prod.ext ?_ ?_
    · show LL K m N (fun i => (k i : ℝ)) a c = (φK K ((N : K) * (α a c : K))).1 - 0
      rw [sub_zero, latticeMap_apply]
      show _ = mixedEmbedding K _
      simp only [α, RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, map_sum, map_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [bR, mixedEmbedding.latticeBasis_apply, integralBasis_apply, mul_smul, ← mul_assoc]
      simp [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul, nsmul_eq_mul, zsmul_eq_mul, mul_assoc]
    · simp [inc, rationalAdelicMatrix, finiteMatrixInclusion, fp]
  · by_cases hN : N = 0
    · subst hN; simp [zero_mem]
    · show algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * algebraMap K (FiniteAdeles₄ K) ((N : K) * (α a c : K)) ∈ IntegralFiniteAdeles₃ K
      rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN), one_mul]; exact algebraMap_ringOfIntegers_mem_Ohat _

theorem approx_M (N : ℕ) (y : FiniteAdelicMatrix K m) : ∃ q : Matrix (Fin m) (Fin m) K, EntriesDivisibleBy N (y - fp q) := by
  have : ∀ a c : Fin m, ∃ q : K, algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * (y a c - algebraMap K (FiniteAdeles₄ K) q) ∈ IntegralFiniteAdeles₃ K :=
    fun a c => by
      obtain ⟨q, h⟩ := strongApproximation_finiteAdeles.exists_mem_open (s := {x : FiniteAdeles₄ K | algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * (y a c - x) ∈ IntegralFiniteAdeles₃ K})
        ((isOpen_finiteAdele_divisibleBy N).preimage (continuous_const.sub continuous_id)) ⟨y a c, by show algebraMap K (FiniteAdeles₄ K) ((N : K)⁻¹) * (y a c - y a c) ∈ IntegralFiniteAdeles₃ K; rw [sub_self, mul_zero]; exact zero_mem _⟩
      exact ⟨q, h⟩
  choose q hq using this
  exact ⟨q, fun a c => hq a c⟩

end RankinSelbergTheory.A2
end
end
section
open NumberField MeasureTheory Set Filter Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.A2
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem inc_add (x x' : ArchimedeanMatrix K m) : inc (x + x') = inc x + inc x' := by
  funext a c; exact Prod.ext rfl (by simp [inc])
theorem finiteMatrixInclusion_neg (y : FiniteAdelicMatrix K m) : finiteMatrixInclusion (-y) = -finiteMatrixInclusion y := by
  funext a c; exact Prod.ext (by simp [finiteMatrixInclusion]) rfl
theorem inc_cont : Continuous (inc : ArchimedeanMatrix K m → AdelicMatrix₃ K m) :=
  continuous_pi fun a => continuous_pi fun c => (((continuous_apply c).comp (continuous_apply a))).prodMk continuous_const

theorem periodic_comp_latticeMap {N : ℕ} {F : AdelicMatrix₃ K m → ℂ} (hrat : ∀ q z, F (rationalAdelicMatrix q + z) = F z)
    (hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, F (z + finiteMatrixInclusion y) = F z) : Per fun s => F (inc (LL K m N s)) := fun k s => by
  obtain ⟨q, e, hl⟩ := latticeMap_integer_eq_rational_sub (K := K) (m := m) N k
  have : inc (LL K m N (s + fun i => (k i : ℝ))) = rationalAdelicMatrix q + (inc (LL K m N s) + finiteMatrixInclusion (-fp q)) := by
    rw [map_add, inc_add, e, finiteMatrixInclusion_neg]; abel
  simp only; rw [this, hrat, hfin _ hl.neg]

theorem mean_tr {N : ℕ} (hN : 0 < N) {F : AdelicMatrix₃ K m → ℂ} (hF : Continuous F) (hrat : ∀ q z, F (rationalAdelicMatrix q + z) = F z)
    (hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, F (z + finiteMatrixInclusion y) = F z) (w : AdelicMatrix₃ K m) :
    ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, F (w + inc (LL K m N s)) =
      ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, F (inc (LL K m N s)) := by
  obtain ⟨q, hq⟩ := approx_M N (Matrix.of fun a c => (w a c).2)
  obtain ⟨a', ha'⟩ := LL_surjective (K := K) (m := m) hN (Matrix.of fun a c => (w a c).1 - (φK K (q a c)).1)
  have e : ∀ s, w + inc (LL K m N s) = rationalAdelicMatrix q + (inc (LL K m N (s + a')) +
      finiteMatrixInclusion ((Matrix.of fun a c => (w a c).2) - fp q)) := fun s => by
    funext a c
    refine Prod.ext ?_ ?_
    · show (w a c).1 + LL K m N s a c = (φK K (q a c)).1 + (LL K m N (s + a') a c + 0)
      simp only [map_add, Matrix.add_apply, ha', Matrix.of_apply, add_zero]; abel
    · show (w a c).2 + 0 = (φK K (q a c)).2 + (0 + ((w a c).2 - (φK K (q a c)).2))
      abel
  simp only [e, hrat]
  simp only [hfin _ hq]
  exact shift (G := fun s => F (inc (LL K m N s))) (hF.comp (inc_cont.comp (LL K m N).continuous)) (periodic_comp_latticeMap hrat hfin) a'

theorem integral_cube_latticeMap_eq_zero {N : ℕ} (hN : 0 < N) {F : AdelicMatrix₃ K m → ℂ} (hF : Continuous F) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B)
    (hrat : ∀ q z, F (rationalAdelicMatrix q + z) = F z) (hfin : ∀ y, EntriesDivisibleBy N y → ∀ z, F (z + finiteMatrixInclusion y) = F z)
    {U : Type} [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] {ν : Measure U} {E : Set U}
    (hE : ν E = 1) (ent : U → AdelicMatrix₃ K m) (hent : Continuous ent) (h0 : ∀ z, ∫ u in E, F (ent u + z) ∂ν = 0) :
    ∫ s in Icc (0 : Fin (rk K m) → ℝ) 1, F (inc (LL K m N s)) = 0 := by
  have : IsFiniteMeasure (ν.restrict E) := ⟨by rw [Measure.restrict_apply_univ, hE]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin (rk K m) → ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, vol_Icc]; exact ENNReal.one_lt_top⟩
  have hint : Integrable (Function.uncurry fun (u : U) (s : Fin (rk K m) → ℝ) => F (ent u + inc (LL K m N s)))
      ((ν.restrict E).prod (volume.restrict (Icc 0 1))) := by
    refine (integrable_const B).mono' ?_ (.of_forall fun p => hB _)
    exact (hF.comp ((hent.comp continuous_fst).add (inc_cont.comp ((LL K m N).continuous.comp continuous_snd)))).aestronglyMeasurable
  have h := integral_integral_swap hint
  have h1 : ∀ s : Fin (rk K m) → ℝ, ∫ u in E, F (ent u + inc (LL K m N s)) ∂ν = 0 := fun s => h0 _
  simp only [h1, integral_zero, mean_tr hN hF hrat hfin, integral_const, smul_eq_mul] at h
  simpa [Measure.real, hE] using h

end RankinSelbergTheory.A2
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.C2
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals EisensteinContinuation.L LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK cocompact_field_in_adeles)
variable {F : Type} [Field F] [NumberField F] {χ : AddChar (AdeleRingProduct F) ℂ} {κ : Type} [Fintype κ] [DecidableEq κ]
theorem inv_ap (h : IsNondegenerateAdeleCharacter χ) (x) : χ⁻¹ x = conj (χ x) := by rw [AddChar.inv_apply, h.neg]
theorem ps_inv (h : IsNondegenerateAdeleCharacter χ) : IsNondegenerateAdeleCharacter χ⁻¹ :=
  ⟨(h.cont.comp continuous_neg).congr fun x => (AddChar.inv_apply _ _).symm,
    fun x => by rw [AddChar.inv_apply, h.nrm], fun q => by rw [inv_ap h, h.rat, map_one],
    fun x e => h.nd x fun y => by simpa [inv_ap h] using congrArg conj (e y)⟩
theorem vectorCharacter_inv (h : IsNondegenerateAdeleCharacter χ) (ξ : κ → F) (x) : ch χ⁻¹ ξ x = conj (ch χ ξ x) := inv_ap h _
set_option maxHeartbeats 800000 in
theorem complete (h : IsNondegenerateAdeleCharacter χ) {X : Type} [MeasurableSpace X] (μ : Measure X)
    {p : X → κ → AdeleRingProduct F} (hp : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → AEStronglyMeasurable (fun u => g (p u)) μ)
    {r : X → ℂ} (hr : Integrable r μ) (h0 : ∀ ξ, ∫ u, ch χ ξ (p u) * r u ∂μ = 0)
    {f : (κ → AdeleRingProduct F) → ℂ} (hf : Per f) : ∫ u, f (p u) * r u ∂μ = 0 := by
  have fc := hf.1
  have fp := hf.2
  let L : AddSubgroup (κ → AdeleRingProduct F) :=
    { carrier := {x | ∀ ξ, ch χ ξ x = 1}
      zero_mem' := fun ξ => by simp [ch]
      add_mem' := fun a b ξ => by rw [dualCharacter_add_right, a ξ, b ξ, one_mul]
      neg_mem' := fun {x} a ξ => by simpa [ch] using a (-ξ) }
  have Lr : ∀ x ∈ L, ∃ q : κ → F, x = fun i => φK F (q i) := fun x hx => by
    choose q hq using fun i => h.perp (x := x i) fun a => by
      have := hx (Pi.single i a)
      rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same] at this
    exact ⟨q, funext hq⟩
  have : IsClosed (L : Set (κ → AdeleRingProduct F)) := by
    show IsClosed {x | ∀ ξ, ch χ ξ x = 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_eq (h.continuous_dualCharacter ξ) continuous_const
  let Q := (κ → AdeleRingProduct F) ⧸ L
  have : CompactSpace Q := by
    obtain ⟨C, c1, c3⟩ := cocompact_field_in_adeles (K := F)
    choose r hr using c3
    refine ⟨((isCompact_univ_pi fun _ : κ => c1).image QuotientAddGroup.continuous_mk).of_isClosed_subset
      isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨x + fun i => φK F (r (x i)), fun i _ => hr _, QuotientAddGroup.mk_add_of_mem _ fun ξ => h.dualCharacter_rational _ _⟩
  have lift : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → (∀ (q : κ → F) x, g ((fun i => φK F (q i)) + x) = g x) →
      ∃ G : C(Q, ℂ), ∀ x, G (QuotientAddGroup.mk x) = g x := fun g gc gp =>
    ⟨⟨Quotient.lift g fun a b e => by
      obtain ⟨q, hq⟩ := Lr _ (QuotientAddGroup.leftRel_apply.1 e)
      rw [← gp q a, ← hq]; congr 1; abel, gc.quotient_lift _⟩, fun _ => rfl⟩
  choose e he using fun ξ : κ → F => lift (ch χ ξ) (h.continuous_dualCharacter ξ) fun q x => by rw [dualCharacter_add_right, h.dualCharacter_rational, one_mul]
  obtain ⟨G, hG⟩ := lift f fc fp
  have ext : ∀ a b : C(Q, ℂ), (∀ x, a (QuotientAddGroup.mk x) = b (QuotientAddGroup.mk x)) → a = b := fun a b k =>
    ContinuousMap.ext fun y => by obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y; exact k x
  have em : ∀ a b, e a * e b = e (a + b) := fun a b => ext _ _ fun x => by simp [he, dualCharacter_add_left]
  have es : ∀ a, star (e a) = e (-a) := fun a => ext _ _ fun x => by simp [he, h.dualCharacter_neg]
  let A : StarSubalgebra ℂ C(Q, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range e)
      star_mem' := by
        show Algebra.adjoin ℂ (Set.range e) ≤ star (Algebra.adjoin ℂ (Set.range e))
        refine Algebra.adjoin_le ?_
        rintro - ⟨a, rfl⟩
        exact Algebra.subset_adjoin ⟨-a, (es a).symm⟩ }
  have sp : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range e) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ext _ _ fun x => by simp [he, dualCharacter_zero]⟩ ?_ hx
    rintro - - - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (em a b).symm⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    by_contra! k
    refine hxy (QuotientAddGroup.eq.2 fun ξ => ?_)
    have := k _ ⟨e ξ, Algebra.subset_adjoin ⟨ξ, rfl⟩, rfl⟩
    simp only [he] at this
    have h2 := dualCharacter_add_right (χ := χ) ξ x (-x + y)
    rw [add_neg_cancel_left, ← this] at h2
    exact (mul_left_cancel₀ (h.ne _) (h2.symm.trans (mul_one _).symm))
  have ig : ∀ a : C(Q, ℂ), Integrable (fun u => a (QuotientAddGroup.mk (p u)) * r u) μ := fun a =>
    hr.bdd_mul (hp _ (a.continuous.comp QuotientAddGroup.continuous_mk)) (c := ‖a‖)
      (.of_forall fun _ => a.norm_coe_le_norm _)
  let T : C(Q, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∫ u, a (QuotientAddGroup.mk (p u)) * r u ∂μ
      map_add' := fun a b => by rw [← integral_add (ig _) (ig _)]; simp [add_mul]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; simp [mul_assoc] }
  have Tc : Continuous T := (T.mkContinuous (∫ u, ‖r u‖ ∂μ) fun a =>
    (norm_integral_le_of_norm_le (hr.norm.mul_const ‖a‖) (.of_forall fun u => by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (norm_nonneg _))).trans_eq
        (integral_mul_const _ _)).continuous
  have z : ∀ a ∈ closure (A : Set C(Q, ℂ)), T a = 0 := fun a ha =>
    closure_minimal (t := {a | T a = 0}) (fun a ha => by
      have : a ∈ Submodule.span ℂ (Set.range e) := sp ▸ ha
      exact Submodule.span_le (p := LinearMap.ker T) |>.2 (by
        rintro - ⟨ξ, rfl⟩; simpa [T, he] using h0 ξ) this) (isClosed_eq Tc continuous_const) ha
  simpa [T, hG] using z G (show G ∈ A.topologicalClosure by rw [top]; trivial)
theorem exists_vectorCharacter_ne_one (h : IsNondegenerateAdeleCharacter χ) {ξ : κ → F} (h0 : ξ ≠ 0) : ∃ x, ch χ ξ x ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  by_contra! e
  have := h.nd (φK F (ξ i)) fun y => by
    have := e (Pi.single i y)
    rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      mul_comm] at this
  exact hi ((map_eq_zero_iff _ (φK F).injective).1 this)
theorem hasSum_parseval_of_orthogonal_remainder {X ι : Type} [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] {e : ι → X → ℂ}
    (he : ∀ i, MemLp (e i) 2 μ) (ho : ∀ i j, ∫ x, conj (e i x) * e j x ∂μ = if i = j then 1 else 0) {f g : X → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hc : ∀ r, MemLp r 2 μ → (∀ i, ∫ x, conj (e i x) * r x ∂μ = 0) → ∫ x, conj (g x) * r x ∂μ = 0) :
    HasSum (fun i => (∫ x, conj (e i x) * f x ∂μ) * ∫ x, conj (g x) * e i x ∂μ) (∫ x, conj (g x) * f x ∂μ) := by
  have k0 : ∀ {a : X → ℂ} (ha : MemLp a 2 μ) (b : Lp ℂ 2 μ),
      inner ℂ (ha.toLp a) b = ∫ x, conj (a x) * b x ∂μ := fun ha b => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp] with x h1
    rw [h1]; simp [mul_comm]
  have k : ∀ {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      inner ℂ (ha.toLp a) (hb.toLp b) = ∫ x, conj (a x) * b x ∂μ := fun ha hb => by
    rw [k0]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp] with x h1
    rw [h1]
  have o : Orthonormal ℂ fun i => (he i).toLp (e i) := orthonormal_iff_ite.2 fun i j => by rw [k, ho]
  have s : Summable fun i => inner ℂ ((he i).toLp (e i)) (hf.toLp f) • (he i).toLp (e i) := by
    have := (o.orthogonalFamily.summable_iff_norm_sq_summable fun i => inner ℂ ((he i).toLp (e i)) (hf.toLp f)).2
      (o.inner_products_summable _)
    simpa using this
  obtain ⟨x, hx⟩ := s
  have z := hc (hf.toLp f - x : Lp ℂ 2 μ) (Lp.memLp _) fun i => by
    rw [← k0 (he i), inner_sub_right, sub_eq_zero]
    have := hx.mapL (innerSL ℂ ((he i).toLp (e i)))
    simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 o] at this
    refine ((hasSum_single i fun j hj => ?_).unique this).symm ▸ by simp
    simp [Ne.symm hj]
  rw [← k0 hg, inner_sub_right, sub_eq_zero] at z
  have := hx.mapL (innerSL ℂ (hg.toLp g))
  simp only [innerSL_apply_apply, inner_smul_right, ← z, k] at this
  exact this
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ U : Subgroup H} [Countable Γ]
  [LocallyCompactSpace U] {ν : Measure U} {E : Set U} {p : U → κ → AdeleRingProduct F} {f g : (κ → AdeleRingProduct F) → ℂ}
open Classical in
theorem orth (h : IsNondegenerateAdeleCharacter χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (ξ η : κ → F) :
    ∫ u in E, conj (ch χ ξ (p u)) * ch χ η (p u) ∂ν = if ξ = η then 1 else 0 := by
  have := q.prob
  simp only [← h.dualCharacter_neg, ← dualCharacter_add_left]
  split_ifs with e
  · simp [e, dualCharacter_zero]
  · obtain ⟨x, hx⟩ := exists_vectorCharacter_ne_one h (ξ := -ξ + η) fun k => e (neg_add_eq_zero.1 k)
    obtain ⟨y, rfl⟩ := P.surj x
    exact q.integral_eq_zero (P.inv (h.per _)) hx fun u => by rw [P.add, dualCharacter_add_right, mul_comm]
theorem parseval (h : IsNondegenerateAdeleCharacter χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (hf : Continuous f) (hg : Per g) :
    HasSum (fun ξ => (∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν) * ∫ u in E, conj (ch χ⁻¹ ξ (p u)) * g (p u) ∂ν)
      (∫ u in E, f (p u) * g (p u) ∂ν) := by
  classical
  have := q.prob
  have k : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → MemLp (fun u => g (p u)) 2 (ν.restrict E) := fun g hg =>
    (memLp_two_iff_integrable_sq_norm (hg.comp P.cont).aestronglyMeasurable).2
      (q.integrableOn ((hg.comp P.cont).norm.pow 2))
  have := hasSum_parseval_of_orthogonal_remainder (fun ξ => k _ (h.continuous_dualCharacter ξ)) (fun a b => by convert orth h q P a b) (k f hf)
    (k (fun x => conj (g x)) (Complex.continuous_conj.comp hg.1)) fun r hr h0 => by
      simp only [Complex.conj_conj]
      exact complete h _ (fun g hg => (hg.comp P.cont).aestronglyMeasurable) (hr.integrable one_le_two)
        (fun ξ => by simpa only [h.dualCharacter_neg, Complex.conj_conj] using h0 (-ξ)) hg
  simpa only [vectorCharacter_inv h, Complex.conj_conj, mul_comm] using this
theorem bessel (h : IsNondegenerateAdeleCharacter χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (hf : Continuous f) :
    ∑' ξ, ‖∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν‖ₑ ^ 2 ≤ ∫⁻ u in E, ‖f (p u)‖ₑ ^ 2 ∂ν := by
  classical
  have k : ∀ g : (κ → AdeleRingProduct F) → ℂ, Continuous g → MemLp (fun u => g (p u)) 2 (ν.restrict E) := fun g hg =>
    (memLp_two_iff_integrable_sq_norm (hg.comp P.cont).aestronglyMeasurable).2
      (q.integrableOn ((hg.comp P.cont).norm.pow 2))
  have e2 : ∫⁻ u in E, ‖f (p u)‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ u in E, ‖f (p u)‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal (q.integrableOn (f := fun u => ‖f (p u)‖ ^ 2) ((hf.comp P.cont).norm.pow 2))
      (.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e2]
  refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
  have := Four.bessel (fun ξ => k _ (h.continuous_dualCharacter ξ)) (fun a b => by convert orth h q P a b) (k f hf) s
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
theorem inversion (h : IsNondegenerateAdeleCharacter χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (hf : Per f)
    (hs : Summable fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν) :
    HasSum (fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν) (f 0) := by
  classical
  have := q.prob
  set a : (κ → F) → ℂ := fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν with ha
  have c : Continuous fun x => ∑' ξ, a ξ * ch χ ξ x :=
    continuous_tsum (fun ξ => continuous_const.mul (h.continuous_dualCharacter ξ)) hs.norm fun ξ x => by
      rw [norm_mul, h.norm_dualCharacter, mul_one]
  have cc := fun ξ => Complex.continuous_conj.comp ((h.continuous_dualCharacter ξ).comp P.cont)
  have := inj h q P (f := fun x => f x - ∑' ξ, a ξ * ch χ ξ x)
    ⟨hf.1.sub c, fun r x => by simp only [hf.2, (h.per _).2]⟩ (fun η => by
      simp only [mul_sub]
      refine (integral_sub (q.integrableOn ((cc η).mul (hf.1.comp P.cont)))
        (q.integrableOn ((cc η).mul (c.comp P.cont)))).trans (sub_eq_zero.2 ?_)
      simp only [Pi.mul_apply, Function.comp]
      simp only [← tsum_mul_left]
      have := hasSum_integral_of_summable_integral_norm (μ := ν.restrict E)
        (F := fun ξ u => conj (ch χ η (p u)) * (a ξ * ch χ ξ (p u)))
        (fun ξ => q.integrableOn ((cc η).mul (continuous_const.mul ((h.continuous_dualCharacter ξ).comp P.cont))))
        (by simpa [h.norm_dualCharacter] using hs.norm)
      rw [← this.tsum_eq]
      simp only [mul_left_comm _ (a _), integral_const_mul, orth h q P]
      rw [tsum_eq_single η fun ξ e => by simp [e.symm]]
      simp [ha]) 0
  have e : ∀ ξ : κ → F, ch χ ξ 0 = 1 := fun ξ => by simp [ch]
  simp only [e, mul_one, sub_eq_zero] at this
  exact this ▸ hs.hasSum
variable {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [T2Space H'] [LocallyCompactSpace H']
  [SecondCountableTopology H'] [MeasurableSpace H'] [BorelSpace H'] {Γ' U' : Subgroup H'} [Countable Γ']
  [LocallyCompactSpace U'] {ν' : Measure U'} {E' : Set U'} {p' : U' → κ → AdeleRingProduct F}
theorem periodic_mean_eq (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection Γ U p) (q' : IsQ Γ' U' ν' E') (P' : IsRationalAdditiveSurjection Γ' U' p') (hf : Per f) :
    ∫ u in E, f (p u) ∂ν = ∫ u in E', f (p' u) ∂ν' := by
  have := q.prob
  have := q'.prob
  have a : ∀ x, ∫ u in E, f (p u + x) ∂ν = ∫ u in E, f (p u) ∂ν := fun x => by
    obtain ⟨y, rfl⟩ := P.surj x
    simpa only [P.add] using q.integral_mul_right (f := fun u => f (p u)) (P.inv hf) y
  have a' : ∀ x, ∫ u in E', f (x + p' u) ∂ν' = ∫ u in E', f (p' u) ∂ν' := fun x => by
    obtain ⟨y, rfl⟩ := P'.surj x
    simpa only [P'.add, add_comm] using q'.integral_mul_right (f := fun u => f (p' u)) (P'.inv hf) y
  obtain ⟨C, hC, c⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q
  obtain ⟨C', hC', c'⟩ := ConstantTermBlocks.SymplecticTransfer.IsQ.ae q'
  have cc : Continuous fun z : U × U' => f (p z.1 + p' z.2) :=
    hf.1.comp ((P.cont.comp continuous_fst).add (P'.cont.comp continuous_snd))
  obtain ⟨B, hB⟩ := (hC.prod hC').exists_bound_of_continuousOn cc.continuousOn
  have i : Integrable (Function.uncurry fun u v => f (p u + p' v)) ((ν.restrict E).prod (ν'.restrict E')) := by
    refine Integrable.of_bound cc.aestronglyMeasurable B ?_
    refine (Measure.ae_prod_iff_ae_ae (isClosed_le cc.norm continuous_const).measurableSet).2 ?_
    exact c.mono fun u hu => c'.mono fun v hv => hB (u, v) ⟨hu, hv⟩
  have := integral_integral_swap i
  simpa [a, a'] using this.symm
end RankinSelbergTheory.C2
end
end
