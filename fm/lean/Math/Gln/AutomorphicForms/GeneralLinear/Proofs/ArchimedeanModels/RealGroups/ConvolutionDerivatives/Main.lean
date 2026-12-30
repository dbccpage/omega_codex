import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionDerivatives.DistinctPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothDerivativeStability (RealBasisMatrix₂)

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]
variable {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰) (h𝒱 : ∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v)

def fo (F : ι → GL (Fin f.n) 𝕜 → ℂ) (a : List ι) (v : G k f.n → ℂ) : G k f.n → ℂ := a.foldr (fun i w => cJ μ A i (F i) w) v

theorem iteratedConvolution_cons (F : ι → GL (Fin f.n) 𝕜 → ℂ) (b : ι) (a : List ι) (v : G k f.n → ℂ) : fo μ A F (b :: a) v = cJ μ A b (F b) (fo μ A F a v) := rfl

theorem fo_congr_of_eq_on_list {F F' : ι → GL (Fin f.n) 𝕜 → ℂ} (a : List ι) (h : ∀ i ∈ a, F i = F' i) (v : G k f.n → ℂ) : fo μ A F a v = fo μ A F' a v := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    rw [iteratedConvolution_cons, iteratedConvolution_cons, h b (by simp), ih fun i hi => h i (by simp [hi])]

include hCS h𝒱 in
theorem exists_mem_coe_eq_fo_and_norm_le (hint : St_int) {F : ι → GL (Fin f.n) 𝕜 → ℂ} (hF : ∀ i, Cpt (ex0 (F i))) (a : List ι) {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒱) :
    ∃ u ∈ 𝒱, (u : G k f.n → ℂ) = fo μ A F a v ∧ ∀ g, ‖u g‖ ≤ (a.map fun i => cN μ (F i)).prod * ‖v‖ := by
  induction a with
  | nil => exact ⟨v, hv, rfl, fun g => by simpa using v.norm_coe_le_norm g⟩
  | cons b a ih =>
    obtain ⟨u', hu', e', hb'⟩ := ih
    obtain ⟨u, hu, e, -, -⟩ := hint k 𝕜 μ ι A f M 𝒰 𝒱 0 hμ hCS h𝒱 ⟨0, 0, fun v _ B _ => by simp⟩ b (F b) (km μ (hF b)) u' hu'
    refine ⟨u, hu, by rw [e, iteratedConvolution_cons, e'], fun g => ?_⟩
    rw [e, List.map_cons, List.prod_cons, mul_assoc]
    exact norm_groupIntegral_mul_le₂ μ (hF b) fun x => hb' _

include hCS h𝒱 in
theorem lie_fo_eq_fo_update (higi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (htop : SmoothVectorsStableUnderDerivatives) (hint : St_int) {F : ι → GL (Fin f.n) 𝕜 → ℂ} (hF : ∀ i, Cpt (ex0 (F i))) (i : ι) (hi : CKp 1 (F i))
    (p : Fin f.n × Fin f.n × Bool) (a : List ι) (hn : a.Nodup) (hia : i ∈ a) {v : AdelicBoundedContinuous k f.n} (hv : v ∈ 𝒱) :
    lie (jA A i) (RealBasisMatrix₂ 𝕜 p) (fo μ A F a v) = fo μ A (Function.update F i (LF (-RealBasisMatrix₂ 𝕜 p) (F i))) a v := by
  induction a with
  | nil => simp at hia
  | cons b a ih =>
    obtain ⟨u', hu', e', -⟩ := exists_mem_coe_eq_fo_and_norm_le μ A hCS h𝒱 hint hF a hv
    rw [List.nodup_cons] at hn
    by_cases hb : b = i
    · subst hb
      have ec : fo μ A (Function.update F b (LF (-RealBasisMatrix₂ 𝕜 p) (F b))) a v = fo μ A F a v := fo_congr_of_eq_on_list μ A a (fun l hl => by
        rw [Function.update_of_ne]; rintro rfl; exact hn.1 hl) v
      rw [iteratedConvolution_cons, iteratedConvolution_cons, Function.update_self, ec, ← e']
      funext g
      exact fieldSame μ A hCS h𝒱 higi b _ hi hu' g
    · have hia' : i ∈ a := by
        rcases List.mem_cons.1 hia with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨u, -, e, -⟩ := exists_mem_coe_eq_fo_and_norm_le μ A hCS h𝒱 hint hF (b :: a) hv
      rw [iteratedConvolution_cons μ A (Function.update F i (LF (-RealBasisMatrix₂ 𝕜 p) (F i))), Function.update_of_ne hb, ← ih hn.2 hia', ← e, ← e']
      funext g
      exact fieldOther μ A hCS h𝒱 htop hint hb p (hF b) hu' (by rw [e, iteratedConvolution_cons, e']) g

theorem archVectorFieldWord_concat (w : List (ι × Fin f.n × Fin f.n × Bool)) (p : ι × Fin f.n × Fin f.n × Bool) (v : G k f.n → ℂ) :
    archVectorFieldWord A (w ++ [p]) v = archVectorFieldWord A w (lie (jA A p.1) (RealBasisMatrix₂ 𝕜 p.2) v) := by
  unfold archVectorFieldWord
  rw [List.foldr_append]
  rfl

include hCS h𝒱 in
theorem all (higi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (htop : SmoothVectorsStableUnderDerivatives) (hint : St_int) (N : ℕ) : ∀ F : ι → GL (Fin f.n) 𝕜 → ℂ, (∀ i, CKp N (F i)) →
    ∃ C : ℝ, ∀ v ∈ 𝒱, ∀ w : List (ι × Fin f.n × Fin f.n × Bool), w.length ≤ N → ∀ g, ‖archVectorFieldWord A w (complexKernelOperatorProd μ A F v) g‖ ≤ C * ‖v‖ := by
  induction N with
  | zero =>
    intro F hF
    refine ⟨((Finset.univ : Finset ι).toList.map fun i => cN μ (F i)).prod, fun v hv w hw g => ?_⟩
    obtain ⟨u, -, e, hb⟩ := exists_mem_coe_eq_fo_and_norm_le μ A hCS h𝒱 hint (fun i => (hF i).1) (Finset.univ : Finset ι).toList hv
    have : w = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)
    subst this
    show ‖fo μ A F _ v g‖ ≤ _
    rw [← e]; exact hb g
  | succ N ih =>
    intro F hF
    obtain ⟨C0, h0⟩ := ih F fun i => CKp_of_succ (hF i)
    have hup : ∀ p : ι × Fin f.n × Fin f.n × Bool, ∀ i, CKp N (Function.update F p.1 (LF (-RealBasisMatrix₂ 𝕜 p.2) (F p.1)) i) := by
      intro p i
      by_cases h : i = p.1
      · subst h; rw [Function.update_self]; exact CKp_LF_of_succ _ (hF _)
      · rw [Function.update_of_ne h]; exact CKp_of_succ (hF i)
    choose Cp hCp using fun p => ih _ (hup p)
    refine ⟨|C0| + ∑ p, |Cp p|, fun v hv w hw g => ?_⟩
    have hs : 0 ≤ ∑ p, |Cp p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases List.eq_nil_or_concat w with rfl | ⟨w', p, rfl⟩
    · refine (h0 v hv [] (by simp) g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith [le_abs_self C0]
    · have h1 : CKp 1 (F p.1) := ⟨(hF p.1).1, (hF p.1).2.of_le (by norm_cast; omega)⟩
      have e := lie_fo_eq_fo_update μ A hCS h𝒱 higi htop hint (fun i => (hF i).1) p.1 h1 p.2 (Finset.univ : Finset ι).toList (Finset.nodup_toList _) (by simp) hv
      rw [List.concat_eq_append, archVectorFieldWord_concat]
      have e2 : lie (jA A p.1) (RealBasisMatrix₂ 𝕜 p.2) (complexKernelOperatorProd μ A F v) = complexKernelOperatorProd μ A (Function.update F p.1 (LF (-RealBasisMatrix₂ 𝕜 p.2) (F p.1))) v := e
      rw [e2]
      refine (hCp p v hv w' (by simpa using hw) g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have := Finset.single_le_sum (f := fun p => |Cp p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
      linarith [le_abs_self (Cp p), abs_nonneg C0]

theorem main : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → SmoothVectorsStableUnderDerivatives → St_int → KernelOperatorPreservesSmoothVectors := by
  intro higi htop hint k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 N ρ F hμ hCS h𝒱 hF
  obtain ⟨C, hC⟩ := all μ A hCS h𝒱 higi htop hint N F fun i => ⟨(hF i).1, (hF i).2.1⟩
  refine ⟨C, fun v hv => ?_⟩
  obtain ⟨u, hu, e, -⟩ := exists_mem_coe_eq_fo_and_norm_le μ A hCS h𝒱 hint (fun i => (hF i).1) (Finset.univ : Finset ι).toList hv
  exact ⟨u, hu, e, fun w hw g => by rw [e]; exact hC v hv w hw g⟩

end GeneralLinearForms.Proofs₂.ConvolutionDerivatives
