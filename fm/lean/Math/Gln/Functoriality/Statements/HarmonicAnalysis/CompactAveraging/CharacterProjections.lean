import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.HaarProbability
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H)
def Tr (φ : H → ℂ) : Submodule ℂ (H → ℂ) := Submodule.span ℂ ((fun k => rt k φ) '' (C : Set H))
def eI (χ : H → ℂ) (φ : H → ℂ) : H → ℂ := fun g => ∫ κ : C, χ κ * φ (g * κ) ∂hC C
theorem rt_mem_Tr_of_mem (φ : H → ℂ) {k : H} (hk : k ∈ C) : rt k φ ∈ Tr C φ := Submodule.subset_span ⟨k, hk, rfl⟩
theorem eI_mem_Tr_and_map_eq_integral [CompactSpace C] {χ φ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (hφ : Continuous φ)
    (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite C φ) : eI C χ φ ∈ Tr C φ ∧ ∀ (X' : Type) (T : (H → ℂ) →ₗ[ℂ] (X' → ℂ)) x,
      T (eI C χ φ) x = ∫ κ : C, χ κ * T (rt κ φ) x ∂hC C := by
  have : FiniteDimensional ℂ (Tr C φ) := hf
  have := hC_prob C
  have h (X' : Type) := LocalHarmonicAnalysis.Lr.P.avg (X' := X') (hC C) (Tr C φ) (fun κ : C => χ κ • rt (κ : H) φ)
    (fun κ => (Tr C φ).smul_mem _ (rt_mem_Tr_of_mem C φ κ.2))
    (fun x => by
      show Continuous fun y : C => χ y * φ (x * y)
      exact hχ.mul (hφ.comp (continuous_const.mul continuous_subtype_val)))
  have e : eI C χ φ = fun x => ∫ y : C, (χ y • rt (y : H) φ) x ∂hC C := rfl
  refine ⟨e ▸ (h Unit).1, fun X' T x => ?_⟩
  rw [e, (h X').2 T x]
  simp
theorem characterProjection_add [CompactSpace C] {χ φ ψ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (hφ : Continuous φ)
    (hψ : Continuous ψ) : eI C χ (φ + ψ) = eI C χ φ + eI C χ ψ := by
  funext x
  have c (φ : H → ℂ) (hφ : Continuous φ) : Continuous fun κ : C => χ κ * φ (x * κ) :=
    hχ.mul (hφ.comp (continuous_const.mul continuous_subtype_val))
  simp only [eI, Pi.add_apply, mul_add]
  exact integral_add (hC_int C (c φ hφ)) (hC_int C (c ψ hψ))
theorem eI_smul_right (χ φ : H → ℂ) (z : ℂ) : eI C χ (z • φ) = z • eI C χ φ := by
  funext x
  simp only [eI, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z]
  exact integral_const_mul _ _
theorem eX [CompactSpace C] (I : Submodule ℂ (H → ℂ)) (hI : ∀ φ ∈ I, Continuous φ) {χ : H → ℂ}
    (hχ : Continuous fun κ : C => χ κ) : ∃ e : (H → ℂ) →ₗ[ℂ] (H → ℂ), ∀ φ ∈ I, e φ = eI C χ φ := by
  let g : I →ₗ[ℂ] (H → ℂ) :=
    { toFun := fun φ => eI C χ φ
      map_add' := fun φ ψ => characterProjection_add C hχ (hI _ φ.2) (hI _ ψ.2)
      map_smul' := fun z φ => eI_smul_right C χ φ z }
  obtain ⟨e, he⟩ := LinearMap.exists_extend g
  exact ⟨e, fun φ hφ => LinearMap.congr_fun he ⟨φ, hφ⟩⟩
end InducedModule.AveragingAwayFromPlace
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H)
def act (x : H →₀ ℂ) (φ : H → ℂ) : H → ℂ := x.sum fun c a => a • rt c φ
theorem act_apply (x : H →₀ ℂ) (φ : H → ℂ) (g : H) : act x φ g = ∑ c ∈ x.support, x c * φ (g * c) := by
  simp [act, Finsupp.sum, rt]
def KilledByTranslateAnnihilator (f χ : H → ℂ) : Prop := ∀ x : H →₀ ℂ, (∀ c ∈ x.support, c ∈ C) → (∀ c ∈ C, act x (rt c f) = 0) →
  ∀ κ : C, ∑ c ∈ x.support, x c * χ (c⁻¹ * κ) = 0
def IsCharacterProjection (I : Submodule ℂ (H → ℂ)) (f : H → ℂ) (e : (H → ℂ) →ₗ[ℂ] (H → ℂ)) : Prop :=
  (∀ φ ∈ I, e φ ∈ I) ∧ (∀ D : (H → ℂ) →ₗ[ℂ] (H → ℂ), (∀ φ ∈ I, D φ ∈ I ∧ ∀ c ∈ C, D (rt c φ) = rt c (D φ)) →
    ∀ φ ∈ I, e (D φ) = D (e φ)) ∧
  ∀ x : H →₀ ℂ, (∀ c ∈ x.support, c ∈ C) → (∀ c ∈ C, act x (rt c f) = 0) → ∀ φ ∈ I, act x (e φ) = 0
theorem Tr_le (I : Submodule ℂ (H → ℂ)) {φ : H → ℂ} (h : ∀ c ∈ C, rt c φ ∈ I) : Tr C φ ≤ I :=
  Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)
theorem act_eI_eq_zero [CompactSpace C] {f χ φ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (hφ : Continuous φ)
    (hk : KilledByTranslateAnnihilator C f χ) (x : H →₀ ℂ) (hx : ∀ c ∈ x.support, c ∈ C) (hx' : ∀ c ∈ C, act x (rt c f) = 0) :
    act x (eI C χ φ) = 0 := by
  funext g
  rw [act_apply]
  have F (c : H) (hc : c ∈ C) : Continuous fun κ : C => χ (c⁻¹ * κ) * φ (g * κ) :=
    (hχ.comp (continuous_const_mul (⟨c, hc⟩ : C)⁻¹)).mul (hφ.comp (continuous_const.mul continuous_subtype_val))
  have e1 (c : H) (hc : c ∈ C) : eI C χ φ (g * c) = ∫ κ : C, χ (c⁻¹ * κ) * φ (g * κ) ∂hC C := by
    rw [eI, ← hC_left C (fun κ : C => χ (c⁻¹ * κ) * φ (g * κ)) ⟨c, hc⟩]
    congr 1; funext κ
    simp [mul_assoc]
  rw [Finset.sum_congr rfl fun c hc => by rw [e1 c (hx c hc)]]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun c hc => (hC_int C (F c (hx c hc))).const_mul _]
  simp only [← mul_assoc, ← Finset.sum_mul, hk x hx hx', zero_mul, integral_zero, Pi.zero_apply]
theorem eGood [CompactSpace C] (I : Submodule ℂ (H → ℂ)) (hI : ∀ φ ∈ I, Continuous φ ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite C φ ∧ ∀ c ∈ C, rt c φ ∈ I)
    {f χ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (hk : KilledByTranslateAnnihilator C f χ) (e : (H → ℂ) →ₗ[ℂ] (H → ℂ))
    (he : ∀ φ ∈ I, e φ = eI C χ φ) : IsCharacterProjection C I f e := by
  refine ⟨fun φ hφ => ?_, fun D hD φ hφ => ?_, fun x hx hx' φ hφ => ?_⟩
  · rw [he φ hφ]
    exact Tr_le C I (hI φ hφ).2.2 (eI_mem_Tr_and_map_eq_integral C hχ (hI φ hφ).1 (hI φ hφ).2.1).1
  · rw [he _ (hD φ hφ).1, he φ hφ]
    funext x
    rw [(eI_mem_Tr_and_map_eq_integral C hχ (hI φ hφ).1 (hI φ hφ).2.1).2 H D x, eI]
    congr 1; funext κ
    rw [(hD φ hφ).2 κ κ.2]; rfl
  · rw [he φ hφ]
    exact act_eI_eq_zero C hχ (hI φ hφ).1 hk x hx hx'
end InducedModule.AveragingAwayFromPlace
end
end
section
open MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H)
def AveragedForm₂ (s : Finset (H × (H → ℂ))) (a b : H → ℂ) : ℂ :=
  ∫ κ : C, ∑ t ∈ s, conj (a (t.1 * κ)) * b (t.1 * κ) ∂hC C
variable [CompactSpace C] (s : Finset (H × (H → ℂ)))
theorem continuous_sum_conj_mul {a b : H → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun κ : C => ∑ t ∈ s, conj (a (t.1 * κ)) * b (t.1 * κ) :=
  continuous_finsetSum _ fun _ _ =>
    (Complex.continuous_conj.comp (ha.comp (continuous_const.mul continuous_subtype_val))).mul
      (hb.comp (continuous_const.mul continuous_subtype_val))
theorem Bf_add_right₂ {a b b' : H → ℂ} (ha : Continuous a) (hb : Continuous b) (hb' : Continuous b') :
    AveragedForm₂ C s a (b + b') = AveragedForm₂ C s a b + AveragedForm₂ C s a b' := by
  rw [AveragedForm₂, AveragedForm₂, AveragedForm₂, ← integral_add (hC_int C (continuous_sum_conj_mul C s ha hb)) (hC_int C (continuous_sum_conj_mul C s ha hb'))]
  congr 1; funext κ
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem Bf_smul_right₂ (a b : H → ℂ) (z : ℂ) : AveragedForm₂ C s a (z • b) = z * AveragedForm₂ C s a b := by
  rw [AveragedForm₂, AveragedForm₂, ← integral_const_mul]
  congr 1; funext κ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
theorem Bf_zero_right (a : H → ℂ) : AveragedForm₂ C s a 0 = 0 := by
  simpa using Bf_smul_right₂ C s a 0 0
theorem Bf_sum_smul_right {ι : Type} (S : Finset ι) {a : H → ℂ} (ha : Continuous a) (z : ι → ℂ) (b : ι → H → ℂ)
    (hb : ∀ i ∈ S, Continuous (b i)) : AveragedForm₂ C s a (∑ i ∈ S, z i • b i) = ∑ i ∈ S, z i * AveragedForm₂ C s a (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Bf_zero_right C s a
  | insert i S hi ih =>
    have hS : ∀ j ∈ S, Continuous (b j) := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    have hc : Continuous (∑ j ∈ S, z j • b j) := by
      have := continuous_finsetSum S fun j hj => (hS j hj).const_smul (z j)
      convert this using 1; funext g; simp
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Bf_add_right₂ C s ha ((hb i (Finset.mem_insert_self i S)).const_smul _) hc, Bf_smul_right₂, ih hS]
theorem Bf_rt_rt [T2Space H] (a b : H → ℂ) {c : H} (hc : c ∈ C) : AveragedForm₂ C s (rt c a) (rt c b) = AveragedForm₂ C s a b := by
  have := hC_right C (fun κ : C => ∑ t ∈ s, conj (a (t.1 * κ)) * b (t.1 * κ)) ⟨c, hc⟩
  rw [AveragedForm₂, AveragedForm₂, ← this]
  congr 1; funext κ
  simp [rt, mul_assoc]
theorem Bf_conj_symm (a b : H → ℂ) : AveragedForm₂ C s b a = conj (AveragedForm₂ C s a b) := by
  rw [AveragedForm₂, AveragedForm₂, ← integral_conj]
  congr 1; funext κ
  simp [map_sum, mul_comm]
theorem conj_mul_self (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.conj_mul]; push_cast; rfl
theorem int_sq_zero [T2Space H] {y : C → ℂ} (hy : Continuous y) (h : ∫ κ, conj (y κ) * y κ ∂hC C = 0) (κ : C) :
    y κ = 0 := by
  simp only [conj_mul_self] at h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  have := hC_pos C ((continuous_norm.comp hy).pow 2) (fun κ => sq_nonneg _) h κ
  simpa using this
theorem apply_eq_zero_of_Bf_self_eq_zero [T2Space H] {a : H → ℂ} (ha : Continuous a) (h : AveragedForm₂ C s a a = 0) (t) (ht : t ∈ s) : a t.1 = 0 := by
  simp only [AveragedForm₂, conj_mul_self, ← Complex.ofReal_sum] at h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  have hc : Continuous fun κ : C => ∑ t ∈ s, ‖a (t.1 * κ)‖ ^ 2 :=
    continuous_finsetSum _ fun t _ => (continuous_norm.comp (ha.comp (continuous_const.mul continuous_subtype_val))).pow 2
  have := hC_pos C hc (fun κ => by positivity) h 1
  have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by positivity).1 this t ht
  simpa using this
end InducedModule.AveragingAwayFromPlace
end
end
section
open MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H)
theorem rightTranslate_mul₅ (a b : H) (f : H → ℂ) : rt a (rt b f) = rt (a * b) f := by
  funext g; simp [rt, mul_assoc]
theorem Tr_cont {f : H → ℂ} (hf : Continuous f) {v : H → ℂ} (hv : v ∈ Tr C f) : Continuous v := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨k, -, rfl⟩ := hx; exact hf.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a
theorem rightTranslate_mem_translateSpan {f : H → ℂ} {c : H} (hc : c ∈ C) {v : H → ℂ} (hv : v ∈ Tr C f) : rt c v ∈ Tr C f := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨k, hk, rfl⟩ := hx; rw [rightTranslate_mul₅]; exact rt_mem_Tr_of_mem C f (C.mul_mem hc hk)
  | zero => exact (Tr C f).zero_mem
  | add x y _ _ hx hy => exact (Tr C f).add_mem hx hy
  | smul a x _ hx => exact (Tr C f).smul_mem a hx
theorem self_mem_Tr (f : H → ℂ) : f ∈ Tr C f := by
  simpa [rt] using rt_mem_Tr_of_mem C f C.one_mem
theorem act_Tr {f : H → ℂ} (x : H →₀ ℂ) (hx' : ∀ c ∈ C, act x (rt c f) = 0) {v : H → ℂ} (hv : v ∈ Tr C f) :
    act x v = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy => obtain ⟨k, hk, rfl⟩ := hy; exact hx' k hk
  | zero => funext g; simp [act_apply]
  | add y z _ _ hy hz =>
    funext g
    have a := congrFun hy g; have b := congrFun hz g
    simp only [act_apply, Pi.zero_apply] at a b ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, a, b, add_zero]
  | smul a y _ hy =>
    funext g
    have b := congrFun hy g
    simp only [act_apply, Pi.zero_apply] at b ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, ← Finset.mul_sum, b, mul_zero]
variable [CompactSpace C] [T2Space H] (s : Finset (H × (H → ℂ)))
def chi (f v : H → ℂ) : H → ℂ := fun κ => AveragedForm₂ C s (rt κ f) v
variable {f : H → ℂ} (hf : Continuous f) (hs : ∀ t ∈ s, t.2 ∈ Tr C f) (hs' : ∀ w ∈ Tr C f, w = ∑ t ∈ s, w t.1 • t.2)
section
include hf hs hs'
theorem chi_eq {v : H → ℂ} (hv : v ∈ Tr C f) (κ : C) :
    chi C s f v κ = ∑ t ∈ s, v (t.1 * (κ : H)⁻¹) * AveragedForm₂ C s f t.2 := by
  have e := Bf_rt_rt C s (rt κ f) v (C.inv_mem κ.2)
  rw [rightTranslate_mul₅, inv_mul_cancel, show rt (1 : H) f = f from funext fun g => by simp [rt]] at e
  rw [chi, ← e, hs' _ (rightTranslate_mem_translateSpan C (C.inv_mem κ.2) hv)]
  rw [Bf_sum_smul_right C s s hf _ _ fun t ht => Tr_cont C hf (hs t ht)]
  rfl
theorem chi_cont {v : H → ℂ} (hv : v ∈ Tr C f) : Continuous fun κ : C => chi C s f v κ := by
  have hvc := Tr_cont C hf hv
  rw [show (fun κ : C => chi C s f v κ) = fun κ : C => ∑ t ∈ s, v (t.1 * (κ : H)⁻¹) * AveragedForm₂ C s f t.2 from
    funext (chi_eq C s hf hs hs' hv)]
  exact continuous_finsetSum _ fun t _ =>
    (hvc.comp (continuous_const.mul continuous_subtype_val.inv)).mul continuous_const
theorem chi_kill {v : H → ℂ} (hv : v ∈ Tr C f) : KilledByTranslateAnnihilator C f (chi C s f v) := by
  intro x hx hx' κ
  have e (c) (hc : c ∈ x.support) : x c * chi C s f v (c⁻¹ * κ) = x c * AveragedForm₂ C s (rt κ f) (rt c v) := by
    congr 1
    rw [chi, ← Bf_rt_rt C s _ v (hx c hc), rightTranslate_mul₅, mul_inv_cancel_left]
  have hvc := Tr_cont C hf hv
  rw [Finset.sum_congr rfl e, ← Bf_sum_smul_right C s _ (by exact hf.comp (continuous_id.mul continuous_const)) _ _
    (fun c _ => by exact hvc.comp (continuous_id.mul continuous_const))]
  have : ∑ c ∈ x.support, x c • rt c v = act x v := by simp [act, Finsupp.sum]
  rw [this, act_Tr C x hx' hv, Bf_zero_right]
end
theorem chi_add {f v w : H → ℂ} (hf : Continuous f) (hv : Continuous v) (hw : Continuous w) (κ : H) :
    chi C s f (v + w) κ = chi C s f v κ + chi C s f w κ :=
  Bf_add_right₂ C s (by exact hf.comp (continuous_id.mul continuous_const)) hv hw
theorem chi_smul (f v : H → ℂ) (z : ℂ) (κ : H) : chi C s f (z • v) κ = z * chi C s f v κ := Bf_smul_right₂ C s _ _ _
end InducedModule.AveragingAwayFromPlace
end
end
section
open MeasureTheory ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.AveragingAwayFromPlace
open SymplecticTransfer (rt)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H) [CompactSpace C]
theorem eI_add_left {χ χ' φ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (hχ' : Continuous fun κ : C => χ' κ)
    (hφ : Continuous φ) : eI C (χ + χ') φ = eI C χ φ + eI C χ' φ := by
  funext x
  have c (χ : H → ℂ) (hχ : Continuous fun κ : C => χ κ) : Continuous fun κ : C => χ κ * φ (x * κ) :=
    hχ.mul (hφ.comp (continuous_const.mul continuous_subtype_val))
  simp only [eI, Pi.add_apply, add_mul]
  exact integral_add (hC_int C (c χ hχ)) (hC_int C (c χ' hχ'))
theorem eI_smul_left (χ φ : H → ℂ) (z : ℂ) : eI C (z • χ) φ = z • eI C χ φ := by
  funext x
  simp only [eI, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _
variable [T2Space H]
theorem exists_chi {f : H → ℂ} (hf : Continuous f) (hF : AutomorphicRepresentationsGL.IsRightTranslationFinite C f) :
    ∃ χ : H → ℂ, (Continuous fun κ : C => χ κ) ∧ KilledByTranslateAnnihilator C f χ ∧ eI C χ f = f := by
  have : FiniteDimensional ℂ (Tr C f) := hF
  obtain ⟨s, hs, hs'⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.interp (Tr C f)
  have hc := fun v (hv : v ∈ Tr C f) => Tr_cont C hf hv
  let T : Tr C f →ₗ[ℂ] Tr C f :=
    { toFun := fun v => ⟨eI C (chi C s f v) f, (eI_mem_Tr_and_map_eq_integral C (chi_cont C s hf hs hs' v.2) hf hF).1⟩
      map_add' := fun v w => Subtype.ext (by
        show eI C (chi C s f (v.1 + w.1)) f = eI C (chi C s f v) f + eI C (chi C s f w) f
        rw [show chi C s f (v.1 + w.1) = chi C s f v + chi C s f w from
          funext (chi_add C s hf (hc _ v.2) (hc _ w.2))]
        exact eI_add_left C (chi_cont C s hf hs hs' v.2) (chi_cont C s hf hs hs' w.2) hf)
      map_smul' := fun z v => Subtype.ext (by
        show eI C (chi C s f (z • v.1)) f = z • eI C (chi C s f v) f
        rw [show chi C s f (z • v.1) = z • chi C s f v from funext (chi_smul C s f v z)]
        exact eI_smul_left C _ f z) }
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : eI C (chi C s f v) f = 0 := congrArg Subtype.val hv
    let ℓ : Tr C f →ₗ[ℂ] ℂ :=
      { toFun := fun b => AveragedForm₂ C s v b
        map_add' := fun a b => Bf_add_right₂ C s (hc _ v.2) (hc _ a.2) (hc _ b.2)
        map_smul' := fun z b => Bf_smul_right₂ C s _ _ z }
    obtain ⟨ℓ', hℓ⟩ := LinearMap.exists_extend ℓ
    have hℓ' : ∀ b ∈ Tr C f, ℓ' b = AveragedForm₂ C s v b := fun b hb => LinearMap.congr_fun hℓ ⟨b, hb⟩
    let Tm : (H → ℂ) →ₗ[ℂ] (Unit → ℂ) := LinearMap.pi fun _ => ℓ'
    have key := (eI_mem_Tr_and_map_eq_integral C (chi_cont C s hf hs hs' v.2) hf hF).2 Unit Tm ()
    rw [h0] at key
    simp only [Tm, LinearMap.pi_apply, map_zero] at key
    have y_eq : ∀ κ : C, chi C s f v κ * ℓ' (rt κ f) = conj (AveragedForm₂ C s v (rt κ f)) * AveragedForm₂ C s v (rt κ f) :=
      fun κ => by rw [hℓ' _ (rt_mem_Tr_of_mem C f κ.2), chi, Bf_conj_symm]
    simp only [y_eq] at key
    have hy : Continuous fun κ : C => AveragedForm₂ C s v (rt κ f) := by
      convert Complex.continuous_conj.comp (chi_cont C s hf hs hs' v.2) using 1
      funext κ; simp [chi, Bf_conj_symm C s (v : H → ℂ)]
    have hz := int_sq_zero C hy key.symm
    have hker : Tr C f ≤ LinearMap.ker ℓ' := Submodule.span_le.2 (by
      rintro _ ⟨k, hk, rfl⟩
      show ℓ' _ = 0
      rw [hℓ' _ (rt_mem_Tr_of_mem C f hk)]; exact hz ⟨k, hk⟩)
    have hvv : AveragedForm₂ C s v v = 0 := by rw [← hℓ' _ v.2]; exact hker v.2
    have hp := apply_eq_zero_of_Bf_self_eq_zero C s (hc _ v.2) hvv
    apply Subtype.ext
    show (v : H → ℂ) = 0
    rw [hs' _ v.2]
    exact Finset.sum_eq_zero fun t ht => by rw [hp t ht, zero_smul]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨f, self_mem_Tr C f⟩
  exact ⟨chi C s f w, chi_cont C s hf hs hs' w.2, chi_kill C s hf hs hs' w.2, congrArg Subtype.val hw⟩
end InducedModule.AveragingAwayFromPlace
end
end
