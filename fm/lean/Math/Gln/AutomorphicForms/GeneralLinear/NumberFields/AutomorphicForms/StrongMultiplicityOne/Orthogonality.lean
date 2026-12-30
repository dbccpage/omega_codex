import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Steps
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace TranslateOrthogonality
theorem rightTranslate_apply₃ (y : G k n) (w : AdelicBoundedContinuous k n) (g : G k n) : RightTranslationOperator₂ y w g = w (g * y) := rfl
theorem rightTranslate_rightTranslate_eq (y x : G k n) (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ y (RightTranslationOperator₂ x w) = RightTranslationOperator₂ (y * x) w := by
  ext g; simp only [rightTranslate_apply₃, mul_assoc]
theorem rightTranslate_one_eq_self (w : AdelicBoundedContinuous k n) : RightTranslationOperator₂ 1 w = w := by ext g; simp only [rightTranslate_apply₃, mul_one]
theorem matrixCoeff_one (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) (w : AdelicBoundedContinuous k n) : cf Λ w 1 = Λ w := by rw [cf, rightTranslate_one_eq_self]
theorem cf_rightTranslate (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) (w : AdelicBoundedContinuous k n) (y g : G k n) : cf Λ (RightTranslationOperator₂ y w) g = cf Λ w (g * y) := by rw [cf, cf, rightTranslate_rightTranslate_eq]
theorem rightTranslate_mem_ZZ {w : AdelicBoundedContinuous k n} (h : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (y : G k n) : RightTranslationOperator₂ y w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)) :=
  ⟨⟨fun γ g hγ => by simp only [rightTranslate_apply₃, mul_assoc]; exact h.1.1 γ _ hγ,
    fun i h0 hi g => by simp only [rightTranslate_apply₃, mul_assoc]; exact h.1.2 i h0 hi _⟩,
    fun x g => by simp only [rightTranslate_apply₃, mul_assoc]; exact h.2 x _⟩
theorem fin (hn : 0 < n) : IsFiniteMeasure (mu0 k n) := (GeneralLinearForms.Main.Top.slice_measure_integration k n hn).1
theorem inner_eq_conj_inner (F F' : G k n → ℂ) : ip F F' = conj (ip F' F) := by
  simp only [ip, ← integral_conj, map_mul, Complex.conj_conj, mul_comm]
theorem inner_self_eq_normSq (F : G k n → ℂ) : ip F F = (n2 F : ℂ) := by
  simp only [ip, n2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact integral_ofReal
theorem inner_coe_zero_left (F : G k n → ℂ) : ip (⇑(0 : AdelicBoundedContinuous k n)) F = 0 := by simp [ip]
theorem inner_coe_zero_right (F : G k n → ℂ) : ip F (⇑(0 : AdelicBoundedContinuous k n)) = 0 := by simp [ip]
theorem ip_rightTranslate (hn : 0 < n) {w a : AdelicBoundedContinuous k n} (hw : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (ha : a ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (y : G k n) :
    ip (RightTranslationOperator₂ y w) (RightTranslationOperator₂ y a) = ip w a := by
  have := fin (k := k) hn
  exact (GeneralLinearForms.Main.Top.s_KernelsHeckeCharacters_St_sa2 k n w (star a) hn w.continuous hw.1.1 hw.2 (w.integrable _)
    (fun γ g h => congrArg star (ha.1.1 γ g h)) (fun x g => congrArg star (ha.2 x g))).1 y
theorem ip_rightTranslate_left (hn : 0 < n) {w a : AdelicBoundedContinuous k n} (hw : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (ha : a ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (y : G k n) :
    ip (RightTranslationOperator₂ y w) a = ip w (RightTranslationOperator₂ y⁻¹ a) := by
  rw [← ip_rightTranslate hn hw (rightTranslate_mem_ZZ ha y⁻¹) y, rightTranslate_rightTranslate_eq, mul_inv_cancel, rightTranslate_one_eq_self]
theorem n2_eq_zero (hn : 0 < n) {w : AdelicBoundedContinuous k n} (hw : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (h : n2 w = 0) : w = 0 := by
  have := fin (k := k) hn
  exact (GeneralLinearForms.Main.Top.s_KernelsHeckeCharacters_St_sa2 k n w w hn w.continuous hw.1.1 hw.2 (w.integrable _) hw.1.1 hw.2).2.1 h
theorem eq_zero_of_inner_self_eq_zero (hn : 0 < n) {w : AdelicBoundedContinuous k n} (hw : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (h : ip w w = 0) : w = 0 :=
  n2_eq_zero hn hw (by rw [inner_self_eq_normSq] at h; exact_mod_cast h)
theorem orth_symm (hn : 0 < n) {w a : AdelicBoundedContinuous k n} (hw : w ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n))) (ha : a ∈ (CentralInvariantCuspForms : Set (AdelicBoundedContinuous k n)))
    (h : ∀ y, ip (RightTranslationOperator₂ y w) a = 0) (y : G k n) : ip (RightTranslationOperator₂ y a) w = 0 := by
  rw [ip_rightTranslate_left hn ha hw, inner_eq_conj_inner, h, map_zero]
theorem perp_subset_centralInvariantCuspForms (A : Set (AdelicBoundedContinuous k n)) : perp A ⊆ CentralInvariantCuspForms := fun _ h => h.1
theorem perp_anti {A B : Set (AdelicBoundedContinuous k n)} (h : A ⊆ B) : perp B ⊆ perp A := fun _ hw => ⟨hw.1, fun a ha => hw.2 a (h ha)⟩
theorem perp_union (A B : Set (AdelicBoundedContinuous k n)) : perp (A ∪ B) = perp A ∩ perp B := by
  ext w
  exact ⟨fun h => ⟨perp_anti Set.subset_union_left h, perp_anti Set.subset_union_right h⟩,
    fun h => ⟨h.1.1, fun a ha => ha.elim (h.1.2 a) (h.2.2 a)⟩⟩
theorem rightTranslate_mem_perp {A : Set (AdelicBoundedContinuous k n)} {w : AdelicBoundedContinuous k n} (h : w ∈ perp A) (y : G k n) : RightTranslationOperator₂ y w ∈ perp A :=
  ⟨rightTranslate_mem_ZZ h.1 y, fun a ha x => by rw [rightTranslate_rightTranslate_eq]; exact h.2 a ha _⟩
theorem inner_eq_zero_of_mem_perp {A : Set (AdelicBoundedContinuous k n)} {w a : AdelicBoundedContinuous k n} (h : w ∈ perp A) (ha : a ∈ A) : ip w a = 0 := by
  have := h.2 a ha 1; rwa [rightTranslate_one_eq_self] at this
theorem sub_perp_perp (hn : 0 < n) {A : Set (AdelicBoundedContinuous k n)} (hA : A ⊆ CentralInvariantCuspForms) : A ⊆ perp (perp A) :=
  fun a ha => ⟨hA ha, fun _ hw => orth_symm hn hw.1 (hA ha) (hw.2 a ha)⟩
theorem perp_perp_perp (hn : 0 < n) {A : Set (AdelicBoundedContinuous k n)} (hA : A ⊆ CentralInvariantCuspForms) : perp (perp (perp A)) = perp A :=
  (perp_anti (sub_perp_perp hn hA)).antisymm (sub_perp_perp hn (perp_subset_centralInvariantCuspForms A))
theorem inter_perp (hn : 0 < n) (A : Set (AdelicBoundedContinuous k n)) : A ∩ perp A ⊆ {0} :=
  fun _ h => eq_zero_of_inner_self_eq_zero hn h.2.1 (inner_eq_zero_of_mem_perp h.2 h.1)
theorem isCarrierOfGoodSubmodule_inter {V W : Set (AdelicBoundedContinuous k n)} (hV : IsCarrierOfGoodSubmodule V) (hW : IsCarrierOfGoodSubmodule W) : IsCarrierOfGoodSubmodule (V ∩ W) := by
  obtain ⟨P, hP, rfl⟩ := hV
  obtain ⟨Q, hQ, rfl⟩ := hW
  exact ⟨P ⊓ Q, ⟨hP.1.inter hQ.1, fun w h y => ⟨hP.2.1 w h.1 y, hQ.2.1 w h.2 y⟩,
    fun w h β a b w' e => ⟨hP.2.2 w h.1 β a b w' e, hQ.2.2 w h.2 β a b w' e⟩⟩, rfl⟩
theorem rightTranslate_mem_of_isCarrierOfGoodSubmodule {V : Set (AdelicBoundedContinuous k n)} (hV : IsCarrierOfGoodSubmodule V) {w : AdelicBoundedContinuous k n} (h : w ∈ V) (y : G k n) : RightTranslationOperator₂ y w ∈ V := by
  obtain ⟨P, hP, rfl⟩ := hV
  exact hP.2.1 w h y
theorem reg_ip' (hn : 0 < n) (hr : St_reg k n) (a : G k n → ℂ) (ha : Integrable a (mu0 k n)) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = ip w a := by
  have := fin (k := k) hn
  obtain ⟨Λ, h, e⟩ := hr.1 (G k n) (mu0 k n) (fun x => conj (a x)) id (Complex.conjCLE.toContinuousLinearMap.integrable_comp ha) measurable_id
  exact ⟨Λ, h, fun w => by rw [e, ip]; simp only [id, mul_comm]⟩
theorem exists_regular_functional_eq_inner (hn : 0 < n) (hr : St_reg k n) (a : AdelicBoundedContinuous k n) : ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = ip w a :=
  have := fin (k := k) hn
  reg_ip' hn hr a (a.integrable _)
theorem good_perp (hn : 0 < n) (hr : St_reg k n) (A : Set (AdelicBoundedContinuous k n)) : IsCarrierOfGoodSubmodule (perp A) := by
  choose L hL e using exists_regular_functional_eq_inner hn hr
  have := isCarrierOfGoodSubmodule_inter hr.2.2.2 (hr.2.2.1 (L '' A) (by rintro _ ⟨a, -, rfl⟩; exact hL a))
  convert this using 1
  ext w
  simp only [perp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.forall_mem_image, funext_iff, cf, e, Pi.zero_apply]
theorem exists_kernel_conv_three_ne_zero (F : G k n → ℂ) (g : G k n) (hF : Continuous F) (h : F g ≠ 0) :
    ∃ M α, IsModulus₂ Set.univ M ∧ KernelsHeckeCharacters.Ker M α ∧ cv α (cv α (cv α F)) g ≠ 0 := by
  obtain ⟨U, hU, H⟩ := GeneralLinearForms.Main.Top.s_KernelsHeckeCharacters_St_nz k n F g hF h
  obtain ⟨M, α, a, b, c⟩ := GeneralLinearForms.Main.Top.s_KernelsHeckeCharacters_St_ker k n U hU
  exact ⟨M, α, a, b, H M α b c⟩
end TranslateOrthogonality
open TranslateOrthogonality in
theorem orthogonality_of_regularity (hn : 0 < n) (hr : St_reg k n) : St_perp k n := by
  refine fun A hA => ⟨good_perp hn hr A, sub_perp_perp hn hA, inter_perp hn A, ?_⟩
  rintro ⟨P, hP, rfl⟩ w hw h0
  obtain ⟨g, hg⟩ : ∃ g, w g ≠ 0 := by
    by_contra! h; exact h0 (by ext g; exact h g)
  obtain ⟨M, α, a, b, c⟩ := exists_kernel_conv_three_ne_zero w g w.continuous hg
  obtain ⟨e, he, v, cu, s, i⟩ := GeneralLinearForms.Main.Top.s_ClassicalMaassForms_goodSpaceContainsCuspForm k n P w M α hn hP hw (hA hw).1 (hA hw).2 a b
    fun h => c (by rw [h]; rfl)
  exact ⟨e, he, ⟨cu, (GeneralLinearForms.Proofs₂.WhittakerBasePoint.ev_norm (GeneralLinearForms.Main.Top.adelic_analysis_basis_statement k) M).mono s⟩, ⟨M, a, v.2.2⟩, i⟩

end GeneralLinearForms.MultOne
