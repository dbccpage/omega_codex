import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G.SpecializationSumProduct

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section Aux

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem to_mul {s : Sp Ω} {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨mul_mem ha ha', by rw [← map_mul]; rfl⟩

theorem to_add {s : Sp Ω} {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨add_mem ha ha', by rw [← map_add]; rfl⟩

section Rg

variable {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) {L0 : IntermediateField K Ω} {x : S.X}

theorem regular_add₂ {φ φ' : Ω} (h1 : S.IsRegularAtPoint L0 x φ) (h2 : S.IsRegularAtPoint L0 x φ') : S.IsRegularAtPoint L0 x (φ + φ') := by
  intro s V₁ V₂ τ₁ τ₂ a b c d e f
  rw [add_div]
  exact add_mem (h1 s V₁ V₂ τ₁ τ₂ a b c d e f) (h2 s V₁ V₂ τ₁ τ₂ a b c d e f)

theorem regular_zero₂ : S.IsRegularAtPoint L0 x 0 := by
  intro s V₁ V₂ τ₁ τ₂ a b c d e f
  rw [zero_div]
  exact zero_mem _

theorem regular_smul₂ {c φ : Ω} (hc : c ∈ L0) (h1 : S.IsRegularAtPoint L0 x φ) : S.IsRegularAtPoint L0 x (c * φ) := by
  intro s V₁ V₂ τ₁ τ₂ a b c' d e f
  rw [mul_div_assoc]
  obtain ⟨hcw, -⟩ := a c hc
  exact mul_mem hcw (h1 s V₁ V₂ τ₁ τ₂ a b c' d e f)

theorem regular_sum₂ {ι : Type} (t : Finset ι) (φ : ι → Ω) :
    (∀ i ∈ t, S.IsRegularAtPoint L0 x (φ i)) → S.IsRegularAtPoint L0 x (∑ i ∈ t, φ i) := by
  classical
  refine Finset.induction_on t (fun _ => ?_) (fun a t ha ih h => ?_)
  · rw [Finset.sum_empty]; exact regular_zero₂ S
  · rw [Finset.sum_insert ha]
    exact regular_add₂ S (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Rg

section Ld

variable {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) {L0 : IntermediateField K Ω} {s : Sp Ω}

theorem leadingTerm_mul₂ (hvm : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f * g) = C.vl S.P₂ f * C.vl S.P₂ g)
    {n n' : ℕ} {φ φ' : Ω} {f f' : C.F} (h1 : S.IsLeadingCoefficient L0 s (n : ℤ) φ f) (h2 : S.IsLeadingCoefficient L0 s (n' : ℤ) φ' f') :
    S.IsLeadingCoefficient L0 s ((n + n' : ℕ) : ℤ) (φ * φ') (f * f') := by
  obtain ⟨hf, h1⟩ := h1
  obtain ⟨hf', h2⟩ := h2
  refine ⟨mul_mem hf hf', ?_⟩
  rw [hvm f hf f' hf']
  have := to_mul h1 h2
  rw [div_mul_div_comm, zpow_natCast, zpow_natCast, ← pow_add] at this
  rw [zpow_natCast]
  exact this

theorem leadingTerm_add (hva : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f + g) = C.vl S.P₂ f + C.vl S.P₂ g)
    {j : ℤ} {φ φ' : Ω} {f f' : C.F} (h1 : S.IsLeadingCoefficient L0 s j φ f) (h2 : S.IsLeadingCoefficient L0 s j φ' f') :
    S.IsLeadingCoefficient L0 s j (φ + φ') (f + f') :=
  ⟨add_mem h1.1 h2.1, by rw [hva _ h1.1 _ h2.1, add_div]; exact to_add h1.2 h2.2⟩

theorem leadingTerm_smul (hvm : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f * g) = C.vl S.P₂ f * C.vl S.P₂ g)
    (hvc : ∀ c ∈ L0, C.vl S.P₂ (algebraMap Ω C.F c) = c) {j : ℤ} {c φ : Ω} {f : C.F} (hc : c ∈ L0)
    (hs : s.SpecializesTo₂ c c) (h1 : S.IsLeadingCoefficient L0 s j φ f) : S.IsLeadingCoefficient L0 s j (c * φ) (algebraMap Ω C.F c * f) := by
  have hcF : algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L0 := Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  refine ⟨mul_mem hcF h1.1, ?_⟩
  rw [hvm _ hcF _ h1.1, hvc c hc, mul_div_assoc]
  exact to_mul hs h1.2

theorem leadingTerm_zero₃ (hva : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f + g) = C.vl S.P₂ f + C.vl S.P₂ g)
    {j : ℤ} : S.IsLeadingCoefficient L0 s j 0 0 := by
  refine ⟨zero_mem _, ?_⟩
  have h0 := hva 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h0
  have hz : C.vl S.P₂ 0 = 0 := by linear_combination -h0
  rw [zero_div, hz]
  exact ⟨zero_mem _, map_zero _⟩

theorem leadingTerm_one₂ (hvc : ∀ c ∈ L0, C.vl S.P₂ (algebraMap Ω C.F c) = c) : S.IsLeadingCoefficient L0 s ((0 : ℕ) : ℤ) 1 1 := by
  refine ⟨one_mem _, ?_⟩
  rw [Nat.cast_zero, zpow_zero, div_one, ← map_one (algebraMap Ω C.F), hvc 1 (one_mem _)]
  exact ⟨one_mem _, map_one _⟩

theorem leadingTerm_sum₂ (hva : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f + g) = C.vl S.P₂ f + C.vl S.P₂ g)
    {ι : Type} {j : ℤ} (t : Finset ι) (φ : ι → Ω) (f : ι → C.F) :
    (∀ i ∈ t, S.IsLeadingCoefficient L0 s j (φ i) (f i)) → S.IsLeadingCoefficient L0 s j (∑ i ∈ t, φ i) (∑ i ∈ t, f i) := by
  classical
  refine Finset.induction_on t (fun _ => ?_) (fun a t ha ih h => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty]; exact leadingTerm_zero₃ S hva
  · rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact leadingTerm_add S hva (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leadingTerm_prod (hvm : ∀ f ∈ C.FunctionSubfieldOver L0, ∀ g ∈ C.FunctionSubfieldOver L0, C.vl S.P₂ (f * g) = C.vl S.P₂ f * C.vl S.P₂ g)
    (hvc : ∀ c ∈ L0, C.vl S.P₂ (algebraMap Ω C.F c) = c) :
    ∀ (n : ℕ) (u : Fin n → Ω) (w : Fin n → C.F), (∀ l, S.IsLeadingCoefficient L0 s ((1 : ℕ) : ℤ) (u l) (w l)) →
      S.IsLeadingCoefficient L0 s (n : ℤ) (∏ l, u l) (∏ l, w l) := by
  intro n
  induction n with
  | zero => intro u w _; rw [Fin.prod_univ_zero, Fin.prod_univ_zero]; exact leadingTerm_one₂ S hvc
  | succ n ih =>
    intro u w h
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have := leadingTerm_mul₂ S hvm (h 0) (ih (fun l => u l.succ) (fun l => w l.succ) (fun l => h l.succ))
    convert this using 2
    omega

end Ld

end Aux

end PadicSections.G.SpecializationSumProduct
