import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections.G.HomMatrixExistence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {l : ℕ} [Fact l.Prime] {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n]

set_option linter.unusedSectionVars false

theorem norm_sum_le_one {α : Type} (s : Finset α) (f : α → ℚ_[l]) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (Padic.nonarchimedean _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem existsUnique_integral_torsionMatrix [Fintype n'] (hMx1 : TorsionMapsHaveIntegralMatrices) (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')
    (hι : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (hι' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hι'r : ∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0) (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') :
    (∃! a, Mx ι ι' u a) ∧ ∀ a, Mx ι ι' u a → ∀ i j, ‖a i j‖ ≤ 1 :=
  hMx1 (ThetaQuotientGroup T) (ThetaQuotientGroup T') l n n' ι ι' (u.comp ι.range.subtype) hι hι' hι'r

theorem isTorsionMatrix_add {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    {a b : Matrix n' n ℚ_[l]} (hu : Mx ι ι' u a) (hw : Mx ι ι' w b) : Mx ι ι' (u + w) (a + b) := by
  intro x
  rw [AddMonoidHom.add_apply, hu x, hw x, Matrix.add_mulVec, map_add]

theorem isTorsionMatrix_zsmul {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    {a : Matrix n' n ℚ_[l]} (hu : Mx ι ι' u a) (m : ℤ) : Mx ι ι' (m • u) ((m : ℚ_[l]) • a) := by
  intro x
  rw [AddMonoidHom.smul_apply, hu x, Matrix.smul_mulVec, Int.cast_smul_eq_zsmul, map_zsmul]

theorem isTorsionMatrix_nsmul {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    {a : Matrix n' n ℚ_[l]} (hu : Mx ι ι' u a) (m : ℕ) : Mx ι ι' (m • u) ((m : ℚ_[l]) • a) := by
  have := isTorsionMatrix_zsmul hu (m : ℤ)
  rw [natCast_zsmul] at this
  simpa using this

theorem isTorsionMatrix_neg {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    {a : Matrix n' n ℚ_[l]} (hu : Mx ι ι' u a) : Mx ι ι' (-u) (-a) := by
  intro x
  rw [AddMonoidHom.neg_apply, hu x, Matrix.neg_mulVec, map_neg]

theorem map_torsion_eq_zero_of_matrix_prime_smul {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T} {ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T'} {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'}
    (hι : ∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (hι' : ∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1)
    (hιr : ∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0)
    {b : Matrix n' n ℚ_[l]} (hb : ∀ i j, ‖b i j‖ ≤ 1) (hu : Mx ι ι' u ((l : ℚ_[l]) • b)) :
    ∀ x : ThetaQuotientGroup T, l • x = 0 → u x = 0 := by
  intro x hx
  obtain ⟨y, rfl⟩ := (hιr x).2 ⟨1, by simpa using hx⟩
  have hly : ∀ i, ‖(l • y) i‖ ≤ 1 := (hι _).1 (by rw [map_nsmul, hx])
  rw [hu y, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  apply (hι' _).2
  intro i
  rw [Matrix.mulVec, dotProduct]
  apply norm_sum_le_one
  intro j _
  rw [norm_mul]
  have h2 : ‖((l : ℚ_[l]) • y) j‖ ≤ 1 := by
    have := hly j
    rwa [Pi.smul_apply, nsmul_eq_mul] at this
  exact mul_le_one₀ (hb i j) (norm_nonneg _) h2

end PadicSections.G.HomMatrixExistence
