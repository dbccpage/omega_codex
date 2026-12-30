import Mathlib
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.InducedMonomialMatrices
variable {Γ : Type} [Group Γ] (H : Subgroup Γ) (χ : H →* ℂˣ)
def ph (g : Γ) : ℂ := if h : g ∈ H then (χ ⟨g, h⟩ : ℂ) else 0
theorem extendChar_of_mem {g : Γ} (h : g ∈ H) : ph H χ g = χ ⟨g, h⟩ := dif_pos h
theorem ph_eq_zero_of_notMem {g : Γ} (h : g ∉ H) : ph H χ g = 0 := dif_neg h
theorem extendChar_one₃ : ph H χ 1 = 1 := by
  rw [extendChar_of_mem H χ (one_mem _)]
  have : (⟨1, one_mem _⟩ : H) = 1 := rfl
  rw [this, map_one]; rfl
theorem extendChar_mul_of_mem {a : Γ} (b : Γ) (h : a ∈ H) : ph H χ (a * b) = ph H χ a * ph H χ b := by
  by_cases hb : b ∈ H
  · rw [extendChar_of_mem H χ h, extendChar_of_mem H χ hb, extendChar_of_mem H χ (mul_mem h hb)]
    have : (⟨a * b, mul_mem h hb⟩ : H) = ⟨a, h⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; rfl
  · have : a * b ∉ H := fun m => hb (by simpa using mul_mem (inv_mem h) m)
    rw [ph_eq_zero_of_notMem H χ this, ph_eq_zero_of_notMem H χ hb, mul_zero]
def mm (g : Γ) : Matrix (Γ ⧸ H) (Γ ⧸ H) ℂ := fun x y => ph H χ ((x.out)⁻¹ * g * y.out)
theorem mem_iff (g : Γ) (x y : Γ ⧸ H) : (x.out)⁻¹ * g * y.out ∈ H ↔ y = QuotientGroup.mk (g⁻¹ * x.out) := by
  rw [← QuotientGroup.out_eq' y, QuotientGroup.out_eq' y, eq_comm]
  conv_rhs => rw [← QuotientGroup.out_eq' y]
  rw [QuotientGroup.eq]
  simp [mul_assoc]
variable [Finite (Γ ⧸ H)]
theorem monomialMatrix_mul (a b : Γ) : letI := Fintype.ofFinite (Γ ⧸ H); mm H χ a * mm H χ b = mm H χ (a * b) := by
  letI := Fintype.ofFinite (Γ ⧸ H)
  ext x z
  rw [Matrix.mul_apply]
  set y₀ : Γ ⧸ H := QuotientGroup.mk (a⁻¹ * x.out) with hy
  rw [Finset.sum_eq_single y₀]
  · have m : (x.out)⁻¹ * a * y₀.out ∈ H := (mem_iff H a x y₀).2 rfl
    show ph H χ _ * ph H χ _ = ph H χ _
    rw [← extendChar_mul_of_mem H χ _ m]
    congr 1
    group
  · intro y _ ne
    have : (x.out)⁻¹ * a * y.out ∉ H := fun m => ne ((mem_iff H a x y).1 m)
    show ph H χ _ * _ = 0
    rw [ph_eq_zero_of_notMem H χ this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem monomialMatrix_one : letI := Fintype.ofFinite (Γ ⧸ H); mm H χ 1 = 1 := by
  letI := Fintype.ofFinite (Γ ⧸ H)
  ext x y
  by_cases e : x = y
  · subst e
    simp [mm, extendChar_one₃]
  · have : (x.out)⁻¹ * 1 * y.out ∉ H := fun m => e (by
      have := (mem_iff H 1 x y).1 m
      simpa using this.symm)
    rw [Matrix.one_apply_ne e]
    exact ph_eq_zero_of_notMem H χ this
theorem mk_fix {c : Γ} (hc : ∀ x, x⁻¹ * c * x ∈ H) (x : Γ ⧸ H) : (QuotientGroup.mk (c⁻¹ * x.out) : Γ ⧸ H) = x := by
  conv_rhs => rw [← QuotientGroup.out_eq' x]
  rw [QuotientGroup.eq]
  simpa [mul_assoc] using hc x.out
theorem monomialMatrix_offDiag_eq_zero {c : Γ} (hc : ∀ x, x⁻¹ * c * x ∈ H) {x y : Γ ⧸ H} (ne : x ≠ y) : mm H χ c x y = 0 :=
  ph_eq_zero_of_notMem H χ fun m => ne (((mem_iff H c x y).1 m).trans (mk_fix H hc x)).symm
theorem ind_mat : ∃ (n : ℕ) (ρ : Γ →* Matrix (Fin n) (Fin n) ℂ), (∀ g, (ρ g).trace = ∑ᶠ x : Γ ⧸ H, ph H χ ((x.out)⁻¹ * g * x.out)) ∧
    (∀ a b, (∀ x, x⁻¹ * a * x ∈ H) → (∀ x, x⁻¹ * b * x ∈ H) → ρ a * ρ b = ρ b * ρ a) ∧
    ∀ g, (∀ x, ph H χ (x⁻¹ * g * x) = 1) → ρ g = 1 := by
  letI := Fintype.ofFinite (Γ ⧸ H)
  let e := Fintype.equivFin (Γ ⧸ H)
  let r := Matrix.reindexAlgEquiv ℂ ℂ e
  have dg : ∀ c, (∀ x, x⁻¹ * c * x ∈ H) → mm H χ c = Matrix.diagonal fun x => mm H χ c x x := fun c hc => by
    ext x y
    by_cases h : x = y
    · subst h; simp
    · rw [Matrix.diagonal_apply_ne _ h]; exact monomialMatrix_offDiag_eq_zero H χ hc h
  refine ⟨_, { toFun := fun g => r (mm H χ g), map_one' := ?_, map_mul' := fun a b => ?_ }, fun g => ?_, fun a b ha hb => ?_, fun g hg => ?_⟩
  · rw [monomialMatrix_one, map_one]
  · rw [← monomialMatrix_mul, map_mul]
  · show (r (mm H χ g)).trace = _
    rw [finsum_eq_sum_of_fintype]
    show ∑ i, mm H χ g (e.symm i) (e.symm i) = _
    rw [Equiv.sum_comp e.symm (fun x => mm H χ g x x)]
    rfl
  · show r _ * r _ = r _ * r _
    rw [← map_mul, ← map_mul, dg a ha, dg b hb, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  · show r _ = 1
    have hm : ∀ x, x⁻¹ * g * x ∈ H := fun x => by
      by_contra n
      have := hg x
      rw [ph_eq_zero_of_notMem H χ n] at this
      exact zero_ne_one this
    have : mm H χ g = 1 := by
      rw [dg g hm, ← Matrix.diagonal_one]
      congr 1
      funext x
      exact hg x.out
    rw [this, map_one]
theorem sol_of {Γ R : Type} [Group Γ] [Monoid R] (ρ : Γ →* R) (Hs : Subgroup Γ) [Hs.Normal] (s : Group.IsSolvable (Γ ⧸ Hs))
    (c : ∀ a ∈ Hs, ∀ b ∈ Hs, ρ a * ρ b = ρ b * ρ a) : Group.IsSolvable (Γ ⧸ ρ.ker) := by
  let π : Γ →* Γ ⧸ ρ.ker := QuotientGroup.mk' _
  have sπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let B : Subgroup (Γ ⧸ ρ.ker) := Hs.map π
  have nB : B.Normal := Subgroup.Normal.map inferInstance π sπ
  have cB : ∀ a b : B, a * b = b * a := fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ => by
    apply Subtype.ext
    show π x * π y = π y * π x
    rw [← map_mul, ← map_mul]
    refine QuotientGroup.eq.2 ?_
    show ρ ((x * y)⁻¹ * (y * x)) = 1
    have e : ρ (y * x) = ρ (x * y) := by rw [map_mul, map_mul, c x hx y hy]
    rw [map_mul, e, ← map_mul, inv_mul_cancel, map_one]
  have s1 : Group.IsSolvable B := Group.isSolvable_of_comm cB
  have s2 : Group.IsSolvable ((Γ ⧸ ρ.ker) ⧸ B) := by
    refine Group.isSolvable_of_surjective (f := QuotientGroup.map Hs B π fun x hx => ⟨x, hx, rfl⟩) fun a => ?_
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨x, rfl⟩ := sπ b
    exact ⟨(x : Γ ⧸ Hs), rfl⟩
  exact Group.isSolvable_of_ker_le_range B.subtype (QuotientGroup.mk' B) fun a ha => by
    exact ⟨⟨a, (QuotientGroup.eq_one_iff a).1 ha⟩, rfl⟩
end SolubleTowers.InducedMonomialMatrices
