import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace RootMembership₂

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem root_mem (p : ℕ) (hU : IsUniversalDomain p k k Ω) {G : Type} [Group G] [Fintype G] (χ : G →* Ωˣ) (g : G) :
    (((χ g)⁻¹ : Ωˣ) : Ω) ∈ k0 k k Ω := by
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have hpow : (((χ g)⁻¹ : Ωˣ) : Ω) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  have hint : IsIntegral k (((χ g)⁻¹ : Ωˣ) : Ω) :=
    IsIntegral.of_pow Fintype.card_pos (by rw [hpow]; exact isIntegral_one)
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))
  exact (AlgHom.mem_fieldRange).2 ⟨a, by rw [IsScalarTower.coe_toAlgHom']; exact ha⟩

theorem p3 : Statements₄.P3 := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov Δ₁ ht χ
  set F1 := C₁.FunctionSubfieldOver (k0 k k Ω) with hF1
  have hAu : ∀ g, ∀ x ∈ F1, ρ g x ∈ F1 := fun g x hx => (hcov.2.2.2.1 g x).1 hx
  let σ : G → (F1 →* C₁.F) := fun g =>
    { toFun := fun x => ρ g x, map_one' := by simp, map_mul' := by intro a b; simp }
  have hσ : Function.Injective σ := by
    intro g h hgh
    apply hcov.2.2.1
    have hE : Set.EqOn ((ρ g : C₁.F ≃ₐ[Ω] C₁.F) : C₁.F →+* C₁.F) ((ρ h : C₁.F ≃ₐ[Ω] C₁.F) : C₁.F →+* C₁.F)
        ((C₁.F₀ : Set C₁.F) ∪ algebraMap Ω C₁.F '' ((⊤ : IntermediateField k Ω) : Set Ω)) := by
      rintro x (hx | ⟨a, -, rfl⟩)
      · exact DFunLike.congr_fun hgh ⟨x, Subfield.subset_closure (Or.inl hx)⟩
      · simp
    have hall := RingHom.eqOn_field_closure hE
    ext x
    have hx : x ∈ C₁.FunctionSubfieldOver ⊤ := by rw [hC₁.2.2.2.2.1]; trivial
    exact hall hx
  have hli := (linearIndependent_monoidHom F1 C₁.F).comp σ hσ
  let c : G → C₁.F := fun g => algebraMap Ω C₁.F (((χ g)⁻¹ : Ωˣ) : Ω)
  have hc : ∀ g, c g ≠ 0 := fun g => by simp [c]
  obtain ⟨x, hx⟩ : ∃ x : F1, ∑ g, c g * ρ g x ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 := (Fintype.linearIndependent_iff.1 hli) c (by
      funext x
      rw [Finset.sum_apply]
      exact hno x)
    exact hc 1 (h0 1)
  have hcm : ∀ g, c g ∈ F1 := fun g =>
    Subfield.subset_closure (Or.inr ⟨_, root_mem p hU χ g, rfl⟩)
  refine ⟨∑ g, c g * ρ g x, Subfield.sum_mem _ fun g _ => Subfield.mul_mem _ (hcm g) (hAu g x x.2), hx, ?_⟩
  intro h
  rw [map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : (χ h) * (χ (h * g))⁻¹ = (χ g)⁻¹ := by
    rw [map_mul, mul_inv_rev, mul_comm ((χ g)⁻¹), ← mul_assoc, mul_inv_cancel, one_mul]
  rw [map_mul, AlgEquiv.commutes, ← AlgEquiv.mul_apply, ← map_mul ρ]
  simp only [Equiv.coe_mulLeft, c, Algebra.smul_def, ← mul_assoc, ← map_mul, ← Units.val_mul, e]

end RootMembership₂

end PadicSections.G.Mv
