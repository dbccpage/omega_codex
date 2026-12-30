import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.RegularityFromUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.DegreeZeroDivisors

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem derivation_eq_zero_on_constants_of_lift {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    {E : IntermediateField K Ω} (hE : k0 K k Ω ≤ E) {D : Ω → Ω} {δ : C.F → C.F}
    (hL : IsDerivationLiftToFunctions C E D δ) : ∀ c ∈ k0 K k Ω, D c = 0 := by
  intro c hc
  obtain ⟨hchar, hcl, -, -⟩ := hU
  have : IsAlgClosed k := hcl.isAlgClosed
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨c', rfl⟩ := (AlgHom.mem_fieldRange).mp hc
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c' hp.pos
  have hb : (IsScalarTower.toAlgHom K k Ω) z ∈ E := hE ((AlgHom.mem_fieldRange).mpr ⟨z, rfl⟩)
  have hbF : algebraMap Ω C.F ((IsScalarTower.toAlgHom K k Ω) z) ∈ C.FunctionSubfieldOver E :=
    Subfield.subset_closure (Or.inr ⟨_, hb, rfl⟩)
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.pos).symm⟩
  have hc2 : (IsScalarTower.toAlgHom K k Ω) c' ∈ E := hE ((AlgHom.mem_fieldRange).mpr ⟨c', rfl⟩)
  have h1 := hL.2 _ hc2
  rw [← hz, map_pow, map_pow, hm, DerivationKillsBaseField.der_pow hL.1 hbF m, ← hm, CharP.cast_eq_zero, zero_mul,
    zero_mul] at h1
  have h2 : algebraMap Ω C.F (D ((IsScalarTower.toAlgHom K k Ω) (z ^ p))) = 0 := by
    rw [map_pow]; exact h1.symm
  rw [hz] at h2
  exact (map_eq_zero_iff _ (algebraMap Ω C.F).injective).1 h2

theorem liftedDerivation_eq_zero_of_coordinate_eq_zero {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    {E : IntermediateField K Ω} (hE : k0 K k Ω ≤ E) {D : Ω → Ω}
    {δ : C.F → C.F} (hL : IsDerivationLiftToFunctions C E D δ) (ht : δ Δ.t₀ = 0) : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0 := by
  have hk := derivation_eq_zero_on_constants_of_lift hp hU hE hL
  obtain ⟨hchar, -, hac, -⟩ := hU
  have hlin := hC.2.2.2.2.2.1
  have hmemE : ∀ a ∈ E, algebraMap Ω C.F a ∈ C.FunctionSubfieldOver E := fun a ha =>
    Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have hK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver E ∧ δ (algebraMap K C.F c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply K Ω C.F]
    have hc : algebraMap K Ω c ∈ k0 K k Ω :=
      (AlgHom.mem_fieldRange).mpr ⟨algebraMap K k c, AlgHom.commutes _ c⟩
    exact ⟨hmemE _ (hE hc), by rw [hL.2 _ (hE hc), hk _ hc, map_zero]⟩
  have hF₀ : ∀ g ∈ C.F₀, g ∈ C.FunctionSubfieldOver E := fun g hg => Subfield.subset_closure (Or.inl hg)
  have hkill : ∀ g ∈ C.F₀, δ g = 0 := by
    intro g hg
    obtain ⟨Q, hQ0, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hC.1 Δ.t₀ g
    have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
    obtain ⟨P, hP0, -, hPv⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ0 hQv
    exact derivation_eq_zero_of_algebraic_relation p hp C.F₀ hlin (C.FunctionSubfieldOver E) δ hL.1 hK Δ.dr Δ.t₀ g Δ.h₀ hg (hF₀ _ Δ.h₀)
      (hF₀ g hg) ht Δ.h₁ _ P le_rfl hP0 hPv
  have hle : C.FunctionSubfieldOver (k0 K k Ω) ≤ DerivationKernelSubfield (C.FunctionSubfieldOver E) δ hL.1 := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact ⟨hF₀ x hx, hkill x hx⟩
    · exact ⟨hmemE a (hE ha), by rw [hL.2 a (hE ha), hk a ha, map_zero]⟩
  exact fun f hf => (hle hf).2

noncomputable def FormAutomorphismLinearMap {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F)
    (hom : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.sh γ h ∈ Δ.FormsWithBoundedPoles 0) : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0 where
  toFun h := ⟨Δ.sh γ h, hom h h.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp [sh_map_add]
  map_smul' c x := by
    apply Subtype.ext
    simp [CoordinateDerivation₂.sh, smul_mul_assoc]

theorem formAutomorphismLinearMap_apply {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (γ : C.F ≃ₐ[Ω] C.F)
    (hom : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.sh γ h ∈ Δ.FormsWithBoundedPoles 0) (h : Δ.FormsWithBoundedPoles 0) :
    ((FormAutomorphismLinearMap Δ γ hom h : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh γ h := rfl

end PadicSections.G.Mv
