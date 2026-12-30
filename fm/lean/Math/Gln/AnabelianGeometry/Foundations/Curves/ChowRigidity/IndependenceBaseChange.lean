import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReducedBasis
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.ReductionCommutes
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.IntegralBasis

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RestrictedSpecialization {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Sp Ω)
    (E : IntermediateField K Ω) (hE : ∀ a ∈ E, ∀ ha : a ∈ s.w, (s.ρ ⟨a, ha⟩ : Ω) ∈ E) : Sp E where
  w := s.w.comap (algebraMap E Ω)
  ρ := { toFun := fun a => ⟨s.ρ ⟨(a : E), a.2⟩, hE _ (a : E).2 a.2⟩
         map_one' := Subtype.ext (by exact map_one s.ρ)
         map_mul' := fun a b => Subtype.ext (by
           show s.ρ ⟨_, _⟩ = s.ρ ⟨_, _⟩ * s.ρ ⟨_, _⟩
           rw [← map_mul]; rfl)
         map_zero' := Subtype.ext (by
           show s.ρ ⟨_, _⟩ = 0
           rw [← map_zero s.ρ]; rfl)
         map_add' := fun a b => Subtype.ext (by
           show s.ρ ⟨_, _⟩ = s.ρ ⟨_, _⟩ + s.ρ ⟨_, _⟩
           rw [← map_add]; rfl) }
  loc := ⟨fun a ha => by
    have h0 : ((⟨s.ρ ⟨(a : E), a.2⟩, hE _ (a : E).2 a.2⟩ : E)) ≠ 0 := ha.ne_zero
    have h1 : s.ρ ⟨((a : E) : Ω), a.2⟩ ≠ 0 := fun h => h0 (Subtype.ext h)
    have hu : IsUnit (s.ρ ⟨((a : E) : Ω), a.2⟩) := isUnit_iff_ne_zero.2 h1
    have hwu := s.loc.map_nonunit _ hu
    have ha0 : ((a : E) : Ω) ≠ 0 := by
      intro h; apply h1
      have : (⟨((a : E) : Ω), a.2⟩ : s.w) = 0 := Subtype.ext h
      rw [this, map_zero]
    have hai : ((a : E) : Ω)⁻¹ ∈ s.w := by
      obtain ⟨v, hv⟩ := hwu
      have h2 : (((v⁻¹ : s.wˣ) : s.w) : Ω) * ((a : E) : Ω) = 1 := by
        have := congrArg Subtype.val v.inv_mul
        rw [hv] at this
        exact this
      have e : (((v⁻¹ : s.wˣ) : s.w) : Ω) = ((a : E) : Ω)⁻¹ := eq_inv_of_mul_eq_one_left h2
      rw [← e]; exact ((v⁻¹ : s.wˣ) : s.w).2
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : E)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ((a : E)⁻¹ : E).1 ∈ s.w
      rw [IntermediateField.coe_inv]; exact hai
    · show ((a : E) * (a : E)⁻¹ : E) = 1
      rw [mul_inv_cancel₀ (fun h => ha0 (by rw [h]; rfl))]⟩

theorem coe_residueExtendedByZero_restricted {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Sp Ω)
    (E : IntermediateField K Ω) (hE : ∀ a ∈ E, ∀ ha : a ∈ s.w, (s.ρ ⟨a, ha⟩ : Ω) ∈ E)
    (a : E) (ha : (a : Ω) ∈ s.w) :
    ((ResidueExtendedByZero (RestrictedSpecialization s E hE) a : E) : Ω) = s.ρ ⟨a, ha⟩ := by
  rw [residueExtendedByZero_of _ (show a ∈ (RestrictedSpecialization s E hE).w from ha)]
  rfl

theorem linearIndependent_coe_of_linearIndependent {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    {κ : Type} [Fintype κ] {d : ℕ} (r : Fin d → κ → L) (hr : LinearIndependent L r) :
    LinearIndependent Ω (fun j α => (r j α : Ω)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨π₀, hπ₀⟩ := exists_linearMap_apply_one_eq_one L
  set π : Ω →ₗ[L] L := π₀.comp ((c j₀)⁻¹ • LinearMap.id)
  have hπ : ∀ x : Ω, π x = π₀ ((c j₀)⁻¹ * x) := fun x => rfl
  have hπj : π (c j₀) = 1 := by rw [hπ, inv_mul_cancel₀ hj₀, hπ₀]
  have hrel : ∑ j, π (c j) • r j = 0 := by
    funext α
    have hα := congrFun hc α
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα ⊢
    have : π (∑ j, c j * (r j α : Ω)) = 0 := by rw [hα, map_zero]
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : c j * (r j α : Ω) = r j α • c j := by rw [Algebra.smul_def]; exact mul_comm _ _
    rw [e, LinearMap.map_smul, smul_eq_mul, mul_comm]
  have := (Fintype.linearIndependent_iff.1 hr) _ hrel j₀
  rw [hπj] at this
  exact one_ne_zero this

end PadicSections.G.Mv
