import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.VanishingThreshold
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem isDeg_zero_of_kn {N : B.HDiv ka K} {h : Fam ka K k} (hh : IsInPrincipalCongruenceLevel N h) : IsDeg h 0 :=
  ⟨0, by simp [B.HDiv.deg], fun V t _ => by simpa using valuation_det_eq_one_of_mem_Kx (hh V).1⟩

theorem equivalence_adelic_doubleCoset {N : B.HDiv ka K} (hG : ∀ h, h ∈ AdelicCongruenceSubgroup k N ↔ IsInPrincipalCongruenceLevel N h) :
    Equivalence (fun g g' : Fam ka K k => ∃ γ h, IsInPrincipalCongruenceLevel N h ∧ g' = cst γ * g * h) where
  refl g := ⟨1, 1, (hG 1).1 (Subgroup.one_mem _), by
    rw [show (cst (1 : GL (Fin k) K) : Fam ka K k) = 1 from rfl, one_mul, mul_one]⟩
  symm := by
    rintro g g' ⟨γ, h, hh, rfl⟩
    refine ⟨γ⁻¹, h⁻¹, (hG _).1 (Subgroup.inv_mem _ ((hG h).2 hh)), ?_⟩
    show g = (cst γ)⁻¹ * (cst γ * g * h) * h⁻¹
    group
  trans := by
    rintro g g' g'' ⟨γ, h, hh, rfl⟩ ⟨γ', h', hh', rfl⟩
    refine ⟨γ' * γ, h * h', (hG _).1 (Subgroup.mul_mem _ ((hG h).2 hh) ((hG h').2 hh')), ?_⟩
    show cst γ' * (cst γ * g * h) * h' = (cst γ' * cst γ) * g * (h * h')
    group
end PadicSections.G.FunctionFieldLanglands.B2
