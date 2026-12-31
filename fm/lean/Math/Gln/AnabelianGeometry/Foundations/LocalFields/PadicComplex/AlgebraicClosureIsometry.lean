import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.Lemmas
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

abbrev padicAlgClToCompletion (l : ℕ) [Fact l.Prime] : PadicAlgCl l →ₐ[ℚ_[l]] ℂ_[l] :=
  IsScalarTower.toAlgHom ℚ_[l] (PadicAlgCl l) ℂ_[l]

theorem padicAlgClToCompletion_apply {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) :
    padicAlgClToCompletion l y = algebraMap (PadicAlgCl l) ℂ_[l] y := rfl

theorem padicAlgClToCompletion_inj (l : ℕ) [Fact l.Prime] : Function.Injective (padicAlgClToCompletion l) :=
  (algebraMap (PadicAlgCl l) ℂ_[l]).injective

theorem G0_C_range {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (hx : IsIntegral ℚ_[l] x) :
    ∃ y : PadicAlgCl l, algebraMap (PadicAlgCl l) ℂ_[l] y = x := by
  have hi : IsIntegral (PadicAlgCl l) x := hx.tower_top
  have h : (minpoly (PadicAlgCl l) x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hi)
  have hm : (minpoly (PadicAlgCl l) x).leadingCoeff = 1 := minpoly.monic hi
  have : aeval x (minpoly (PadicAlgCl l) x) = 0 := minpoly.aeval _ x
  rw [eq_X_add_C_of_degree_eq_one h, hm, C_1, one_mul, aeval_add, aeval_X, aeval_C,
    add_eq_zero_iff_eq_neg] at this
  exact ⟨-(minpoly (PadicAlgCl l) x).coeff 0, by rw [map_neg]; exact this.symm⟩

theorem padicAlgCl_norm_eq_spectralValue {l : ℕ} [Fact l.Prime] (y : PadicAlgCl l) :
    ‖y‖ = spectralValue (minpoly ℚ_[l] y) := by
  rw [← PadicAlgCl.spectralNorm_eq]; rfl

theorem G0_C_norm {l : ℕ} [Fact l.Prime] (x : ℂ_[l]) (hx : IsIntegral ℚ_[l] x) :
    ‖x‖ = spectralValue (minpoly ℚ_[l] x) := by
  obtain ⟨y, rfl⟩ := G0_C_range x hx
  have e1 := minpoly.algHom_eq (padicAlgClToCompletion l) (padicAlgClToCompletion_inj l) y
  rw [padicAlgClToCompletion_apply] at e1
  rw [e1, ← padicAlgCl_norm_eq_spectralValue]
  exact PadicComplex.norm_extends l y

theorem padicAlgCl_norm_algHom {l : ℕ} [Fact l.Prime] (ψ : PadicAlgCl l →ₐ[ℚ_[l]] PadicAlgCl l)
    (y : PadicAlgCl l) : ‖ψ y‖ = ‖y‖ := by
  rw [padicAlgCl_norm_eq_spectralValue, padicAlgCl_norm_eq_spectralValue, minpoly.algHom_eq ψ ψ.injective]

end PadicSections.G.SectionDatumSenTheory
