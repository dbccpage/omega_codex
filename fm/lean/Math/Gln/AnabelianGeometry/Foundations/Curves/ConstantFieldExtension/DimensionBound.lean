import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Main

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_add (D E : HDiv k F) : (D + E).deg = D.deg + E.deg :=
  (degHom k F).map_add D E

theorem divisor_deg_single (V : HPlace k F) (b : ℤ) : HDiv.deg (Finsupp.single V b) = b * V.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (zero_mul _)]

theorem one_le_place_deg (hF : IsFunField k F) (V : HPlace k F) : 1 ≤ V.deg := by
  haveI := placeResidueFieldFinite_holds k F hF V
  have h1 : (⟨1, V.1.one_mem⟩ : V.ring) ∉ (V.max).comap V.ring.subtype := by
    intro h1
    change V.1.valuation 1 < 1 at h1
    simp at h1
  haveI : Nontrivial (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    ⟨⟨Submodule.Quotient.mk ⟨1, V.1.one_mem⟩, 0, fun h => h1 ((Submodule.Quotient.mk_eq_zero _).1 h)⟩⟩
  exact Module.finrank_pos

theorem finrank_riemannRochSpace_add_single_le (hF : IsFunField k F) (D : HDiv k F) (V : HPlace k F) :
    ∀ n : ℕ, FiniteDimensional k (LSp (D + Finsupp.single V (n : ℤ))) →
      FiniteDimensional k (LSp D) ∧ (Module.finrank k (LSp (D + Finsupp.single V (n : ℤ))) : ℤ) ≤
        Module.finrank k (LSp D) + n * V.deg
  | 0 => by
    intro h
    have e : D + Finsupp.single V ((0 : ℕ) : ℤ) = D := by simp
    rw [e] at h ⊢
    exact ⟨h, by simp⟩
  | n + 1 => by
    intro h
    have hle : D + Finsupp.single V (n : ℤ) ≤ D + Finsupp.single V ((n + 1 : ℕ) : ℤ) := by
      intro W
      simp only [Finsupp.add_apply]
      rw [Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hfd : FiniteDimensional k (LSp (D + Finsupp.single V (n : ℤ))) :=
      Submodule.finiteDimensional_of_le (riemannRochSpace_mono₄ hle)
    obtain ⟨h0, h1⟩ := finrank_riemannRochSpace_add_single_le hF D V n hfd
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    obtain ⟨-, h2, -⟩ := finrank_riemannRochSpace_add_single_le₂ (D + Finsupp.single V (n : ℤ)) V t ht (one_le_place_deg hF V) hfd
    have he : D + Finsupp.single V (n : ℤ) + Finsupp.single V 1 = D + Finsupp.single V ((n + 1 : ℕ) : ℤ) := by
      rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl
    rw [he] at h2
    refine ⟨h0, ?_⟩
    have h2' : (Module.finrank k (LSp (D + Finsupp.single V ((n + 1 : ℕ) : ℤ))) : ℤ) ≤
        Module.finrank k (LSp (D + Finsupp.single V (n : ℤ))) + V.deg := by exact_mod_cast h2
    push_cast
    linarith

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
