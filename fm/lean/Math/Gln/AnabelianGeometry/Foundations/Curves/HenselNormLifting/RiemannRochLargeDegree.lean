import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem hDiv_deg_nonneg_of_effective {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : IsFunField k K) (D : HDiv k K) (hD : ∀ V, 0 ≤ D V) : 0 ≤ HDiv.deg D := by
  have hall := (CBaseT_base k K hK).2.2.2.2.2.1
  unfold HDiv.deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => by simp only [hall V, Nat.cast_one, mul_one]; exact hD V

theorem finrank_lSp_eq_zero_of_deg_neg {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (hK : IsFunField k K) (D : HDiv k K) (hD : HDiv.deg D < 0) : Module.finrank k (LSp D) = 0 := by
  obtain ⟨-, hunif, hdiv, -, -, -, -⟩ := CBaseT_base k K hK
  have hbot : LSp D = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    by_contra hf0
    obtain ⟨Df, hDf⟩ := hdiv f hf0
    have hnn := fun V => PadicSections.G.V.add_nonneg_of_inL_of_isDivOf hunif (mem_riemannRochSpace_iff_inL₃.1 hf) hDf V
    have h1 := hDiv_deg_nonneg_of_effective hK (D + Df) (fun V => by simpa using hnn V)
    have h2 : HDiv.deg Df = 0 := PadicSections.K.deg_principal_eq_zero k K hK Df ⟨f, hf0, hDf⟩
    have h3 : HDiv.deg (D + Df) = HDiv.deg D + HDiv.deg Df := map_add (degHom k K) D Df
    omega
  rw [hbot, finrank_bot]

theorem riemannRoch_of_two_genus_sub_one_le_deg (hRR : RiemannRochAlgClosed.{0}) {k K : Type} [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] (hK : IsFunField k K) (g : ℕ) (hg : IsGenus k K g) (D : HDiv k K)
    (hD : 2 * (g : ℤ) - 1 ≤ HDiv.deg D) :
    (Module.finrank k (LSp D) : ℤ) = HDiv.deg D + 1 - g := by
  obtain ⟨K0, hK0⟩ := hRR k K hK g hg
  have h1 := (CBaseT_base k K hK).2.2.2.1
  have e0 := hK0 0
  have eK := hK0 K0
  rw [sub_zero, h1] at e0
  rw [sub_self, h1] at eK
  have hd0 : HDiv.deg (0 : HDiv k K) = 0 := map_zero (degHom k K)
  rw [hd0] at e0
  have hsub : HDiv.deg (K0 - D) = HDiv.deg K0 - HDiv.deg D := map_sub (degHom k K) K0 D
  have hneg := finrank_lSp_eq_zero_of_deg_neg hK (K0 - D) (by omega)
  have e := hK0 D
  rw [hneg] at e
  omega

end G
end PadicSections
