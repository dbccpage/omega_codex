import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.NonPrincipalDifference
import Gln.AnabelianGeometry.Foundations.WildCovers.PadicLimit.RiemannRoch
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

open Classical

noncomputable def ReducedDivisorOfSupport (S : Finset (HPlace k F)) : HDiv k F := ∑ P ∈ S, Finsupp.single P 1

theorem reducedDivisorOfSupport_apply (S : Finset (HPlace k F)) (V : HPlace k F) :
    ReducedDivisorOfSupport S V = if V ∈ S then 1 else 0 := by
  unfold ReducedDivisorOfSupport
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single V (fun b _ hb => if_neg hb) (fun h' => absurd h h')]; simp
  · exact Finset.sum_eq_zero fun b hb => if_neg (by rintro rfl; exact h hb)

theorem deg_single_of_isFunField (hF : IsFunField k F) (P : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single P n) = n := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := V.CBaseT_base k F hF
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1 P]; simp

theorem deg_reducedDivisorOfSupport (hF : IsFunField k F) (S : Finset (HPlace k F)) :
    (ReducedDivisorOfSupport S).deg = S.card := by
  change degHom k F (ReducedDivisorOfSupport S) = _
  unfold ReducedDivisorOfSupport
  rw [map_sum]
  change ∑ P ∈ S, HDiv.deg (Finsupp.single P (1 : ℤ)) = _
  simp [deg_single_of_isFunField hF]

theorem exists_inL_not_inL_sub_single (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F g)
    (S : Finset (HPlace k F)) (hS : 2 * g ≤ S.card) :
    ∃ h : F, InL (ReducedDivisorOfSupport S) h ∧ ∀ P ∈ S, ¬ InL (ReducedDivisorOfSupport S - Finsupp.single P 1) h := by
  obtain ⟨-, -, -, hL0, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_algClosed k F hF g hg
  have hK0 := hK 0
  have hKK := hK K
  rw [sub_self] at hKK
  rw [sub_zero, hL0] at hK0
  have hdeg0 : (0 : HDiv k F).deg = 0 := (degHom k F).map_zero
  rw [hdeg0] at hK0
  have hdK : K.deg = 2 * (g : ℤ) - 2 := by rw [hL0] at hKK; omega
  set E := ReducedDivisorOfSupport S
  have hdE : E.deg = S.card := deg_reducedDivisorOfSupport hF S
  have hlE : (Module.finrank k (LSp E) : ℤ) = S.card + 1 - g := by
    have := hK E
    rw [Y.riemannRochSpace_eq_bot_of_deg_neg₃ hF (K - E) (by rw [Y.divisor_deg_sub₁₆]; omega)] at this
    simp at this; omega
  have hlP : ∀ P ∈ S, (Module.finrank k (LSp (E - Finsupp.single P 1)) : ℤ) = S.card - g := by
    intro P _
    have := hK (E - Finsupp.single P 1)
    rw [Y.riemannRochSpace_eq_bot_of_deg_neg₃ hF (K - (E - Finsupp.single P 1)) (by
      rw [Y.divisor_deg_sub₁₆, Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF]; omega)] at this
    rw [Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF] at this
    simp at this; omega
  let p : S → Submodule k (LSp E) := fun P => (LSp (E - Finsupp.single P.1 1)).comap (LSp E).subtype
  have hp : ∀ P, p P ≠ ⊤ := by
    intro P htop
    have hle : LSp E ≤ LSp (E - Finsupp.single P.1 1) := by
      intro f hf
      have : (⟨f, hf⟩ : LSp E) ∈ p P := htop ▸ Submodule.mem_top
      exact this
    have hge : LSp (E - Finsupp.single P.1 1) ≤ LSp E :=
      Y.riemannRochSpace_mono₁₀ (by
        intro V
        have : 0 ≤ (Finsupp.single P.1 (1 : ℤ)) V := by
          rw [Finsupp.single_apply]; split_ifs <;> omega
        simp only [Finsupp.sub_apply]; omega)
    have := le_antisymm hle hge
    have h1 := hlE
    rw [this, hlP P.1 P.2] at h1
    omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x.1, (V.CPMove_mem _ _).1 x.2, fun P hP hin => hx ⟨P, hP⟩ ?_⟩
  exact (V.CPMove_mem _ _).2 hin

end G
end PadicSections
