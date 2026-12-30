import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.VanishingRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.PlaceDifferences

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_place_notMem_riemannRochSpace_sub_lt (hF : IsFunField k F) (E : HDiv k F) (S : Finset (HPlace k F))
    (hE : LSp E ≠ ⊥) : ∃ P : HPlace k F, P ∉ S ∧
      LSp (E - Finsupp.single P 1) < LSp E := by
  classical
  have iB := PadicSections.V.CBaseT_base k F hF
  have : Infinite (HPlace k F) := iB.2.2.2.2.1
  obtain ⟨f, hfE, hf0⟩ := (Submodule.ne_bot_iff _).1 hE
  obtain ⟨Df, hDf⟩ := iB.2.2.1 f hf0
  obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset ((Df + E).support ∪ S)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hP
  refine ⟨P, hP.2, lt_of_le_of_ne ?_ ?_⟩
  · exact Submodule.span_mono fun x hx V s hs =>
      (hx V s hs).trans ((PadicSections.V.valuation_uniformizer_zpow_le_iff₃ V hs _ _).2 (by
        have : (Finsupp.single P (1 : ℤ)) V ≥ 0 := single_place_one_apply_nonneg P V
        simp only [Finsupp.coe_sub, Pi.sub_apply]; omega))
  · intro heq
    have hm : f ∈ LSp (E - Finsupp.single P 1) := heq ▸ hfE
    have h2 := PadicSections.V.le_of_InL iB.2.1 hDf (PadicSections.V.inL_of_mem_LSp₂ hm) P
    have hP1 := hP.1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub,
      Pi.sub_apply, Finsupp.single_eq_same] at h2 hP1
    omega

theorem exists_reduced_divisor_deg_eq_finrank_eq_one (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F (g : ℤ)) :
    ∀ i : ℕ, i ≤ g → ∃ B : HDiv k F, 0 ≤ B ∧ (∀ V, B V = 0 ∨ B V = 1) ∧ B.deg = i ∧
      Module.finrank k (LSp B) = 1 := by
  classical
  have iB := PadicSections.V.CBaseT_base k F hF
  have h1 := iB.2.2.2.2.2.1
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_algClosed k F hF g hg
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨0, le_rfl, fun V => Or.inl rfl, divisor_deg_zero₂, iB.2.2.2.1⟩
  | succ i ih =>
    intro hi
    obtain ⟨B0, hB0, hBr, hBd, hBl⟩ := ih (by omega)
    have hRR0 := hK B0
    rw [hBl, hBd] at hRR0
    have hpos : LSp (K - B0) ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hRR0
      push_cast at hRR0
      omega
    obtain ⟨P, hPS, hlt⟩ := exists_place_notMem_riemannRochSpace_sub_lt hF (K - B0) B0.support hpos
    have := (hg.1 (K - B0)).1
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hP0 : B0 P = 0 := Finsupp.notMem_support_iff.1 hPS
    have hnn : 0 ≤ B0 + Finsupp.single P 1 := fun V => by
      have a := hB0 V
      have b := single_place_one_apply_nonneg P V
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at a b ⊢
      omega
    have hdeg : (B0 + Finsupp.single P 1).deg = ((i + 1 : ℕ) : ℤ) := by
      rw [divisor_deg_add₃, deg_single_one_of_place_deg_one h1, hBd]; push_cast; ring
    have hRR1 := hK (B0 + Finsupp.single P 1)
    rw [hdeg, ← sub_sub] at hRR1
    have := (hg.1 (B0 + Finsupp.single P 1)).1
    have hone : (1 : F) ∈ LSp (B0 + Finsupp.single P 1) := PadicSections.O.one_mem_riemannRochSpace_of_nonneg₄ hnn
    have hge : 1 ≤ Module.finrank k (LSp (B0 + Finsupp.single P 1)) := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := Submodule.finrank_eq_zero.1 h0
      rw [this] at hone
      exact one_ne_zero ((Submodule.mem_bot k).1 hone)
    refine ⟨B0 + Finsupp.single P 1, hnn, fun V => ?_, hdeg, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; right; omega
      · rw [add_zero]; exact hBr V
    · push_cast at hRR0 hRR1
      omega

theorem existsReducedNonspecial_holds : ExistsReducedNonspecial := by
  intro k F _ _ _ _ g hF hg hg1
  obtain ⟨B, hB0, hBr, hBd, hBl⟩ := exists_reduced_divisor_deg_eq_finrank_eq_one hF g hg g le_rfl
  exact ⟨B, hB0, hBr, fun V _ => (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 V, hBd, hBl⟩

end

end G
end PadicSections
