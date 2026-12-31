import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearSystems.GeneralReducedMemberStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem general_reduced_member_of_parts (p : ℕ) (hL : FiniteZerosOnLine) (hP : ExistsCoprimeSection p) (hN : PencilGeneralMemberReduced p) :
    GeneralReducedMember p := by
  classical
  intro k F _ _ _ hS g hg G hG N b Φ hΦ Z
  have hS' := hS
  obtain ⟨hk, -, -, -, hF⟩ := hS
  have := hk
  have : Infinite k := inferInstance
  obtain ⟨-, -, hdiv, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hg0 : 0 ≤ g := by
    have := (hg.1 0).2
    rw [hL0] at this
    simp [HDiv.deg] at this
    omega
  have hNpos : 0 < N := by
    have h1 := (hg.1 G).2
    have h2 : Module.finrank k (LSp G) = N := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [h2] at h1
    omega
  set i0 : Fin N := ⟨0, hNpos⟩
  have hΦ' : Φ * MvPolynomial.X i0 ≠ 0 := mul_ne_zero hΦ (MvPolynomial.X_ne_zero _)
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin N → k, MvPolynomial.eval x0 (Φ * MvPolynomial.X i0) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hΦ' (MvPolynomial.funext fun x => by simpa using hc x)
  rw [map_mul, MvPolynomial.eval_X] at hx0
  have hx0a : MvPolynomial.eval x0 Φ ≠ 0 := left_ne_zero_of_mul hx0
  have hx0b : x0 i0 ≠ 0 := right_ne_zero_of_mul hx0
  set t0 : LSp G := ∑ i, x0 i • b i
  have ht0 : t0 ≠ 0 := by
    intro h0
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) x0 h0 i0
    exact hx0b this
  have hs0 : ((t0 : LSp G) : F) ≠ 0 := by
    intro h; exact ht0 (Subtype.ext h)
  obtain ⟨E0, hE0⟩ := hdiv _ hs0
  obtain ⟨s1, E1, hs1L, hs1, hE1, hdisj, hP1⟩ := hP k F hS' g hg G hG _ E0 t0.2 hs0 hE0
  obtain ⟨T, hT⟩ := hN k F hS' G _ s1 E0 E1 t0.2 hs1L hs0 hs1 hE0 hE1 hdisj hP1 Z
  set t1 : LSp G := ⟨s1, hs1L⟩
  set x1 : Fin N → k := ⇑(b.repr t1)
  have hfin := hL k N Φ x0 x1 hx0a
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (T ∪ hfin.toFinset)
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hc
  obtain ⟨E, hE, hred, hZ⟩ := hT c hc.1
  refine ⟨x0 + c • x1, E, hc.2, ?_, hred, hZ⟩
  have hsum : (∑ i, (x0 + c • x1) i • b i : LSp G) = t0 + c • t1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, x1, b.sum_repr, t0]
  rw [hsum]
  simpa [t1] using hE

end G
end PadicSections
