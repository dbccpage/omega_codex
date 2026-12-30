import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ClosednessBihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ZeroSetStatement
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.DivisorUnique

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem isBihomogeneousForm_of_bihomogeneous {k : Type} [Field k] (h : MvPolynomial (Fin 3 ⊕ Fin 3) k)
    (hh : JBiHom h) : IsBihomogeneousForm h := by
  obtain ⟨a, b, ha, hb⟩ := hh
  refine ⟨a, b, fun d hd => ⟨?_, ?_⟩⟩
  · have := ha (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Fintype.sum_sum_type]
  · have := hb (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [Fintype.sum_sum_type]

theorem exists_reduced_effective_divisor_netMember {p l n : ℕ} {k F k' F' : Type} [Field k] [Field F] [Algebra k F]
    [Field k'] [Field F'] [Algebra k' F'] {be : HPlace k F ≃ HPlace k' F'}
    {mp : WGa k F n →+ Pic k' F'} {y : F} {Z B₀ : HDiv k F} {g : F} {W : HDiv k F}
    {N : VectorNetData k} {φ : N.X → HPlace k F} (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ)
    (s : Fin 3 → k) (hs : N.Red s) :
    ∃ (D : HDiv k F) (hD : (D, (0 : HDiv k F)) ∈ WGa k F n), E3t n mp y g s = mp ⟨_, hD⟩ ∧
      LinearSystemMember ![(1 : F), y, g] s ≠ 0 ∧ IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s) D ∧
      0 ≤ D + (B₀ + W) ∧ ∀ V, (D + (B₀ + W)) V ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, hF, -, -, -, -, -, -, -, hN⟩ := hI
  have : IsAlgClosed k := hF.1
  obtain ⟨hs0, Dm, hDm, hDmR⟩ := (hN.2.2.2.2.2.2.1 s).1 hs
  have hJ : LinearSystemMember ![(1 : F), y, g] s = E3a y g s := by
    simp [LinearSystemMember, E3a, Fin.sum_univ_three]
  have hne : E3a y g s ≠ 0 := by
    intro h0
    apply hs0
    have hli := (Fintype.linearIndependent_iff.1 hN.2.2.2.1) s (by
      rw [← h0, ← hJ]; simp [LinearSystemMember, Fin.sum_univ_three, Algebra.smul_def])
    funext i; exact hli i
  have hex : ∃ D : HDiv k F, E3a y g s ≠ 0 ∧ IsDivOf k F (E3a y g s) D := ⟨_, hne, hDm⟩
  have hh : (hex.choose, (0 : HDiv k F)) ∈ WGa k F n := ⟨(DegreeZeroDivisors k F).zero_mem, by
    show hex.choose + (n : ℤ) • (0 : HDiv k F) ∈ Prin k F
    rw [smul_zero, add_zero]; exact ⟨_, hex.choose_spec.1, hex.choose_spec.2⟩⟩
  have hE : E3t n mp y g s = mp ⟨(hex.choose, 0), hh⟩ := by
    unfold E3t; rw [dif_pos hex]
  have hDa : hex.choose = Dm - (B₀ + W) :=
    divisorUniqueAlgClosed_holds k F hF.2.2.2 hF.1 _ _ _ hex.choose_spec.2 hDm
  refine ⟨hex.choose, hh, hE, by rw [hJ]; exact hne, by rw [hJ]; exact hex.choose_spec.2,
    by rw [hDa, sub_add_cancel]; exact hDmR.1, by rw [hDa, sub_add_cancel]; exact hDmR.2⟩

end G
end PadicSections

end
