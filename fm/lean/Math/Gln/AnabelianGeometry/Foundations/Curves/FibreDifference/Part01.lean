import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Part01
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

theorem eval_aeval_sumElim_X_one {k : Type} [Field k] (s : Fin 3 → k) (h : MvPolynomial (Fin 3 ⊕ Fin 1) k) :
    MvPolynomial.eval s (MvPolynomial.aeval
      (Sum.elim MvPolynomial.X (fun _ => (1 : MvPolynomial (Fin 3) k))) h) =
      MvPolynomial.eval (Sum.elim s ![1]) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; cases i <;> simp

theorem netMapLocusClosed_of_bihomogeneousCriterion : BihomogeneousCriterion → NetMapLocusClosed := by
  intro hX p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI c hc
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, hF, hF', hT, -, -, -, -, -, hN⟩ := hI
  have : IsAlgClosed k := hF.1
  have : CharP k p := hF.2.1
  have : IsAlgClosed k' := hF'.1
  have : CharP k' p := hF'.2.1
  have hlk : (l : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 h).symm
  obtain ⟨D', hD'0, rfl⟩ := hc
  have hW' : (-((n : ℤ) • D'), D') ∈ WGa k' F' n :=
    ⟨hD'0, by rw [neg_add_cancel]; exact (Prin k' F').zero_mem⟩
  obtain ⟨D, hD, hmp⟩ := hT.1 _ _ hW'
  obtain ⟨T0, -, hT0⟩ := hX p l n k F k' F' hp hp2 hl hlk hn hpn hF.2.2.2 hF'.2.2.2 be mp hT
    ⟨_, hD⟩ (B₀ + W) 0 3 1 ![1, y, g] ![1]
  refine ⟨(MvPolynomial.aeval
    (Sum.elim MvPolynomial.X (fun _ => (1 : MvPolynomial (Fin 3) k)))) '' T0, ?_⟩
  intro s hs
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
  have h1 : LinearSystemMember ![(1 : F)] ![(1 : k)] = 1 := by simp [LinearSystemMember]
  have key := hT0 s ![1] hex.choose 0 hh (WGa k F n).zero_mem
    (by rw [hJ]; exact hne) (by rw [hJ]; exact hex.choose_spec.2)
    (by rw [hDa, sub_add_cancel]; exact hDmR.1)
    (by rw [hDa, sub_add_cancel]; exact hDmR.2)
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact fun V t _ => by simp)
    (by simp) (by simp)
  have hz : mp ⟨((0 : HDiv k F), (0 : HDiv k F)), (WGa k F n).zero_mem⟩ = 0 := map_zero mp
  rw [hz, sub_zero, hmp] at key
  rw [hE, Set.forall_mem_image]
  simp only [eval_aeval_sumElim_X_one]
  exact key

end G
end PadicSections

end
