import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetClosedness
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Bihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.ClosednessBihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrime

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem exists_reduced_effective_divisor_sub_single {p l n : ℕ} {k F k' F' : Type} [Field k] [Field F] [Algebra k F]
    [Field k'] [Field F'] [Algebra k' F'] {be : HPlace k F ≃ HPlace k' F'}
    {mp : WGa k F n →+ Pic k' F'} {y : F} {Z B₀ : HDiv k F} {g : F} {W : HDiv k F}
    {N : VectorNetData k} {φ : N.X → HPlace k F} (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ)
    (x : N.X) (s : Fin 3 → k) (hs : N.RedX x s) :
    ∃ (D : HDiv k F) (hD : (D, (0 : HDiv k F)) ∈ WGa k F n), E3t n mp y g s = mp ⟨_, hD⟩ ∧
      LinearSystemMember ![(1 : F), y, g] s ≠ 0 ∧ IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s) D ∧
      0 ≤ D + (B₀ + W - (Finsupp.single (φ x) 1 : HDiv k F)) ∧
      ∀ V, (D + (B₀ + W - (Finsupp.single (φ x) 1 : HDiv k F))) V ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, hF, -, -, -, -, -, -, -, hN⟩ := hI
  have : IsAlgClosed k := hF.1
  obtain ⟨hs0, Dm, hDm, -, hDmR⟩ := (hN.2.2.2.2.2.2.2.1 x s).1 hs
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
  have e : Dm - (B₀ + W) + (B₀ + W - (Finsupp.single (φ x) 1 : HDiv k F)) = Dm - (Finsupp.single (φ x) 1 : HDiv k F) := by
    abel
  refine ⟨hex.choose, hh, hE, by rw [hJ]; exact hne, by rw [hJ]; exact hex.choose_spec.2,
    by rw [hDa, e]; exact hDmR.1, by rw [hDa, e]; exact hDmR.2⟩

theorem netPairLocus_closed_on_product (hX : BihomogeneousCriterion) {p l n : ℕ} {k F k' F' : Type} [Field k] [Field F]
    [Algebra k F] [Field k'] [Field F'] [Algebra k' F'] {be : HPlace k F ≃ HPlace k' F'}
    {mp : WGa k F n →+ Pic k' F'} {y : F} {Z B₀ : HDiv k F} {g : F} {W : HDiv k F}
    {N : VectorNetData k} {φ : N.X → HPlace k F} (hI : NetTransferHypotheses p l n be mp y Z B₀ g W N φ)
    (c : Pic k' F') (hc : c ∈ DegreeZeroClasses₂ k' F') (Ga Gb : HDiv k F) (P Q : (Fin 3 → k) → Prop)
    (hP : ∀ s, P s → ∃ (D : HDiv k F) (hD : (D, (0 : HDiv k F)) ∈ WGa k F n),
      E3t n mp y g s = mp ⟨_, hD⟩ ∧
      LinearSystemMember ![(1 : F), y, g] s ≠ 0 ∧ IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s) D ∧
      0 ≤ D + Ga ∧ ∀ V, (D + Ga) V ≤ 1)
    (hQ : ∀ s, Q s → ∃ (D : HDiv k F) (hD : (D, (0 : HDiv k F)) ∈ WGa k F n),
      E3t n mp y g s = mp ⟨_, hD⟩ ∧
      LinearSystemMember ![(1 : F), y, g] s ≠ 0 ∧ IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s) D ∧
      0 ≤ D + Gb ∧ ∀ V, (D + Gb) V ≤ 1) :
    IsBihomogClosedIn (fun s s' => P s ∧ Q s')
      (fun s s' => ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s - E3t n mp y g s')) := by
  obtain ⟨hp, hp2, hl, hlp, hn, hpn, hF, hF', hT, -, -, -, -, -, -⟩ := hI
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
  obtain ⟨T0, hTb, hT0⟩ := hX p l n k F k' F' hp hp2 hl hlk hn hpn hF.2.2.2 hF'.2.2.2 be mp hT
    ⟨_, hD⟩ Ga Gb 3 3 ![1, y, g] ![1, y, g]
  refine ⟨T0, fun h hh => isBihomogeneousForm_of_bihomogeneous h (hTb h hh), ?_⟩
  rintro s s' ⟨hs, hs'⟩
  obtain ⟨Da, ha, hEa, ha1, ha2, ha3, ha4⟩ := hP s hs
  obtain ⟨Db, hb, hEb, hb1, hb2, hb3, hb4⟩ := hQ s' hs'
  have key := hT0 s s' Da Db ha hb ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
  rw [hmp] at key
  show ClassHasNoGoodReducedPair p l n (_ + E3t n mp y g s - E3t n mp y g s') ↔ _
  rw [hEa, hEb]
  exact key

end G
end PadicSections

end
