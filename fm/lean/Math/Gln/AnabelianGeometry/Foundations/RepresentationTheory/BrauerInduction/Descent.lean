import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.IntegerRelations
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.VirtualCharacters
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.InducedVirtualCharacters
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.IntegerCombinations

namespace PadicSections
namespace G
namespace GreenBrauerCharacters
namespace BrauerInductionSpan

open PadicSections.G.GreenBrauerCharacters.DescInt PadicSections.G.GreenBrauerCharacters.DescChar PadicSections.G.GreenBrauerCharacters.DescInd2 PadicSections.G.GreenBrauerCharacters.DescMain

theorem inducedSpanIntegerDescent_holds : InducedSpanIntegerDescent := by
  intro G _ _ hB
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨n, a, E, φ, ha, hE, hφ, hsum⟩ := hB
  have hs : ∀ g, (1 : ℂ) = ∑ i, a i * inducedClassFunction₂ (E i) (φ i) g := hsum
  set ψ : Fin n → G → ℂ := fun i => inducedClassFunction₂ (E i) (φ i) with hψdef
  have hψ : ∀ i, IsVirtualCharacter₂ (ψ i) := fun i => virtualCharacter_inducedClassFunction (E i) (φ i) (hφ i)
  obtain ⟨c, hc⟩ := split n a ha
  set D : G → ℂ := fun g => ∑ i, (c i : ℂ) * ψ i g - 1 with hD
  have hcard : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have orth : ∀ u : G → ℂ, IsVirtualCharacter₂ u → ∑ g, D g * u g⁻¹ = 0 := by
    intro u hu
    obtain ⟨m, hm⟩ := virtualCharacter_innerProduct_eq_intCast u (fun _ => (1 : ℂ)) hu virtualCharacter_one
    choose nn hnn using fun i => virtualCharacter_innerProduct_eq_intCast u (ψ i) hu (hψ i)
    have h1 : ∑ g, (1 : ℂ) * u g⁻¹ = ∑ i, a i * ∑ g, ψ i g * u g⁻¹ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hs g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hψdef]
      ring
    have hrel : (m : ℂ) = ∑ i, (nn i : ℂ) * a i := by
      rw [← hm, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hnn i]
      ring
    have hm2 := hc nn m hrel
    have e1 : ∑ g, D g * u g⁻¹ =
        ∑ i, (c i : ℂ) * ∑ g, ψ i g * u g⁻¹ - ∑ g, (1 : ℂ) * u g⁻¹ := by
      simp only [hD, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => ?_
      ring
    have e2 : (Nat.card G : ℂ)⁻¹ * ∑ g, D g * u g⁻¹ = 0 := by
      rw [e1, mul_sub, hm, Finset.mul_sum]
      have : ∀ i, (Nat.card G : ℂ)⁻¹ * ((c i : ℂ) * ∑ g, ψ i g * u g⁻¹) = (nn i * c i : ℤ) := by
        intro i
        rw [mul_left_comm, hnn i]
        push_cast
        ring
      simp only [this]
      rw [hm2]
      push_cast
      ring
    exact (mul_eq_zero.mp e2).resolve_left hcard
  have o1 : ∑ g, D g * 1 = 0 := by simpa using orth _ virtualCharacter_one
  have oj : ∀ j, ∑ g, D g * star (ψ j g) = 0 := by
    intro j
    simpa using orth _ (virtualCharacter_star_inv (ψ j) (hψ j))
  have hsd : ∀ g, star (D g) = ∑ j, (c j : ℂ) * star (ψ j g) - 1 := by
    intro g
    simp [hD, star_sum]
  have hnorm : ∑ g, D g * star (D g) = 0 := by
    have : ∑ g, D g * star (D g) = ∑ j, (c j : ℂ) * ∑ g, D g * star (ψ j g) - ∑ g, D g * 1 := by
      simp only [hsd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => ?_
      ring
    rw [this, o1, sub_zero]
    exact Finset.sum_eq_zero fun j _ => by rw [oj j, mul_zero]
  have hD0 : ∀ g, D g = 0 := by
    have hr : ∑ g, Complex.normSq (D g) = 0 := by
      have : ((∑ g, Complex.normSq (D g) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        simp_rw [← Complex.mul_conj]
        simpa [Complex.star_def] using hnorm
      exact_mod_cast this
    intro g
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => Complex.normSq_nonneg (D g))).mp hr g
      (Finset.mem_univ g)
    exact Complex.normSq_eq_zero.mp this
  refine BV_of_eq_sum_intCast_mul_indF n c E φ hE hφ (fun _ => 1) fun g => ?_
  have := hD0 g
  simp only [hD, hψdef, sub_eq_zero] at this
  exact this.symm

end BrauerInductionSpan
end GreenBrauerCharacters
end G
end PadicSections
