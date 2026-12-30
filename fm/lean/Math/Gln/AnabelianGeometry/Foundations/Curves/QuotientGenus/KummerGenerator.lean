import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.EigenDecomposition

namespace PadicSections
namespace G

open PadicSections.B Finset

theorem exists_isPrimitiveRoot_of_natCast_ne_zero (k : Type) [Field k] [IsAlgClosed k] (r : ℕ) (hrk : (r : k) ≠ 0) :
    ∃ ζ : k, IsPrimitiveRoot ζ r := by
  have : NeZero (r : k) := ⟨hrk⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k r

theorem exists_kummer_generator_autFixedField {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (r : ℕ)
    (hr : r.Prime) (hrk : (r : k) ≠ 0) (s : ConstantPreservingAut₃ k F) (hs : e2OverK s)
    (hsr : ∀ y : F, (e2PowK s r).σ y = y) (hne : ∃ y : F, s.σ y ≠ y) (hff : IsFunField k F) :
    ∃ y : F, y ≠ 0 ∧ y ^ r ∈ autFixedField₂ s hs ∧ IntermediateField.adjoin (autFixedField₂ s hs) {y} = ⊤ ∧
      ∀ b ∈ autFixedField₂ s hs, b ^ r ≠ y ^ r := by
  classical
  set σ := s.σ with hσdef
  have hσr : ∀ y, σ^[r] y = y := fun y => by rw [← e2PowK_apply]; exact hsr y
  have hr0 : 0 < r := hr.pos
  have hrF : (r : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]; exact (map_ne_zero _).2 hrk
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_natCast_ne_zero k r hrk
  set w : F := algebraMap k F ζ with hwdef
  have hw : IsPrimitiveRoot w r := hζ.map_of_injective (algebraMap k F).injective
  have hwσ : σ w = w := hs ζ
  obtain ⟨z, hz⟩ := hne
  obtain ⟨j, hj0, hjr, hP⟩ : ∃ j, 0 < j ∧ j < r ∧ LagrangeResolventProjection σ r w j z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum := sum_lagrangeResolventProjection σ r w hw.pow_eq_one
      (fun i hi hir => hw.pow_ne_one_of_pos_of_lt hi.ne' hir) hr0 z
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hr0)] at hsum
    · have h0 := lagrangeResolventProjection_eigen σ r w hw.pow_eq_one hwσ hσr 0 z
      rw [pow_zero, mul_one, hsum, map_mul, map_natCast] at h0
      exact hz (mul_left_cancel₀ hrF h0)
    · intro i hi hi0
      exact hcon i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hi)
  set y := LagrangeResolventProjection σ r w j z with hydef
  set η := w ^ j with hηdef
  have hη : IsPrimitiveRoot η r :=
    hw.pow_of_coprime j ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hr).2
      (fun h => absurd (Nat.le_of_dvd hj0 h) (not_le.2 hjr))))
  have hησ : σ η = η := by rw [hηdef, map_pow, hwσ]
  have hy : σ y * η = y := lagrangeResolventProjection_eigen σ r w hw.pow_eq_one hwσ hσr j z
  have hyr : σ (y ^ r) = y ^ r := by
    have h1 : σ (y ^ r) * η ^ r = y ^ r := by rw [map_pow, ← mul_pow, hy]
    rwa [hη.pow_eq_one, mul_one] at h1
  refine ⟨y, hP, hyr, ?_, ?_⟩
  ·
    refine eq_top_iff.2 fun x _ => ?_
    set L := IntermediateField.adjoin (autFixedField₂ s hs) ({y} : Set F)
    have hfixL : ∀ q : F, σ q = q → q ∈ L := fun q hq =>
      IntermediateField.algebraMap_mem L (⟨q, hq⟩ : autFixedField₂ s hs)
    have hyL : y ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton y)
    have hcomp : ∀ m, LagrangeResolventProjection σ r η m x ∈ L := by
      intro m
      have he := lagrangeResolventProjection_eigen σ r η hη.pow_eq_one hησ hσr m x
      have hym : σ (y ^ m) * η ^ m = y ^ m := by rw [map_pow, ← mul_pow, hy]
      have hym0 : y ^ m ≠ 0 := pow_ne_zero _ hP
      have hq : σ (LagrangeResolventProjection σ r η m x / y ^ m) = LagrangeResolventProjection σ r η m x / y ^ m := by
        have hη0 : η ^ m ≠ 0 := pow_ne_zero _ (hη.ne_zero hr.ne_zero)
        have hP' : σ (LagrangeResolventProjection σ r η m x) = LagrangeResolventProjection σ r η m x * (η ^ m)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hη0]; exact he
        have hY' : σ (y ^ m) = y ^ m * (η ^ m)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hη0]; exact hym
        rw [map_div₀, hP', hY']
        field_simp
      have := L.mul_mem (hfixL _ hq) (pow_mem hyL m)
      rwa [div_mul_cancel₀ _ hym0] at this
    have hs2 := sum_lagrangeResolventProjection σ r η hη.pow_eq_one
      (fun i hi hir => hη.pow_ne_one_of_pos_of_lt hi.ne' hir) hr0 x
    have hx : x = (r : F)⁻¹ * ∑ m ∈ range r, LagrangeResolventProjection σ r η m x := by
      rw [hs2, ← mul_assoc, inv_mul_cancel₀ hrF, one_mul]
    rw [hx]
    exact L.mul_mem (L.inv_mem (L.natCast_mem r)) (L.sum_mem fun m _ => hcomp m)
  · intro b hb hbr
    have hb0 : b ≠ 0 := by
      rintro rfl; rw [zero_pow hr.ne_zero] at hbr; exact pow_ne_zero r hP hbr.symm
    have hu : (y / b) ^ r = 1 := by rw [div_pow, ← hbr, div_self (pow_ne_zero _ hb0)]
    have halg : IsAlgebraic k (y / b) := by
      refine ⟨Polynomial.X ^ r - 1, ?_, ?_⟩
      · exact Polynomial.X_pow_sub_C_ne_zero hr0 1
      · simp [hu]
    obtain ⟨c, hc⟩ := hff.2.2 _ halg
    have hyb : σ (y / b) = y / b := by rw [← hc]; exact hs c
    have hbσ : σ b = b := hb
    have hyσ : σ y = y := by
      have : y = (y / b) * b := by rw [div_mul_cancel₀ _ hb0]
      rw [this, map_mul, hyb, hbσ]
    rw [hyσ] at hy
    have : η = 1 := by
      have h := hy
      rw [← mul_one y] at h
      conv_rhs at h => rw [← mul_one y]
      exact mul_left_cancel₀ hP (by simpa using h)
    exact hη.pow_ne_one_of_pos_of_lt one_ne_zero hr.one_lt (by rw [pow_one]; exact this)

end G
end PadicSections
