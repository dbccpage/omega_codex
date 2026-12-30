import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {Om F L : Type} [Field Om] [Field F] [Field L] [Algebra Om F]
  (O : ValuationSubring Om) [Algebra (IsLocalRing.ResidueField O) L]
  (M : Subring F) (red : M →+* L)

def ConstantsReduceByResidue : Prop :=
  ∀ o : O, ∃ h : algebraMap Om F (o : Om) ∈ M,
    red ⟨_, h⟩ = algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O o)

def IsConstantTimesUnitQuotient (Om : Type) [Field Om] [Algebra Om F] : Prop :=
  ∀ f : F, f ≠ 0 → ∃ (c : Om) (m n : M), red m ≠ 0 ∧ red n ≠ 0 ∧
    f * (n : F) = algebraMap Om F c * (m : F)

variable {O M red}

theorem reduction_mul_ne_zero {x y : M} (hx : red x ≠ 0) (hy : red y ≠ 0) : red (x * y) ≠ 0 := by
  rw [map_mul]; exact mul_ne_zero hx hy

def GaussValuationSubringOfReduction (hO : ConstantsReduceByResidue O M red) (hP : IsConstantTimesUnitQuotient M red Om) :
    ValuationSubring F where
  carrier := {f | ∃ x n : M, red n ≠ 0 ∧ f * (n : F) = x}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨x, n, hn, hf⟩ ⟨x', n', hn', hg⟩
    refine ⟨x * n' + x' * n, n * n', reduction_mul_ne_zero hn hn', ?_⟩
    push_cast
    rw [← hf, ← hg]; ring
  mul_mem' := by
    rintro f g ⟨x, n, hn, hf⟩ ⟨x', n', hn', hg⟩
    refine ⟨x * x', n * n', reduction_mul_ne_zero hn hn', ?_⟩
    push_cast
    rw [← hf, ← hg]; ring
  neg_mem' := by
    rintro f ⟨x, n, hn, hf⟩
    exact ⟨-x, n, hn, by push_cast; rw [← hf]; ring⟩
  mem_or_inv_mem' := by
    intro f
    by_cases hf0 : f = 0
    · left; exact ⟨0, 1, by simp, by simp [hf0]⟩
    obtain ⟨c, m, n, hm, hn, he⟩ := hP f hf0
    by_cases hc : c ∈ O
    · left
      obtain ⟨h, -⟩ := hO ⟨c, hc⟩
      exact ⟨⟨_, h⟩ * m, n, hn, by rw [he]; rfl⟩
    · right
      have hc0 : c ≠ 0 := fun h => hc (h ▸ O.zero_mem)
      have hci : c⁻¹ ∈ O := (O.mem_or_inv_mem c).resolve_left hc
      obtain ⟨h, -⟩ := hO ⟨c⁻¹, hci⟩
      refine ⟨⟨_, h⟩ * n, m, hm, ?_⟩
      simp only [Subring.coe_mul]
      have hm0 : (m : F) ≠ 0 := fun h0 => hm (by rw [show m = 0 from Subtype.ext h0, map_zero])
      have hcF : algebraMap Om F c ≠ 0 := (map_ne_zero _).2 hc0
      rw [map_inv₀]
      field_simp
      rw [mul_comm (m : F), ← he]

end G
end PadicSections
