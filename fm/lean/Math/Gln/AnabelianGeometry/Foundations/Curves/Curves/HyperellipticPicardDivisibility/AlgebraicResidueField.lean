import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace AlgebraicResidueField

universe u

variable {Om : Type u} [Field Om] [CharZero Om] (O : ValuationSubring Om)
  (h1 : ∀ c : Om, IsAlgebraic ℚ c → c ∈ O)
  (h2 : ∀ z ∈ O, ∃ c : Om, IsAlgebraic ℚ c ∧ O.valuation (z - c) < 1)

def ι : algebraicClosure ℚ Om →+* O :=
  (algebraMap (algebraicClosure ℚ Om) Om).codRestrict O
    (fun c => h1 _ (mem_algebraicClosure_iff.1 c.2))

theorem coe_ι (c : algebraicClosure ℚ Om) : ((ι O h1 c : O) : Om) = c := rfl

def ψ : algebraicClosure ℚ Om →+* IsLocalRing.ResidueField O :=
  (IsLocalRing.residue O).comp (ι O h1)

include h2 in
theorem ψ_surj : Function.Surjective (ψ O h1) := by
  intro r
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨c, hc, hv⟩ := h2 z z.2
  refine ⟨⟨c, mem_algebraicClosure_iff.2 hc⟩, ?_⟩
  show IsLocalRing.residue O (ι O h1 _) = _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  have hm : z - ι O h1 ⟨c, mem_algebraicClosure_iff.2 hc⟩ ∈ IsLocalRing.maximalIdeal O := by
    rw [O.valuation_lt_one_iff]
    simpa [coe_ι] using hv
  simpa using (IsLocalRing.maximalIdeal O).neg_mem_iff.2 hm

def e : algebraicClosure ℚ Om ≃+* IsLocalRing.ResidueField O :=
  RingEquiv.ofBijective (ψ O h1) ⟨(ψ O h1).injective, ψ_surj O h1 h2⟩

def j : IsLocalRing.ResidueField O →+* Om :=
  (algebraMap (algebraicClosure ℚ Om) Om).comp (e O h1 h2).symm.toRingHom

theorem j_alg (r : IsLocalRing.ResidueField O) : IsAlgebraic ℚ (j O h1 h2 r) :=
  mem_algebraicClosure_iff.1 ((e O h1 h2).symm r).2

theorem j_mem (r : IsLocalRing.ResidueField O) : j O h1 h2 r ∈ O := h1 _ (j_alg O h1 h2 r)

theorem res_j (r : IsLocalRing.ResidueField O) :
    IsLocalRing.residue O ⟨j O h1 h2 r, j_mem O h1 h2 r⟩ = r := by
  have : (⟨j O h1 h2 r, j_mem O h1 h2 r⟩ : O) = ι O h1 ((e O h1 h2).symm r) := rfl
  rw [this]
  exact (e O h1 h2).apply_symm_apply r

theorem j_res (z : O) (hz : IsAlgebraic ℚ (z : Om)) : j O h1 h2 (IsLocalRing.residue O z) = z := by
  have : z = ι O h1 ⟨z, mem_algebraicClosure_iff.2 hz⟩ := rfl
  have h : IsLocalRing.residue O z = e O h1 h2 ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
    conv_lhs => rw [this]
    rfl
  simp only [j, RingHom.comp_apply, h]
  simp

theorem j_comp_res_e : (j O h1 h2).comp (e O h1 h2).toRingHom =
    algebraMap (algebraicClosure ℚ Om) Om := by
  ext c; simp [j]

theorem res_comp_ι : (IsLocalRing.residue O).comp (ι O h1) = (e O h1 h2).toRingHom := rfl

include h1 h2 in
theorem algClosed [IsAlgClosed Om] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  have : IsAlgClosed (algebraicClosure ℚ Om) :=
    (algebraicClosure.isAlgClosure (F := ℚ) (E := Om)).isAlgClosed
  exact IsAlgClosed.of_ringEquiv _ _ (e O h1 h2)

end AlgebraicResidueField
end K
end PadicSections

end
