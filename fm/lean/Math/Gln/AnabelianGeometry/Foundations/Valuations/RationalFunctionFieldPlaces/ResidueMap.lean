import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Constants

noncomputable section

namespace PadicSections
namespace G
namespace ResidueMapToConstants

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

section
variable (W : ValuationSubring (RatFuncZModClosure p)) {α : RatFuncZModClosure p} (hαk : α ∈ kF p)
  (hα : W.valuation (cX p - α) < 1)

def psi : kF p →+* IsLocalRing.ResidueField W :=
  (IsLocalRing.residue W).comp
    ((kF p).subtype.codRestrict W.toSubring (fun c => mem_valuationSubring_of_mem_kF p W c.2))

include hαk hα in
theorem psi_bij : Function.Bijective (psi p W) := by
  refine ⟨(psi p W).injective, fun u => ?_⟩
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective u
  obtain ⟨c, hc, hzc⟩ := residue p W hαk hα z.2
  refine ⟨⟨c, hc⟩, ?_⟩
  show IsLocalRing.residue W _ = IsLocalRing.residue W z
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
  exact hzc

def rW : W →+* kF p :=
  (RingEquiv.ofBijective (psi p W) (psi_bij p W hαk hα)).symm.toRingHom.comp
    (IsLocalRing.residue W)

theorem valuation_sub_rW_lt_one (z : W) : W.valuation ((z : RatFuncZModClosure p) - (rW p W hαk hα z : RatFuncZModClosure p)) < 1 := by
  have h : psi p W (rW p W hαk hα z) = IsLocalRing.residue W z := by
    simp only [rW, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact (RingEquiv.ofBijective (psi p W) (psi_bij p W hαk hα)).apply_symm_apply _
  have h2 : IsLocalRing.residue W (z - ⟨(rW p W hαk hα z : RatFuncZModClosure p), mem_valuationSubring_of_mem_kF p W (rW p W hαk hα z).2⟩) = 0 := by
    rw [map_sub, sub_eq_zero, ← h]; rfl
  rw [IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff] at h2
  exact h2

theorem rW_eq_of_valuation_sub_lt_one (z : W) {c : RatFuncZModClosure p} (hc : c ∈ kF p) (h : W.valuation ((z : RatFuncZModClosure p) - c) < 1) :
    (rW p W hαk hα z : RatFuncZModClosure p) = c :=
  residue_unique p W (rW p W hαk hα z).2 hc (valuation_sub_rW_lt_one p W hαk hα z) h

end

end ResidueMapToConstants
end G
end PadicSections
