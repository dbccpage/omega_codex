import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem pic0ClassOfDegZero_eq_iff (D D' : HDiv k F) (hD : D.deg = 0) (hD' : D'.deg = 0) :
    Pic0ClassOfDegZero D hD = Pic0ClassOfDegZero D' hD' ↔ D - D' ∈ Prin k F := by
  unfold Pic0ClassOfDegZero
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    have := (Prin k F).neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this
  · intro h
    have := (Prin k F).neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this

theorem pic0ClassOfDegZero_congr (D D' : HDiv k F) (hD : D.deg = 0) (hD' : D'.deg = 0) (h : D = D') :
    Pic0ClassOfDegZero D hD = Pic0ClassOfDegZero D' hD' := by
  subst h; rfl

theorem push_pic0ClassOfDegZero (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (hD : D.deg = 0) :
    PicardZero.push placeDegreeAutInvariant_holds s (Pic0ClassOfDegZero D hD) =
      Pic0ClassOfDegZero (HDiv.push s D) ((HDiv.deg_push placeDegreeAutInvariant_holds s D).trans hD) := rfl

theorem divisor_push_single₄ (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (n : ℤ) :
    HDiv.push s (Finsupp.single V n) = Finsupp.single (HPlace.push s V) n := by
  simp [HDiv.push, Finsupp.mapDomain_single]

theorem divisor_deg_single₁₀ (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n : HDiv k F) = n * (V.deg : ℤ) := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (zero_mul _)]

theorem divisor_deg_add₁₈ (D E : HDiv k F) : (D + E).deg = D.deg + E.deg :=
  (degHom k F).map_add D E

theorem divisor_deg_sub₁₄ (D E : HDiv k F) : (D - E).deg = D.deg - E.deg :=
  (degHom k F).map_sub D E

theorem divisor_deg_zsmul₈ (n : ℤ) (D : HDiv k F) : (n • D).deg = n * D.deg := by
  have := (degHom k F).map_zsmul n D
  rw [smul_eq_mul] at this
  exact this

end O
end PadicSections
