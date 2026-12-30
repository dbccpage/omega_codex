import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem hodge_strictMono (C : Const p) (w : ℕ) (γ : PadicAbsoluteGaloisGroup₂ p) : StrictMono (hodge C w γ) := by
  intro i i' hii'
  have hκ : (0 : ℤ) < (C.κ : ℤ) := by exact_mod_cast C.κ_pos
  have hw : (0 : ℤ) ≤ (w : ℤ) := Int.natCast_nonneg w
  have hi' : i' ≠ 0 := ((Fin.zero_le i).trans_lt hii').ne'
  have hlt : (i.val : ℤ) < (i'.val : ℤ) := by exact_mod_cast hii'
  simp only [hodge, Const.h, hi', false_and, if_false, sub_zero]
  split_ifs <;> nlinarith

theorem hodge_inj (C : Const p) (w : ℕ) (γ : PadicAbsoluteGaloisGroup₂ p) : Function.Injective (hodge C w γ) :=
  (hodge_strictMono C w γ).injective

end ArtinAllFieldsProofs.PotentialDiagonalisability
