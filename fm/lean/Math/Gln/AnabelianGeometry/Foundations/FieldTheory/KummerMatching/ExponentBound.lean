import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Statements

noncomputable section

namespace PadicSections
namespace G

theorem field_size_pred_coprime : FieldSizePredCoprime := by
  intro p l _ hl hpl K _ D _ hO b hb
  have hp : p.Prime := Fact.out
  obtain ⟨h0, -⟩ := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b hb
  haveI := finite_rootsField_of_one_le p l D hp hl hpl b hb
  refine ⟨h0, ?_⟩
  set F := HE.rootsField D.Om l b
  haveI : Fintype F := Fintype.ofFinite _
  have hc : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have hq : HE.Qb l D b = Fintype.card F := by
    unfold HE.Qb
    exact Nat.card_eq_fintype_card
  have hcO : ((HE.Qb l D b : ℕ) : D.Om) = 0 := by
    rw [hq]
    rw [← map_natCast F.subtype, hc, map_zero]
  intro hdvd
  have h1 : ((HE.Qb l D b - 1 : ℕ) : D.Om) = 0 := (CharP.cast_eq_zero_iff D.Om p _).2 hdvd
  have h2 : ((HE.Qb l D b - 1 + 1 : ℕ) : D.Om) = 1 := by
    rw [Nat.cast_add, h1, Nat.cast_one, zero_add]
  rw [Nat.sub_add_cancel (by omega), hcO] at h2
  exact zero_ne_one h2

end G
end PadicSections
