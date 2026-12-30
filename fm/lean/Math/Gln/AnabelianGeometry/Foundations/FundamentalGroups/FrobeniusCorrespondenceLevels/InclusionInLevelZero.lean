import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.Monotone

noncomputable section

namespace PadicSections
namespace G
namespace LevelCorrespondenceInclusion
open HE

theorem fp_mem {F : Type} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] (L : Subfield F)
    {c : F} (hc : c ^ p = c) : c ∈ L := by
  classical
  let φ := ZMod.castHom (dvd_refl p) F
  by_contra hcL
  have himg : c ∉ Finset.univ.image φ := by
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    apply hcL
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact natCast_mem L a.val
  let f : Polynomial F := Polynomial.X ^ p - Polynomial.X
  have h1 : 1 < p := hp.out.one_lt
  have hf0 : f ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq F h1, Polynomial.natDegree_zero] at this
    omega
  have hsub : insert c (Finset.univ.image φ) ⊆ f.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [hc, sub_self]
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      rw [← map_pow, ZMod.pow_card, sub_self]
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem himg, Finset.card_image_of_injective _ φ.injective,
    Finset.card_univ, ZMod.card] at hc1
  have hc2 := (Multiset.toFinset_card_le f.roots).trans (Polynomial.card_roots' f)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq F h1] at hc2
  omega

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] (D : Datum K)

theorem primeField_subset_levelConstants_of_char (hp0 : (p : D.Om) = 0) (m b : ℕ) : CkP p D ⊆ LevelConstants p l D m b := by
  haveI : CharP D.Om p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  intro c hc
  have hc' : c ^ p = c := hc
  exact ⟨fp_mem p _ hc', 1, le_refl _, by simpa using hc'⟩

theorem sub_cc0 (hO : OmAx l D) (hp0 : (p : D.Om) = 0) (e1 : D.Om → RatFuncZModClosure p) (t : D.Om)
    {m m' : ℕ} (hm : m ≤ m') (b : ℕ) : PartnerPairLimitSetOfLevel p l D e1 t m' b ⊆ PartnerPairLimitSetLevelZero p D e1 t m := by
  apply LevelMonotonicity.partnerPairLimitSet_subset_of_le p D e1 t _ (primeField_subset_levelConstants_of_char p l D hp0 m' b)
  unfold GLa
  apply IntermediateField.fixingSubgroup_antitone
  exact (hO.2.2.2.2.2.2.1 hm).trans le_sup_left

end LevelCorrespondenceInclusion
end G
end PadicSections

end
