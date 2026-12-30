import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem rc1Char_holds : DatumFieldHasCharP₂ := by
  intro p l _ K _ _ D hR
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (datum_natCast_char_eq_zero (ka := K) D hR)

theorem mem_subfield_of_pow_char_eq {O : Type} [Field O] (p : ℕ) [Fact p.Prime] [CharP O p] (L : Subfield O)
    (c : O) (hc : c ^ p = c) : c ∈ L := by
  classical
  let φ := ZMod.castHom (dvd_refl p) O
  let S : Finset O := Finset.univ.image φ
  have hpp : (1 : ℕ) < p := (Fact.out : p.Prime).one_lt
  have hf0 : (X ^ p - X : O[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero O hpp
  have hroot : ∀ y, y ^ p = y → y ∈ (X ^ p - X : O[X]).roots.toFinset := by
    intro y hy
    simp [Multiset.mem_toFinset, mem_roots hf0, hy]
  by_contra hcL
  have hcS : c ∉ S := by
    intro hcS
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hcS
    apply hcL
    rw [← ZMod.natCast_zmod_val k, map_natCast]
    exact natCast_mem L _
  have hsub : insert c S ⊆ (X ^ p - X : O[X]).roots.toFinset := by
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hroot _ hc
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hcS, Finset.card_image_of_injective _ φ.injective,
    Finset.card_univ, ZMod.card] at hcard
  have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (X ^ p - X : O[X]))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq O hpp] at h2
  omega

theorem rc1Level_holds : LevelsContainConstantsAndParameter := by
  intro p l _ K _ D hR hch m H k0 hlev t ht
  obtain ⟨-, hOm, -, -, -⟩ := hR
  rcases hlev with ⟨m', b, hmm, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨m', b, rfl, fun c hc => hc.1, ?_, fun c hc => hc.2⟩
    exact (le_sup_left : D.Omm m' ≤ HE.LevelCompositumField l D m' b) (hOm.2.1 hmm ht)
  · refine ⟨m, 0, ?_, fun c hc => mem_subfield_of_pow_char_eq p _ c hc, (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m 0) ht,
      fun c hc => ⟨1, le_rfl, by have h : c ^ p = c := hc; simpa using h⟩⟩
    have h1 : HE.adjRoots (K := K) l 0 = ⊥ := by
      unfold HE.adjRoots
      simp only [pow_zero, pow_one]
      rw [show {x : HE.Cl K | x = 1} = {1} from rfl, IntermediateField.adjoin_one]
    unfold HE.GLa
    rw [h1, sup_bot_eq]

end G
end PadicSections

end
