import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.SingleFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B PadicSections.O

theorem adjoin_root_eq_top_of_pow_eq {K L : Type} [Field K] [Field L] [Algebra K L] (A B : IntermediateField K L)
    (hAB : A ≤ B) (y : L) (hB : B = IntermediateField.adjoin K ((A : Set L) ∪ {y})) {m : ℕ}
    (hm : 0 < m) (f : A) (hy : y ^ m = (f : L)) (hyB : y ∈ B) :
    letI : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
    Algebra.adjoin A {(⟨y, hyB⟩ : B)} = ⊤ := by
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toAlgebra
  have hroot : aeval y (X ^ m - C f) = 0 := by simp [hy]
  have hint : IsIntegral A y :=
    ⟨X ^ m - C f, monic_X_pow_sub_C _ hm.ne', by rw [← aeval_def]; exact hroot⟩
  have hmem : ∀ x : L, x ∈ B ↔ x ∈ IntermediateField.adjoin A {y} := by
    intro x
    rw [hB, ← IntermediateField.restrictScalars_adjoin]
    rfl
  let e : B ≃ₐ[A] IntermediateField.adjoin A {y} :=
    { toFun := fun b => ⟨b.1, (hmem _).1 b.2⟩
      invFun := fun b => ⟨b.1, (hmem _).2 b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have h1 : (Algebra.adjoin A {(⟨y, hyB⟩ : B)}).map e.toAlgHom = ⊤ := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    have := (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
    rw [IntermediateField.adjoin.powerBasis_gen] at this
    exact this
  have h2 : (⊤ : Subalgebra A B).map e.toAlgHom = ⊤ := by
    rw [Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 e.surjective
  exact Subalgebra.map_injective (f := e.toAlgHom) e.injective (h1.trans h2.symm)

theorem stabIn_stabIn_pow {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (y : M ka K l) (m : ℕ) : stabIn (stabIn H (y ^ m)) y = stabIn H y := by
  ext g
  simp only [stabIn, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨⟨h, -⟩, hy⟩
    exact ⟨h, hy⟩
  · rintro ⟨h, hy⟩
    refine ⟨⟨h, ?_⟩, hy⟩
    show g (y ^ m) = y ^ m
    rw [map_pow]
    exact congrArg (· ^ m) hy

theorem stabIn_le_stabIn_pow {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l))
    (y : M ka K l) (m : ℕ) : stabIn H y ≤ stabIn H (y ^ m) := by
  rw [← stabIn_stabIn_pow H y m]
  exact inf_le_left

theorem exists_not_dvd_of_isReducedPair {k F : Type} [Field k] [Field F] [Algebra k F] {l a : ℕ} (hl : l.Prime)
    (ha : 1 ≤ a) {A B D : HDiv k F} (hW : IsReducedPair A B) :
    ∃ V, ¬ (l : ℤ) ∣ (A - B + ((l ^ a : ℕ) : ℤ) • D) V := by
  obtain ⟨h1, h2, h3, h4⟩ := hW
  obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 h4
  refine ⟨V, ?_⟩
  have hA : 0 ≤ A V := h1 V
  have hB : 0 ≤ B V := h2 V
  have hAB : (A + B) V ≤ 1 := h3 V
  simp only [Finsupp.coe_add, Pi.add_apply] at hAB
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hV
  have eA : A V = 1 := by omega
  have eB : B V = 0 := by omega
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, eA, eB]
  intro hd
  have hdl : (l : ℤ) ∣ ((l ^ a : ℕ) : ℤ) * D V := by
    apply Dvd.dvd.mul_right
    exact_mod_cast dvd_pow_self l (by omega)
  have : (l : ℤ) ∣ 1 := by
    have := (Int.dvd_add_right hdl).1 (by simpa [add_comm] using hd)
    simpa using this
  have := Int.eq_one_of_dvd_one (by positivity) this
  exact hl.one_lt.ne' (by exact_mod_cast this)

theorem isGenus_of_card_picTors {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    (hs : V.IsAlgebraicOverFiniteField k) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime) (hl0 : (l : k) ≠ 0) (g : ℕ)
    (hc : Nat.card (picTors k E l) = l ^ (2 * g)) : IsGenus k E g := by
  obtain ⟨g₀, hg₀⟩ := (PadicSections.V.CBaseT_base k E hE).1
  have h₀ : Nat.card (picTors k E l) = l ^ (2 * g₀) :=
    (PadicSections.K.picTorsionCardOverPrimeClosure_holds k E (Or.inr hs) hE g₀ hg₀ l hl.one_lt.le hl0).2
  rw [hc] at h₀
  have := Nat.pow_right_injective hl.two_le h₀
  have hgg : g = g₀ := by omega
  exact hgg ▸ hg₀

end G
end PadicSections

end
