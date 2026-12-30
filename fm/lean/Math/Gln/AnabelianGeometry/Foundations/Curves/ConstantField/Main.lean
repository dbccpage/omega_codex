import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.ConstantsComparison
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.FrobeniusFixedSubfield
import Gln.AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section
namespace PadicSections
namespace G

open ConstantElementsSubfield ConstantsAlgebraicClosure

theorem charP_algebraicClosure_ringChar {ka K : Type} [Field ka] [Field K] [Algebra ka K] :
    CharP (AlgebraicClosure K) (ringChar ka) :=
  charP_of_injective_algebraMap (algebraMap ka (AlgebraicClosure K)).injective _

theorem mem_M_of_mem_constSet {ka K : Type} [Finite ka] [Field K] {l : ℕ} {y : AlgebraicClosure K}
    (hy : y ∈ constSet ka (AlgebraicClosure K)) : y ∈ M ka K l := by
  have h : y ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin _ _ hy
  exact (proL ka K l).algebraMap_mem ⟨y, h⟩

theorem tAkLeaf : ConstantSubfieldEqConstants := by
  intro ka K _ _ _ _ l c
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  exact mem_closure_iff ka (AlgebraicClosure K) (M ka K l).val.toRingHom c

theorem tConstLeaf : TConstLeaf := by
  intro ka K _ _ _ _ l H x
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  exact mem_closure_iff ka (AlgebraicClosure K)
    ((M ka K l).val.toRingHom.comp (FixedFieldInfDelta H).val.toRingHom) x

theorem tKLeaf : ConstantFieldProperties₂ := by
  intro ka K _ _ _ _ l H k _ _ hk
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  let ι : FixedFieldInfDelta H →+* AlgebraicClosure K := (M ka K l).val.toRingHom.comp (FixedFieldInfDelta H).val.toRingHom
  let ψ : k →+* AlgebraicClosure K := ι.comp (algebraMap k (FixedFieldInfDelta H))
  have hψ : ∀ c : k, ψ c ∈ constSet ka (AlgebraicClosure K) := fun c =>
    (hk (algebraMap k (FixedFieldInfDelta H) c)).1 ⟨c, rfl⟩
  have hsurj : ∀ y ∈ constSet ka (AlgebraicClosure K), ∃ c : k, ψ c = y := by
    intro y hy
    let y' : M ka K l := ⟨y, mem_M_of_mem_constSet hy⟩
    have hy' : IsConstM y' := hy
    let y'' : FixedFieldInfDelta H := ⟨y', constantField_le_fixK H (Subfield.subset_closure hy')⟩
    obtain ⟨c, hc⟩ := (hk y'').2 hy'
    exact ⟨c, by simp only [ψ, RingHom.comp_apply, hc]; rfl⟩
  have hN : ∀ n : ℕ, 1 ≤ n → 2 ≤ Nat.card ka ^ n := fun n hn =>
    Nat.one_lt_pow (by omega) Finite.one_lt_card
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem : ∀ c : k, ψ c ∈ algebraicClosure ka (AlgebraicClosure K) := fun c => by
      rw [← SetLike.mem_coe, ← const_eq_algCl]; exact hψ c
    let e : k ≃+* algebraicClosure ka (AlgebraicClosure K) :=
      RingEquiv.ofBijective (ψ.codRestrict _ hmem)
        ⟨fun a b h => ψ.injective (by have h' := congrArg Subtype.val h; exact h'), fun y => by
          have hy : (y : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K) := by
            rw [const_eq_algCl]; exact y.2
          obtain ⟨c, hc⟩ := hsurj _ hy
          exact ⟨c, Subtype.ext hc⟩⟩
    have : IsAlgClosed (algebraicClosure ka (AlgebraicClosure K)) := IsAlgClosure.isAlgClosed ka
    exact IsAlgClosed.of_ringEquiv _ k e.symm
  · intro c
    obtain ⟨n, hn, h⟩ := hψ c
    have hc : c ^ (Nat.card ka ^ n) = c := ψ.injective (by rw [map_pow]; exact h)
    refine ⟨Polynomial.X ^ (Nat.card ka ^ n) - Polynomial.X,
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hN n hn), ?_⟩
    simp [hc]
  · have : CharP k (ringChar ka) := ⟨fun x => by
      rw [← (injective_iff_map_eq_zero' ψ).mp ψ.injective, map_natCast]
      exact CharP.cast_eq_zero_iff _ _ x⟩
    exact ringChar.eq k (ringChar ka)
  · intro W c
    obtain ⟨n, hn, h⟩ := hψ c
    refine mem_valSub W (hN n hn) ?_
    apply ι.injective
    rw [map_pow]
    exact h

end G
end PadicSections
