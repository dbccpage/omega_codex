import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

private theorem natCard_cast_zmod_ne_zero {ka : Type} [Field ka] [Finite ka] {l : ℕ} (hl : l.Prime)
    (hl0 : (l : ka) ≠ 0) : ((Nat.card ka : ℕ) : ZMod l) ≠ 0 := by
  have : Fact l.Prime := ⟨hl⟩
  intro hq
  rw [ZMod.natCast_eq_zero_iff] at hq
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' l hq
  have h1 : (l : ka) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [addOrderOf_zero] at hx; exact hl.one_lt.ne hx
  exact hl0 ((mul_eq_zero.mp h1).resolve_right hx0)

private theorem delta_closed (ka K : Type) [Field ka] [Finite ka] [Field K]
    [Algebra ka K] (l : ℕ) [IsGalois K (M ka K l)] :
    IsClosed (Delta ka K l : Set (Gal ka K l)) := by
  have : (Delta ka K l : Set (Gal ka K l)) = ⋂ x ∈ {x : M ka K l |
      (x : AlgebraicClosure K) ∈ constSet ka (AlgebraicClosure K)},
      (MulAction.stabilizer (Gal ka K l) x : Set (Gal ka K l)) := by
    ext g; simp [Delta, MulAction.mem_stabilizer_iff]
  rw [this]
  refine isClosed_biInter fun x _ => ?_
  exact Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)

theorem tStepLeaf : TStepLeaf := by
  intro ka K _ _ _ _ l hl hl0 hF H hH y h hy hnot
  have : IsGalois K (M ka K l) := ksGalois l ka K
  have : Fact l.Prime := ⟨hl⟩
  have hstabO : IsOpen (MulAction.stabilizer (Gal ka K l) y : Set (Gal ka K l)) :=
    stabilizer_isOpen_of_isIntegral y
  have hG0c : IsClosed ((H ⊓ Delta ka K l : Subgroup (Gal ka K l)) : Set (Gal ka K l)) :=
    (Subgroup.isClosed_of_isOpen H hH).inter (delta_closed ka K l)
  have hfix : (fixedField (H ⊓ Delta ka K l)).fixingSubgroup = H ⊓ Delta ka K l :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H ⊓ Delta ka K l, hG0c⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hH.inter hstabO
  · apply le_antisymm
    · intro x hx
      rw [← InfiniteGalois.fixedField_fixingSubgroup
        (adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y}))]
      rw [mem_fixedField_iff]
      intro g hg
      have hg' : ∀ w ∈ adjoin K ((FixedFieldInfDelta H : Set (M ka K l)) ∪ {y}), g w = w :=
        fun w hw => hg ⟨w, hw⟩
      have hgy : g y = y := hg' y (subset_adjoin _ _ (Or.inr rfl))
      have hgG : g ∈ H ⊓ Delta ka K l := by
        rw [← hfix]
        intro w; exact hg' w (subset_adjoin _ _ (Or.inl w.2))
      exact (mem_fixedField_iff _ _).mp hx g
        ⟨⟨hgG.1, (MulAction.mem_stabilizer_iff).mpr hgy⟩, hgG.2⟩
    · rw [adjoin_le_iff]
      rintro w (hw | hw)
      · rw [SetLike.mem_coe, mem_fixedField_iff]
        intro g hg
        exact (mem_fixedField_iff _ _).mp (SetLike.mem_coe.mp hw) g ⟨hg.1.1, hg.2⟩
      · rw [Set.mem_singleton_iff] at hw; subst hw
        rw [SetLike.mem_coe, mem_fixedField_iff]
        intro g hg
        exact (MulAction.mem_stabilizer_iff).mp hg.1.2
  · intro z hz
    have hyK : y ∉ FixedFieldInfDelta H := by
      intro hyK
      exact hnot ⟨⟨y, hyK⟩, Subtype.ext (by simpa using hy)⟩
    have : ¬ ∀ g ∈ H ⊓ Delta ka K l, g y = y := fun hall => hyK ((mem_fixedField_iff _ _).mpr hall)
    push Not at this
    obtain ⟨σ, hσ, hσy⟩ := this
    have hy0 : y ≠ 0 := by rintro rfl; exact hyK (zero_mem _)
    have hσh : σ (h : M ka K l) = h := (mem_fixedField_iff _ _).mp h.2 σ hσ
    set ζ : M ka K l := σ y / y with hζdef
    have hζy : σ y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
    have hζl : ζ ^ l = 1 := by
      have hyl : y ^ l ≠ 0 := pow_ne_zero _ hy0
      rw [hζdef, div_pow, ← map_pow, hy, hσh, ← hy, div_self hyl]
    have hζ1 : ζ ≠ 1 := by
      intro h1; apply hσy; rw [hζy, h1, one_mul]
    have hζp : IsPrimitiveRoot ζ l := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζl hζ1)
    have hζc : ∀ τ ∈ Delta ka K l, τ ζ = ζ := by
      intro τ hτ
      apply hτ
      refine ⟨l - 1, by have := hl.two_le; omega, ?_⟩
      have hmod : Nat.card ka ^ (l - 1) % l = 1 := by
        have hF := ZMod.pow_card_sub_one_eq_one (natCard_cast_zmod_ne_zero hl hl0)
        have : ((Nat.card ka ^ (l - 1) : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
          push_cast; exact hF
        rw [ZMod.natCast_eq_natCast_iff'] at this
        rw [this]; exact Nat.mod_eq_of_lt hl.one_lt
      have : ζ ^ (Nat.card ka ^ (l - 1)) = ζ := by
        rw [← Nat.div_add_mod (Nat.card ka ^ (l - 1)) l, hmod, pow_add, pow_mul, hζl, one_pow,
          one_mul, pow_one]
      rw [← IntermediateField.coe_pow, this]
    obtain ⟨i, -, hi⟩ := hζp.eq_pow_of_pow_eq_one ((hz.pow_eq_one))
    refine ⟨σ ^ i, pow_mem hσ i, ?_⟩
    rw [← hi]
    clear hi
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hζy, map_mul, ih, hζc _ (pow_mem hσ.2 n), pow_succ]
      ring

end G
end PadicSections

end
