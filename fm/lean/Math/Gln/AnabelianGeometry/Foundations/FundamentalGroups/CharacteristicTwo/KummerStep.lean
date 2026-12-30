import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Ordinarity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem rootOfUnity_mem_range_constants {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (hk : IsAlgClosed k) (hl : l.Prime) (ζ : maximalProLExtension k L A l) (hζl : ζ ^ l = 1) :
    ζ ∈ ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)).range := by
  have hf0 : (Polynomial.X ^ l - 1 : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hl.pos 1
  refine (IsAlgClosed.splits (Polynomial.X ^ l - 1 : Polynomial k)).mem_range_of_isRoot hf0 ?_
  simp [Polynomial.IsRoot, hζl]

theorem galois_fixes_prime_rootOfUnity {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (hk : IsAlgClosed k) (hl : l.Prime) (ζ : maximalProLExtension k L A l) (hζl : ζ ^ l = 1)
    (τ : fullTowerGaloisGroup k L A l) : τ ζ = ζ := by
  obtain ⟨c, rfl⟩ := rootOfUnity_mem_range_constants hk hl ζ hζl
  exact τ.commutes _

theorem layerKummerStep_holds : LayerKummerStep := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH y h hy hnot
  obtain ⟨hk, -, -, -, hA, -⟩ := hs
  have : Fact l.Prime := ⟨hl⟩
  have : IsGalois L (maximalProLExtension k L A l) := isGalois_proLTower k L A l Set.univ
  have : Algebra.IsAlgebraic L (maximalProLExtension k L A l) :=
    ⟨fun x => (isAlgebraic_algHom_iff (maximalProLExtension k L A l).val Subtype.val_injective).1
      (hA.isAlgebraic (x : A))⟩
  have hstabO : IsOpen (MulAction.stabilizer (fullTowerGaloisGroup k L A l) y : Set (fullTowerGaloisGroup k L A l)) :=
    stabilizer_isOpen_of_isIntegral y
  have hHc : IsClosed (H : Set (fullTowerGaloisGroup k L A l)) := Subgroup.isClosed_of_isOpen H hH
  have hfix : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hH.inter hstabO
  · apply le_antisymm
    · intro x hx
      rw [← InfiniteGalois.fixedField_fixingSubgroup
        (adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}))]
      rw [mem_fixedField_iff]
      intro g hg
      have hg' : ∀ w ∈ adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}), g w = w :=
        fun w hw => hg ⟨w, hw⟩
      have hgy : g y = y := hg' y (subset_adjoin _ _ (Or.inr rfl))
      have hgG : g ∈ H := by
        rw [← hfix]
        intro w; exact hg' w (subset_adjoin _ _ (Or.inl w.2))
      exact (mem_fixedField_iff _ _).mp hx g ⟨hgG, (MulAction.mem_stabilizer_iff).mpr hgy⟩
    · rw [adjoin_le_iff]
      rintro w (hw | hw)
      · rw [SetLike.mem_coe, mem_fixedField_iff]
        intro g hg
        exact (mem_fixedField_iff _ _).mp (SetLike.mem_coe.mp hw) g hg.1
      · rw [Set.mem_singleton_iff] at hw; subst hw
        rw [SetLike.mem_coe, mem_fixedField_iff]
        intro g hg
        exact (MulAction.mem_stabilizer_iff).mp hg.2
  · intro z hz
    have hyK : y ∉ fixedLayer H := by
      intro hyK
      exact hnot ⟨⟨y, hyK⟩, Subtype.ext (by simpa using hy)⟩
    have : ¬ ∀ g ∈ H, g y = y := fun hall => hyK ((mem_fixedField_iff _ _).mpr hall)
    push Not at this
    obtain ⟨σ, hσ, hσy⟩ := this
    have hy0 : y ≠ 0 := by rintro rfl; exact hyK (zero_mem _)
    have hσh : σ (h : maximalProLExtension k L A l) = h := (mem_fixedField_iff _ _).mp h.2 σ hσ
    set ζ : maximalProLExtension k L A l := σ y / y with hζdef
    have hζy : σ y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
    have hζl : ζ ^ l = 1 := by
      have hyl : y ^ l ≠ 0 := pow_ne_zero _ hy0
      rw [hζdef, div_pow, ← map_pow, hy, hσh, ← hy, div_self hyl]
    have hζ1 : ζ ≠ 1 := by
      intro h1; apply hσy; rw [hζy, h1, one_mul]
    have hζp : IsPrimitiveRoot ζ l := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζl hζ1)
    obtain ⟨i, -, hi⟩ := hζp.eq_pow_of_pow_eq_one ((hz.pow_eq_one))
    refine ⟨σ ^ i, pow_mem hσ i, ?_⟩
    rw [← hi]
    clear hi
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hζy, map_mul, ih,
        galois_fixes_prime_rootOfUnity hk hl ζ hζl (σ ^ n), pow_succ]
      ring

end G
end PadicSections

end
