import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

open Classical

namespace PadicSections.G.BaseFunctionField

open PadicSections.B

variable {k L F : Type} [Field k] [Field L] [Field F]

theorem closure_eq (ak : Algebra k F) (aL : Algebra L F)
    (h : Set.range (@algebraMap k F _ _ ak) = Set.range (@algebraMap L F _ _ aL)) (S : Set F) :
    (@IntermediateField.adjoin k _ F _ ak S).toSubfield = (@IntermediateField.adjoin L _ F _ aL S).toSubfield := by
  rw [@IntermediateField.adjoin_toSubfield k _ F _ ak, @IntermediateField.adjoin_toSubfield L _ F _ aL, h]

theorem isFun_base (ak : Algebra k F) (aL : Algebra L F) (f : k ≃+* L)
    (hf : ∀ c : k, @algebraMap k F _ _ ak c = @algebraMap L F _ _ aL (f c))
    (hF : @IsFunField L F _ _ aL) : @IsFunField k F _ _ ak := by
  letI : Algebra k L := f.toRingHom.toAlgebra
  haveI : @IsScalarTower k L F _ (@Algebra.toSMul L F _ _ aL) (@Algebra.toSMul k F _ _ ak) :=
    @IsScalarTower.of_algebraMap_eq k L F _ _ _ _ aL ak (fun c => hf c)
  have hrange : Set.range (@algebraMap k F _ _ ak) = Set.range (@algebraMap L F _ _ aL) := by
    ext y; constructor
    · rintro ⟨c, rfl⟩; exact ⟨f c, (hf c).symm⟩
    · rintro ⟨d, rfl⟩; exact ⟨f.symm d, by rw [hf, RingEquiv.apply_symm_apply]⟩
  haveI halgKL : Algebra.IsAlgebraic k L := by
    constructor; intro d
    have : d = algebraMap k L (f.symm d) := by
      show d = f (f.symm d); rw [RingEquiv.apply_symm_apply]
    rw [this]; exact isAlgebraic_algebraMap _
  have htr : ∀ x : F, @Transcendental k F _ _ ak x ↔ @Transcendental L F _ _ aL x := by
    intro x
    constructor
    · intro hx hxL
      exact hx (IsAlgebraic.restrictScalars k hxL)
    · intro hx hxk
      exact hx (IsAlgebraic.tower_top L hxk)
  obtain ⟨⟨S, hS⟩, ⟨x, hx, halg⟩, hcl⟩ := hF
  refine ⟨⟨S, ?_⟩, ⟨x, (htr x).2 hx, ?_⟩, ?_⟩
  · apply IntermediateField.toSubfield_injective
    rw [closure_eq ak aL hrange, hS]
    ext y; simp
  · have hle : ∀ y ∈ @IntermediateField.adjoin L _ F _ aL {x}, y ∈ @IntermediateField.adjoin k _ F _ ak {x} := by
      intro y hy
      have : y ∈ (@IntermediateField.adjoin L _ F _ aL {x}).toSubfield := hy
      rw [← closure_eq ak aL hrange] at this; exact this
    constructor; intro y
    obtain ⟨P, hP0, hPy⟩ := (halg.isAlgebraic y)
    let φ : @IntermediateField.adjoin L _ F _ aL {x} →+* @IntermediateField.adjoin k _ F _ ak {x} :=
      { toFun := fun z => ⟨z.1, hle z.1 z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨P.map φ, ?_, ?_⟩
    · intro h0; apply hP0
      have hinj : Function.Injective φ := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
      exact Polynomial.map_injective φ hinj (by rw [h0, Polynomial.map_zero])
    · have hc : (algebraMap (@IntermediateField.adjoin k _ F _ ak {x}) F).comp φ =
          algebraMap (@IntermediateField.adjoin L _ F _ aL {x}) F := RingHom.ext fun _ => rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.aeval_def]
      exact hPy
  · intro a ha
    rw [hrange]
    exact hcl a (IsAlgebraic.tower_top L ha)

end PadicSections.G.BaseFunctionField
