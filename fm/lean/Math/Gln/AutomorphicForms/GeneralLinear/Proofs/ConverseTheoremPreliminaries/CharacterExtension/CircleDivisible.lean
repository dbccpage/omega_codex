import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Mathlib.Algebra.Category.Grp.Injective

noncomputable section
namespace GeneralLinearForms.Proofs₂.CircleDivisible

open GeneralLinearForms.ConverseTheoremPreliminaries

noncomputable instance divC : DivisibleBy (Additive Circle) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn z => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (Additive.toMul z)
    refine ⟨Circle.expHom (t / n), ?_⟩
    show n • Circle.expHom (t / n) = z
    rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
    show Additive.ofMul (Circle.exp t) = z
    rw [ht]; rfl

theorem main : UnitaryCharacterExtension₂ := by
  intro A _ U V f hf
  let φ : U →* A ⧸ V := (QuotientGroup.mk' V).comp U.subtype
  have hk : φ.ker ≤ f.ker := fun x hx => by
    rw [MonoidHom.mem_ker] at hx ⊢
    exact hf x ((QuotientGroup.eq_one_iff _).1 hx)
  let g0 : U ⧸ φ.ker →* Circle := QuotientGroup.lift φ.ker f hk
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    (MonoidHom.toAdditive (QuotientGroup.kerLift φ)) (QuotientGroup.kerLift_injective φ)
    (MonoidHom.toAdditive g0)
  refine ⟨(MonoidHom.toAdditive.symm h).comp (QuotientGroup.mk' V), fun x => ?_, fun x hx => ?_⟩
  · exact DFunLike.congr_fun hh (Additive.ofMul (QuotientGroup.mk x))
  · show Additive.toMul (h (Additive.ofMul (QuotientGroup.mk x))) = 1
    rw [(QuotientGroup.eq_one_iff x).2 hx, ofMul_one, map_zero, toMul_zero]

end GeneralLinearForms.Proofs₂.CircleDivisible
