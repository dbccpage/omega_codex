import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.WeilFormDivisor
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem riemann_roch_exists_canonical_divisor {γ : ℤ} (hγ : IsRiemannGenus k F γ) :
    ∃ K : Dv k F, ∀ D : Dv k F, (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - γ := by
  obtain ⟨ω, K, h0, hK, hm⟩ := rc_max hγ
  refine ⟨K, fun D => ?_⟩
  let Φ : F →ₗ[k] (functionFieldAdeles k F →ₗ[k] k) :=
    { toFun := fun a => ω.comp (rc_mul a)
      map_add' := fun a b => LinearMap.ext fun α => by
        show ω (rc_mul (a + b) α) = ω (rc_mul a α) + ω (rc_mul b α)
        rw [rc_mul_add, map_add]
      map_smul' := fun c a => LinearMap.ext fun α => by
        show ω (rc_mul (c • a) α) = c * ω (rc_mul a α)
        rw [rc_mul_smul, map_smul, smul_eq_mul] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact rc_inj h0 fun α => LinearMap.congr_fun ha α
  have hmap : Submodule.map Φ (RiemannRochSubmodule₅ (K - D)) = weilForms₂ D := by
    ext ω'
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [sub_eq_add_neg] at ha
      have := rc_comp_mem hK ha
      rwa [neg_neg] at this
    · exact fun h => rc_onto hγ h0 hK hm h
  have h1 := (Submodule.equivMapOfInjective Φ hinj (RiemannRochSubmodule₅ (K - D))).finrank_eq
  rw [hmap, ← riemannRochDim_eq_finrank] at h1
  have h2 := (rc_dim hγ D).2
  omega

end

theorem curveRiemannRoch_holds : RiemannRochFunctionField := fun _ _ _ _ _ _ _ _ _ _ hg => riemann_roch_exists_canonical_divisor hg

end AbsoluteGrothendieck.PicTorsionPairing
