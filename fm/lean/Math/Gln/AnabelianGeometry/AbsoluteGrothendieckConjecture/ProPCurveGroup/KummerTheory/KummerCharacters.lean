import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaOnRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.LagrangeResolvent

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem kummer_characters : Kch_Cut p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ ε e hε
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M Ω
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  letI : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  haveI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ e := pow_pos hp.pos e
  have : NeZero (p ^ e) := ⟨hN.ne'⟩
  have hε1 := (hε e).1
  have hroot : ∀ {f : M} {r : Ω}, f ≠ 0 → r ^ p ^ e = algebraMap M Ω f → r ≠ 0 := by
    rintro f r hf hr rfl
    rw [zero_pow hN.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 hf hr.symm
  refine ⟨fun f hf => ?_, fun χ hχ => ?_⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω f) hN
    obtain ⟨χ, h1, h2⟩ := exists_kummer_character₂ hN hε1 (hroot hf hr) (fun γ => by rw [hr, AlgEquiv.commutes])
    refine ⟨χ, h1, fun V O γ => ⟨fun hγ => h2 γ _ (canonicalGenerator_apply_root p hγ hf hr), fun hγ hd => ?_⟩⟩
    rw [h2 γ 0 (by rw [inertia_fixes_root_of_dvd_ord hγ.1 hγ.2 hN hf (by exact_mod_cast hd) hr, zpow_zero, one_mul])]
    simp
  · have hx : (algebraMap k M (ε e)) ^ p ^ e = 1 := by rw [← map_pow, hε1.pow_eq_one, map_one]
    obtain ⟨r, hr0, hr⟩ := exists_galois_eigenvector χ (hχ.isOpen_fiber 1)
      (fun c => algebraMap k M (ε e) ^ (Multiplicative.toAdd c).val)
      (fun c => pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap k M).injective).2 (hε1.ne_zero hN.ne')))
      (fun c d => by rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hx])
    have hfix : ∀ γ : Ω ≃ₐ[M] Ω, γ (r ^ p ^ e) = r ^ p ^ e := fun γ => by
      rw [map_pow, hr γ, mul_pow, ← map_pow, ← pow_mul, pow_mul', hx, one_pow, map_one, one_mul]
    obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
    have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero] at hf; exact pow_ne_zero _ hr0 hf.symm
    refine ⟨f, hf0, fun V O γ hγ => ?_⟩
    have h1 := canonicalGenerator_apply_root p hγ hf0 hf.symm
    rw [hr γ] at h1
    have h2 : algebraMap k Ω (ε e) ^ (((Multiplicative.toAdd (χ γ)).val : ℕ) : ℤ) =
        algebraMap k Ω (ε e) ^ ord V f := by
      refine mul_right_cancel₀ hr0 ?_
      rw [zpow_natCast, ← h1, map_pow, IsScalarTower.algebraMap_apply k M Ω]
    have h3 := intCast_zmod_eq_of_primitiveRoot_zpow_eq hN hε1 h2
    rw [← h3]
    simp

end
end AbsoluteGrothendieck.CurveSurfaceGroup
