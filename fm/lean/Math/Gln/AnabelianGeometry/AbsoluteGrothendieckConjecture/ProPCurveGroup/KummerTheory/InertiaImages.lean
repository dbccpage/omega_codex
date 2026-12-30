import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CyclicInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isGalois_of_isAlgClosure_charZero₂ (M Ω : Type) [Field M] [CharZero M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] :
    IsGalois M Ω := by
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  infer_instance

theorem inertia_image_finite_pGroup : Pow_Cut p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ ε V hε
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M Ω
  refine ⟨exists_valuationSubring_comap_eq₂ V.1, fun O O' h h' => ?_, fun O γ δ t e m r P _ _ φ hγ hδ ht hP hφ hr hδr => ?_⟩
  · exact valuationSubring_conj_of_isGalois O O' fun x => by rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap, h, h']
  letI : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  haveI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hp : p.Prime := Fact.out
  have hn : 0 < p ^ e := pow_pos hp.pos e
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht.1 hr.symm
  have hγr : γ r = algebraMap k Ω (ε e) * r := hγ.2 t e r ht hr
  have hδr' : δ r = algebraMap k Ω (ε e ^ m) * r := by rw [map_pow]; exact hδr
  obtain ⟨ν, ζ, -, h2, -, h4⟩ := stabiliser_cyclic_mod_open_subgroup hγ.1.1 ht φ.ker (hφ.isOpen_fiber 1) hn hr
  obtain ⟨a, ha1, ha2⟩ := h4 δ hδ.2
  obtain ⟨b, hb1, hb2⟩ := h4 γ hγ.1.2
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at ha1 hb1
  rw [hγr] at hb2
  rw [hδr', eq_of_algebraMap_mul_eq hr0 hb2, ← pow_mul] at ha2
  have h5 := eq_of_algebraMap_mul_eq hr0 ha2
  have h6 : b * m ≡ a [MOD p ^ e] := by
    rw [h2.eq_orderOf]
    exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨_, hn, h2.pow_eq_one⟩).pow_eq_pow_iff_modEq).1 h5
  rw [ha1, hb1, ← pow_mul, pow_eq_pow_iff_modEq]
  exact (h6.of_dvd ((orderOf_dvd_natCard _).trans hP)).symm

end
end AbsoluteGrothendieck.CurveSurfaceGroup
