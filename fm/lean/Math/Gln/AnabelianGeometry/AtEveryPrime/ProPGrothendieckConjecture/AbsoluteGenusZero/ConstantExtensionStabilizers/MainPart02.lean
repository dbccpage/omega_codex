import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps


noncomputable section

namespace ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem markedGroupConstantExtension_holds_atEveryPrime : MarkedGroupConstantExtensionAtEveryPrime := by
  intro p _ Ω K F Q _ _ _ _ _ _ _ _ _ _ _ ι J M M' C h 𝓘 hp hJ m c' e
  have : CharZero Ω := ι.charZero
  let k := algebraicClosure Ω K
  let k' := algebraicClosure (PadicAlgCl p) F
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Ω _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed Ω
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have i : k' →+* PadicAlgCl p := (IsAlgClosed.lift (R := PadicAlgCl p) (M := PadicAlgCl p) (S := k')).toRingHom
  let ι' : k →+* k' := (J.comp (algebraMap k K)).codRestrict k' fun z => mem_algebraicClosure_iff.2
    ((mem_algebraicClosure_iff.1 z.2).ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  obtain ⟨r, rc, rs, hr⟩ := exists_continuous_surjective_restriction₂ hJ m.1 c' e
  obtain ⟨C', cv, nu⟩ := exists_places_over_cusps hJ m.1 c' e {p} rc rs hr
  have a1 : Continuous (h.comp r) := m.2.1.comp rc
  have a2 : Function.Surjective (h.comp r) := m.2.2.1.comp rs
  have a3 : NuS M' C' {p} ≤ (h.comp r).ker := fun u hu => m.2.2.2.1.ge (nu u hu)
  obtain ⟨-, ⟨T, t, R⟩, -⟩ := ProSigmaSurfaceGroups.res_main _ K M C m.1 {p} Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (TowerLevels₃.curveTower_F0_atEveryPrime p {p} _ K Q M C h hp rfl ⟨i.comp ι'⟩ m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T t R).1 𝓘 m
  obtain ⟨-, ⟨U, u, S⟩, b⟩ := ProSigmaSurfaceGroups.res_main _ F M' C' cv {p} Q _ a1 a2 a3
  have ie : Function.Injective u := u.toRingHom.injective
  choose f hf using fun z => (S.1 (J (t z))).2 fun s hs => by rw [← hr, (R.1 _).1 ⟨z, rfl⟩ _ hs]
  let J1 : T.KK →+* U.KK :=
    { toFun := f
      map_one' := ie (by simp [hf])
      map_mul' := fun x y => ie (by simp [hf])
      map_zero' := ie (by simp [hf])
      map_add' := fun x y => ie (by simp [hf]) }
  have h1 : ∀ z, u (J1 z) = J (t z) := hf
  obtain ⟨ty', sb⟩ := type_and_stabilizers_constant_extension_atEveryPrime hp ⟨i⟩ T U ty ι' J1 (fun c => ie (by rw [h1, t.commutes, u.commutes]; rfl))
    (fun d z => ie (by obtain ⟨s, rfl⟩ := a2 d; rw [S.2, h1, h1, ← hr]; exact congrArg J (R.2 _ z))) fun z hz => by
      have w : CurvesBelowTowersStatements.GeometricFunctionField M' ≤ (adjoin k' (Set.range J1)).map u := by
        have v : M' ≤ ((adjoin k' (Set.range J1)).map u).restrictScalars (PadicAlgCl p) := e ▸ adjoin_le_iff.2 (by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x, rfl⟩ := (R.1 y).2 fun s _ => s.1.commutes ⟨y, hy⟩
          exact ⟨J1 x, subset_adjoin _ _ ⟨x, rfl⟩, h1 x⟩)
        exact adjoin_le_iff.2 v
      obtain ⟨y, hy, q⟩ := w ((b U u S).1.le ⟨z, hz, rfl⟩)
      exact ie q ▸ hy
  obtain ⟨D, hD⟩ := (TowerLevels₃.curveTower_F0_atEveryPrime p {p} _ F Q M' C' _ hp rfl ⟨i⟩ cv a1 a2 a3 U u S).2
    (Subgroup.Normal.map inferInstance _ fun s => ⟨⟨s, algEquiv_mem_geometricGroup_of_isAlgClosed M' s⟩, rfl⟩) ty'
  exact ⟨r, D, hr, sb ▸ hD⟩

end ProPGrothendieck.AbsoluteGenusZero
