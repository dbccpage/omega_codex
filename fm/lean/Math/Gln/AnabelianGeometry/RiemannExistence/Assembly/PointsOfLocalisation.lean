import Gln.AnabelianGeometry.RiemannExistence.IntermediateStatements

noncomputable section

namespace NonPolarizableAndCovers

section PointsOfLocalization

variable {A A' : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [Algebra A A']
  [IsScalarTower ℂ A A'] (g : A) [IsLocalization.Away g A']

theorem res_hom_apply_eq_hom_algebraMap (ψ : Pts A') (a : A) :
    (Pts.res ψ : Pts A).hom a = ψ.hom (algebraMap A A' a) := rfl

theorem res_hom_ne_zero_of_away (ψ : Pts A') : (Pts.res ψ : Pts A).hom g ≠ 0 := by
  rw [res_hom_apply_eq_hom_algebraMap]
  exact ((IsLocalization.Away.algebraMap_isUnit g).map ψ.hom).ne_zero

theorem hom_ne_zero_of_mem_powers (φ : Pts A) (hφ : φ.hom g ≠ 0) (s : Submonoid.powers g) :
    φ.hom (s : A) ≠ 0 := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  rw [← hn, map_pow]
  exact pow_ne_zero n hφ

theorem isUnit_hom_of_mem_powers (φ : Pts A) (hφ : φ.hom g ≠ 0) :
    ∀ y : Submonoid.powers g, IsUnit ((φ.hom : A →+* ℂ) y) :=
  fun y => isUnit_iff_ne_zero.2 (hom_ne_zero_of_mem_powers g φ hφ y)

def pointAwayLift (φ : Pts A) (hφ : φ.hom g ≠ 0) : Pts A' :=
  AlgHom.mk (IsLocalization.lift (M := Submonoid.powers g) (S := A') (isUnit_hom_of_mem_powers g φ hφ)) (fun c => by
    show IsLocalization.lift (M := Submonoid.powers g) (S := A') (isUnit_hom_of_mem_powers g φ hφ)
      (algebraMap ℂ A' c) = algebraMap ℂ ℂ c
    rw [IsScalarTower.algebraMap_apply ℂ A A' c, IsLocalization.lift_eq]
    exact φ.hom.commutes c)

theorem pointAwayLift_apply (φ : Pts A) (hφ : φ.hom g ≠ 0) (x : A') :
    (pointAwayLift (A' := A') g φ hφ).hom x =
      IsLocalization.lift (M := Submonoid.powers g) (S := A') (isUnit_hom_of_mem_powers g φ hφ) x := rfl

def pointsAwayEquiv : Pts A' ≃ {φ : Pts A // φ.hom g ≠ 0} where
  toFun ψ := ⟨Pts.res ψ, res_hom_ne_zero_of_away g ψ⟩
  invFun φ := pointAwayLift g φ.1 φ.2
  left_inv ψ := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext a
    show IsLocalization.lift (M := Submonoid.powers g) (S := A') _ (algebraMap A A' a) =
      ψ.hom (algebraMap A A' a)
    rw [IsLocalization.lift_eq]
    rfl
  right_inv φ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro a
    show IsLocalization.lift (M := Submonoid.powers g) (S := A') _ (algebraMap A A' a) = φ.1.hom a
    rw [IsLocalization.lift_eq]
    rfl

theorem continuous_pointAwayLift :
    Continuous (fun φ : {φ : Pts A // φ.hom g ≠ 0} => (pointAwayLift (A' := A') g φ.1 φ.2 : Pts A')) := by
  refine continuous_induced_rng.2 (continuous_pi fun a' => ?_)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) a'
  have key : ∀ φ : {φ : Pts A // φ.hom g ≠ 0},
      (pointAwayLift (A' := A') g φ.1 φ.2).hom (IsLocalization.mk' A' a s) =
        φ.1.hom a / φ.1.hom (s : A) := by
    intro φ
    rw [pointAwayLift_apply, IsLocalization.lift_mk'_spec]
    show φ.1.hom a = φ.1.hom (s : A) * (φ.1.hom a / φ.1.hom (s : A))
    field_simp [hom_ne_zero_of_mem_powers g φ.1 φ.2 s]
  have hc : Continuous (fun φ : {φ : Pts A // φ.hom g ≠ 0} => φ.1.hom a / φ.1.hom (s : A)) :=
    ((Pts.continuous_eval a).comp continuous_subtype_val).div
      ((Pts.continuous_eval (s : A)).comp continuous_subtype_val) fun φ => hom_ne_zero_of_mem_powers g φ.1 φ.2 s
  convert hc using 1
  funext φ
  exact key φ

def pointsAwayHomeomorph : Pts A' ≃ₜ {φ : Pts A // φ.hom g ≠ 0} where
  toEquiv := pointsAwayEquiv g
  continuous_toFun := Pts.continuous_res.subtype_mk _
  continuous_invFun := continuous_pointAwayLift g

end PointsOfLocalization

theorem points_localization_away_homeomorph : RiemannExistenceDef3 := by
  intro A A' _ _ _ _ _ _ g _
  exact ⟨pointsAwayHomeomorph g, fun ψ => rfl⟩

end NonPolarizableAndCovers

end
