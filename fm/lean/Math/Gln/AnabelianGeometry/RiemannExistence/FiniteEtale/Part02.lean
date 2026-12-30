import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

section BRaux

variable {n : ℕ} (h : MvPolynomial (Fin n) ℂ)

theorem brAux_comp_eq (φ : Pts (Localization.Away h)) (p : MvPolynomial (Fin n) ℂ) :
    φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) p) =
      eval (fun i => φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i))) p := by
  have key : (φ.hom.comp (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin n) ℂ) (Localization.Away h))) =
      aeval (fun i => φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have := congrArg (fun ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => ψ p) key
  simpa [MvPolynomial.coe_aeval_eq_eval] using this

def brAux_coord (φ : Pts (Localization.Away h)) : NonvanishingLocus₃ h :=
  ⟨fun i => φ.hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)), by
    show eval _ h ≠ 0
    rw [← brAux_comp_eq]
    exact ((IsLocalization.Away.algebraMap_isUnit h).map φ.hom).ne_zero⟩

theorem brAux_unit (w : NonvanishingLocus₃ h) : ∀ y : Submonoid.powers h,
    IsUnit ((aeval (w : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) (y : MvPolynomial (Fin n) ℂ)) := by
  rintro ⟨y, N, rfl⟩
  have hw : eval (w : Fin n → ℂ) h ≠ 0 := w.2
  simp only [map_pow]
  exact IsUnit.pow _ (isUnit_iff_ne_zero.2 (by exact hw))

def brAux_pt (w : NonvanishingLocus₃ h) : Pts (Localization.Away h) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := (Localization.Away h)) (brAux_unit h w)

theorem brAux_pt_alg (w : NonvanishingLocus₃ h) (p : MvPolynomial (Fin n) ℂ) :
    (brAux_pt h w).hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) p) = eval (w : Fin n → ℂ) p := by
  show (IsLocalization.liftAlgHom (M := Submonoid.powers h) (S := (Localization.Away h)) (brAux_unit h w))
    (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) p) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  simp [MvPolynomial.coe_aeval_eq_eval]

theorem brAux_left (φ : Pts (Localization.Away h)) : brAux_pt h (brAux_coord h φ) = φ := by
  show (brAux_pt h (brAux_coord h φ)).hom = φ.hom
  apply IsLocalization.algHom_ext (Submonoid.powers h)
  apply MvPolynomial.algHom_ext
  intro i
  show (brAux_pt h (brAux_coord h φ)).hom (algebraMap _ (Localization.Away h) (X i)) = φ.hom (algebraMap _ (Localization.Away h) (X i))
  rw [brAux_pt_alg, eval_X]
  rfl

theorem brAux_right (w : NonvanishingLocus₃ h) : brAux_coord h (brAux_pt h w) = w := by
  apply Subtype.ext
  funext i
  show (brAux_pt h w).hom (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) (X i)) = (w : Fin n → ℂ) i
  rw [brAux_pt_alg]
  simp

theorem brAux_coord_cont : Continuous (brAux_coord h) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => Pts.continuous_eval _

theorem brAux_pt_cont : Continuous (brAux_pt h) := by
  apply continuous_induced_rng.2
  show Continuous (fun w : NonvanishingLocus₃ h => fun a : (Localization.Away h) => (brAux_pt h w).hom a)
  apply continuous_pi
  intro a
  obtain ⟨⟨p, ⟨_, N, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers h) a
  have hval : ∀ w : NonvanishingLocus₃ h, (brAux_pt h w).hom a =
      eval (w : Fin n → ℂ) p / eval (w : Fin n → ℂ) h ^ N := by
    intro w
    have hw : eval (w : Fin n → ℂ) h ≠ 0 := w.2
    have e1 := congrArg (fun x => (brAux_pt h w).hom x) hp
    simp only [map_mul] at e1
    change (brAux_pt h w).hom a * (brAux_pt h w).hom (algebraMap _ (Localization.Away h) (h ^ N)) =
      (brAux_pt h w).hom (algebraMap _ (Localization.Away h) p) at e1
    rw [brAux_pt_alg, brAux_pt_alg, map_pow] at e1
    rw [eq_div_iff (pow_ne_zero _ hw)]
    exact e1
  refine Continuous.congr ?_ (fun w => (hval w).symm)
  apply Continuous.div
  · exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val
  · exact ((MvPolynomial.continuous_eval h).comp continuous_subtype_val).pow N
  · intro w; exact pow_ne_zero _ w.2

end BRaux

theorem finiteEtale_lemma1 : BR := by
  intro n h _hh
  refine ⟨Homeomorph.mk ⟨brAux_coord h, brAux_pt h, brAux_left h, brAux_right h⟩
    (brAux_coord_cont h) (brAux_pt_cont h), ?_⟩
  intro φ i
  rfl

end NonPolarizableAndCovers

end
