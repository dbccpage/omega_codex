import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.GaussValuationComap
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExtensionAlongEmbedding
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section P
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_V_eq_comap {F' F'' : Type} [Field F'] [Field F''] [Algebra Ω F'] [Algebra Ω F'']
    (M' : GaussModel b F') (M'' : GaussModel b F'') (f : F' →ₐ[Ω] F'') (h : M''.t = f M'.t) (j : Fin M''.n) :
    ∃ i', M'.V i' = (M''.V j).comap f.toRingHom := by
  have h1 : LiesOverGaussPoint₂ b M''.t (M''.V j) := (M''.ff.2.2.2 _).2 ⟨j, rfl⟩
  rw [h, gs_map_iff_gs_comap] at h1
  exact (M'.ff.2.2.2 _).1 h1

theorem exists_comap_eq_V {F F'' : Type} [Field F] [Field F''] [Algebra Ω F] [Algebra Ω F'']
    (M : GaussModel b F) (M'' : GaussModel b F'') (f : F →ₐ[Ω] F'') (h : M''.t = f M.t) (i : Fin M.n) :
    ∃ j, (M''.V j).comap f.toRingHom = M.V i := by
  obtain ⟨W, hW⟩ := PadicSections.G.ValuationSubringExtendsAlongEmbedding.exists_comap_eq f.toRingHom (M.V i)
  have h1 : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
  rw [← hW, ← gs_map_iff_gs_comap, ← h] at h1
  obtain ⟨j, hj⟩ := (M''.ff.2.2.2 _).1 h1
  exact ⟨j, by rw [hj, hW]⟩
end P

section Q
variable {κ : Type} [Field κ]

def LegendrePointOrZero {L : Type} [Field L] (a x y : L) : Pt a :=
  if h : (LegendreAffineCurve a).Nonsingular x y then WeierstrassCurve.Affine.Point.some x y h else 0

theorem legendrePointOrZero_co {L : Type} [Field L] {a x y : L} (h : (LegendreAffineCurve a).Nonsingular x y) : HasAffineCoordinates₂ (LegendrePointOrZero a x y) x y :=
  ⟨h, by rw [LegendrePointOrZero, dif_pos h]⟩

theorem co_coords_unique {L : Type} [Field L] {a x y x' y' : L} {P : Pt a} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, e⟩ := h'
  simpa using e

theorem ne_zero_of_co {L : Type} [Field L] {a x y : L} {P : Pt a} (h : HasAffineCoordinates₂ P x y) : P ≠ 0 := by
  obtain ⟨h1, rfl⟩ := h
  exact WeierstrassCurve.Affine.Point.some_ne_zero h1

theorem exists_co_of_ne_zero {L : Type} [Field L] {a : L} {P : Pt a} (h : P ≠ 0) : ∃ x y, HasAffineCoordinates₂ P x y := by
  cases P with
  | zero => exact absurd rfl h
  | some x y hn => exact ⟨x, y, hn, rfl⟩

theorem affine_baseChange_legendre (a : κ) (K : Type) [Field K] [Algebra κ K] :
    WeierstrassCurve.Affine.baseChange (LegendreAffineCurve a) K = LegendreAffineCurve (algebraMap κ K a) := by
  ext <;> simp [LegendreAffineCurve, WeierstrassCurve.Affine.baseChange, WeierstrassCurve.Affine.map, WeierstrassCurve.map]

def AffinePointCastEquiv {K : Type} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

theorem affinePointCastEquiv_some {K : Type} [Field K] {W₁ W₂ : WeierstrassCurve.Affine K} (h : W₁ = W₂) {x y : K} (hn : W₁.Nonsingular x y) :
    AffinePointCastEquiv h (WeierstrassCurve.Affine.Point.some x y hn) = WeierstrassCurve.Affine.Point.some x y (h ▸ hn) := by
  subst h; rfl

def LegendrePointPushAlgHom (a : κ) {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra κ L] (φ : K →ₐ[κ] L) : PtL a K →+ PtL a L :=
  (AffinePointCastEquiv (affine_baseChange_legendre a L)).toAddMonoidHom.comp
    ((WeierstrassCurve.Affine.Point.map (W' := LegendreAffineCurve a) φ).comp (AffinePointCastEquiv (affine_baseChange_legendre a K)).symm.toAddMonoidHom)

theorem affine_map_legendre_algHom (a : κ) {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra κ L] (φ : K →ₐ[κ] L) :
    WeierstrassCurve.Affine.map (LegendreAffineCurve (algebraMap κ K a)) φ.toRingHom = LegendreAffineCurve (algebraMap κ L a) := by
  ext <;> simp [LegendreAffineCurve, WeierstrassCurve.Affine.map, WeierstrassCurve.map]

theorem legendre_nonsingular_algHom_iff (a : κ) {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra κ L] (φ : K →ₐ[κ] L) (x y : K) :
    (LegendreAffineCurve (algebraMap κ L a)).Nonsingular (φ x) (φ y) ↔ (LegendreAffineCurve (algebraMap κ K a)).Nonsingular x y := by
  rw [← affine_map_legendre_algHom a φ]
  exact WeierstrassCurve.Affine.map_nonsingular _ φ.toRingHom.injective x y

theorem legendrePointPushAlgHom_co (a : κ) {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra κ L] (φ : K →ₐ[κ] L)
    {P : PtL a K} {x y : K} (h : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (LegendrePointPushAlgHom a φ P) (φ x) (φ y) := by
  obtain ⟨hn, rfl⟩ := h
  refine ⟨(legendre_nonsingular_algHom_iff a φ x y).2 hn, ?_⟩
  have hn' : (WeierstrassCurve.Affine.baseChange (LegendreAffineCurve a) K).Nonsingular x y := (affine_baseChange_legendre a K) ▸ hn
  have e1 : (AffinePointCastEquiv (affine_baseChange_legendre a K)).symm (WeierstrassCurve.Affine.Point.some x y hn) =
      WeierstrassCurve.Affine.Point.some x y hn' := by
    rw [AddEquiv.symm_apply_eq, affinePointCastEquiv_some]
  simp only [LegendrePointPushAlgHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e1,
    WeierstrassCurve.Affine.Point.map_some, affinePointCastEquiv_some]
end Q
end PadicSections.G.LocalCurveModels
