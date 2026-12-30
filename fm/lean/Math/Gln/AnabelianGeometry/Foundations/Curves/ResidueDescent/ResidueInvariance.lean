import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem co_legendrePointOrZero_algebraMap {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a cx cy : κ} (h : (LegendreAffineCurve a).Nonsingular cx cy) :
    HasAffineCoordinates₂ (LegendrePointOrZero (algebraMap κ L a) (algebraMap κ L cx) (algebraMap κ L cy)) (algebraMap κ L cx) (algebraMap κ L cy) := by
  have hn' := (legendre_nonsingular_algHom_iff a (Algebra.ofId κ L) cx cy).2 (by simpa using h)
  simp only [Algebra.ofId_apply] at hn'
  exact legendrePointOrZero_co hn'

variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_apply_eq_of_comp_eq (hM7 : M7) {F F' F'' : Type} [Field F] [Field F'] [Field F''] [Algebra Ω F] [Algebra Ω F'] [Algebra Ω F'']
    (M'' : GaussModel b F'') (q : F →ₐ[Ω] F') (q₀ : F →ₐ[Ω] F'') {d : ℕ} (e : Fin d → (F' →ₐ[Ω] F''))
    (hek : ∀ k, (e k).comp q = q₀) (hinj : Function.Injective e)
    (hall : ∀ φ : F' →ₐ[Ω] F'', φ.comp q = q₀ → ∃ k, e k = φ) (t₀ : F) (ht : M''.t = q₀ t₀) (a : κ) (x₁ y₁ : F')
    (v : ∀ j, Fin d → PtL a (M''.Fb j)) (hv : ∀ j k, M''.LiftsAffineCoordinates a j (v j k) (e k x₁) (e k y₁)) (cx cy : κ)
    (hcs : (LegendreAffineCurve a).Nonsingular cx cy) (X Y : ∀ j, M''.Fb j)
    (hS : ∀ j, HasAffineCoordinates₂ (∑ k, v j k + LegendrePointOrZero (algebraMap κ (M''.Fb j) a) (algebraMap κ (M''.Fb j) cx) (algebraMap κ (M''.Fb j) cy)) (X j) (Y j))
    (ξ η : F'') (hξ : ∀ j, ξ ∈ M''.V j ∧ M''.red j ξ = X j) (hη : ∀ j, η ∈ M''.V j ∧ M''.red j η = Y j)
    (g : F'' →ₐ[Ω] F'') (hg : g.comp q₀ = q₀) (j : Fin M''.n) :
    g ξ ∈ M''.V j ∧ M''.red j (g ξ) = X j ∧ g η ∈ M''.V j ∧ M''.red j (g η) = Y j := by
  have hgt : M''.t = g M''.t := by
    rw [ht]; exact (congrArg (fun h : F →ₐ[Ω] F'' => h t₀) hg).symm
  obtain ⟨j', hj'⟩ := exists_V_eq_comap M'' M'' g hgt j
  obtain ⟨q', hq', -⟩ := (hM7 l Ω κ F'' b M'' F'' M'' g j).2 j' hj'.symm
  have hmem : ∀ z, z ∈ M''.V j' → g z ∈ M''.V j := by
    intro z hz
    have : z ∈ (M''.V j).comap g.toRingHom := hj' ▸ hz
    exact this
  have hπ : ∀ k, ∃ k', e k' = g.comp (e k) := fun k => hall _ (by rw [AlgHom.comp_assoc, hek, hg])
  choose π hπ using hπ
  have hπi : Function.Injective π := by
    intro k k' h
    have h1 : g.comp (e k) = g.comp (e k') := by rw [← hπ, ← hπ, h]
    apply hinj
    ext z
    exact g.toRingHom.injective (congrArg (fun h : F' →ₐ[Ω] F'' => h z) h1)
  have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 hπi
  have hpv : ∀ k, LegendrePointPushAlgHom a q' (v j' k) = v j (π k) := by
    intro k
    have h1 := legendrePointPushAlgHom_co a q' (hv j' k).2.2
    rw [← hq', ← hq'] at h1
    have e1 : ∀ z, g (e k z) = e (π k) z := fun z => by rw [hπ k]; rfl
    rw [e1, e1] at h1
    exact point_eq_of_co_of_co h1 (hv j (π k)).2.2
  have hpc : LegendrePointPushAlgHom a q' (LegendrePointOrZero (algebraMap κ (M''.Fb j') a) (algebraMap κ (M''.Fb j') cx) (algebraMap κ (M''.Fb j') cy))
      = LegendrePointOrZero (algebraMap κ (M''.Fb j) a) (algebraMap κ (M''.Fb j) cx) (algebraMap κ (M''.Fb j) cy) := by
    have h1 := legendrePointPushAlgHom_co a q' (co_legendrePointOrZero_algebraMap (L := M''.Fb j') hcs)
    rw [AlgHom.commutes, AlgHom.commutes] at h1
    exact point_eq_of_co_of_co h1 (co_legendrePointOrZero_algebraMap hcs)
  have hpS := legendrePointPushAlgHom_co a q' (hS j')
  rw [map_add, map_sum, hpc] at hpS
  simp only [hpv] at hpS
  rw [hπb.sum_comp (fun k => v j k)] at hpS
  obtain ⟨eX, eY⟩ := co_coords_unique (hS j) hpS
  refine ⟨hmem _ (hξ j').1, ?_, hmem _ (hη j').1, ?_⟩
  · rw [hq', (hξ j').2, eX]
  · rw [hq', (hη j').2, eY]
end PadicSections.G.LocalCurveModels
