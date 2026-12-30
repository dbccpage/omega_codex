import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Pointwise

section TranslatedTowerPlaces

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem towerPlace_stabilizer_eq_map_conj {W W' : towerPlace k L A l S} (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) :
    twStab W' = (twStab W).map (MulAut.conj g).toMonoidHom := by
  ext σ
  constructor
  · intro hσ
    refine ⟨g⁻¹ * σ * g, ?_, ?_⟩
    · intro a
      show (g⁻¹ * σ * g) a ∈ W.1 ↔ a ∈ W.1
      have h1 := hσ (g a)
      rw [h, h] at h1
      have e1 : g.symm (σ (g a)) = (g⁻¹ * σ * g) a := rfl
      have e2 : g.symm (g a) = a := AlgEquiv.symm_apply_apply g a
      rw [e1, e2] at h1
      exact h1
    · show g * (g⁻¹ * σ * g) * g⁻¹ = σ
      group
  · rintro ⟨τ, hτ, rfl⟩
    intro a
    show (g * τ * g⁻¹) a ∈ W'.1 ↔ a ∈ W'.1
    rw [h, h]
    have e1 : g.symm ((g * τ * g⁻¹) a) = τ (g.symm a) := by
      show g.symm (g (τ (g⁻¹ a))) = τ (g.symm a)
      rw [AlgEquiv.symm_apply_apply]; rfl
    rw [e1]
    exact hτ (g.symm a)

theorem towerPlace_comap_eq_of_conj {W W' : towerPlace k L A l S} (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) :
    W'.1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext x
  show algebraMap L _ x ∈ W'.1 ↔ algebraMap L _ x ∈ W.1
  rw [h, AlgEquiv.commutes]

theorem map_conj_map_eq_conj_smul {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E} (al : towerGaloisGroup₂ k L A l S ≃ₜ* F)
    (g : towerGaloisGroup₂ k L A l S) (I : Subgroup (towerGaloisGroup₂ k L A l S)) :
    (I.map (MulAut.conj g).toMonoidHom).map al.toMulEquiv.toMonoidHom =
      MulAut.conj (al g) • I.map al.toMulEquiv.toMonoidHom := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    refine ⟨al τ, ⟨τ, hτ, rfl⟩, ?_⟩
    show al g * al τ * (al g)⁻¹ = al (g * τ * g⁻¹)
    rw [map_mul, map_mul, map_inv]
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    refine ⟨g * τ * g⁻¹, ⟨τ, hτ, rfl⟩, ?_⟩
    show al (g * τ * g⁻¹) = al g * al τ * (al g)⁻¹
    rw [map_mul, map_mul, map_inv]

theorem exists_map_twStab_eq_conj_smul (hB : twBase k L A l) {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E}
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* F) (C : Subgroup F) {W₀ W : towerPlace k L A l S} {f : F}
    (h0 : (twStab W₀).map al.toMulEquiv.toMonoidHom = MulAut.conj f • C)
    (hW : W.1.comap (algebraMap L _) = W₀.1.comap (algebraMap L _)) :
    ∃ y : F, (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj y • C := by
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hB W₀ W hW.symm
  refine ⟨al g * f, ?_⟩
  rw [towerPlace_stabilizer_eq_map_conj g hg, map_conj_map_eq_conj_smul, h0, map_mul, mul_smul]

end TranslatedTowerPlaces

end HR
end G
end PadicSections
