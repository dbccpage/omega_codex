import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.FunctionFields
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PicardMap
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

namespace PadicSections.G.FixedFieldEquivMap

open PadicSections.B PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.FunctionFieldTransport PadicSections.G.DivisorClassMap

variable {K k X₁ X₂ G : Type} [Field K] [Field k] [Algebra K k] [Field X₁] [Field X₂]
  [Algebra k X₁] [Algebra k X₂] [Group G]
variable (φ : X₂ ≃+* X₁) (σ : k ≃+* k) (hφ : ∀ c, φ (algebraMap k X₂ c) = algebraMap k X₁ (σ c))
  (ρ₁ : G →* RingAut X₁) (ρ₂ : G →* RingAut X₂) (hρ : ∀ g x, ρ₁ g (φ x) = φ (ρ₂ g x))

include hρ in
theorem mem_fixedField_iff_map_mem (N : Subgroup G) (x : X₂) : x ∈ Fxd ρ₂ N ↔ φ x ∈ Fxd ρ₁ N := by
  constructor
  · intro hx g hg; rw [hρ, hx g hg]
  · intro hx g hg; apply φ.injective; rw [← hρ, hx g hg]

include hφ hρ in
theorem mem_fixedField_iff_map_mem₂ (N : Subgroup G) (x : X₂) : x ∈ fx k ρ₂ N ↔ φ x ∈ fx k ρ₁ N := by
  constructor
  · intro hx
    have := adj_map φ σ hφ (Fxd ρ₂ N) x hx
    refine IntermediateField.adjoin.mono k _ _ ?_ this
    rintro _ ⟨y, hy, rfl⟩; exact (mem_fixedField_iff_map_mem φ ρ₁ ρ₂ hρ N y).1 hy
  · intro hx
    have := adj_map φ.symm σ.symm (he_symm φ σ hφ) (Fxd ρ₁ N) (φ x) hx
    rw [RingEquiv.symm_apply_apply] at this
    refine IntermediateField.adjoin.mono k _ _ ?_ this
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_fixedField_iff_map_mem φ ρ₁ ρ₂ hρ, RingEquiv.apply_symm_apply]; exact hy

def eF (N : Subgroup G) : fx k ρ₂ N ≃+* fx k ρ₁ N where
  toFun z := ⟨φ z.1, (mem_fixedField_iff_map_mem₂ φ σ hφ ρ₁ ρ₂ hρ N _).1 z.2⟩
  invFun w := ⟨φ.symm w.1, (mem_fixedField_iff_map_mem₂ φ σ hφ ρ₁ ρ₂ hρ N _).2 (by simpa using w.2)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

theorem fixedFieldEquiv_val (N : Subgroup G) (z : fx k ρ₂ N) : (eF φ σ hφ ρ₁ ρ₂ hρ N z).1 = φ z.1 := rfl

theorem eF_algebraMap (N : Subgroup G) (c : k) :
    eF φ σ hφ ρ₁ ρ₂ hρ N (algebraMap k _ c) = algebraMap k _ (σ c) := by
  apply Subtype.ext
  rw [fixedFieldEquiv_val, IntermediateField.coe_algebraMap_apply, IntermediateField.coe_algebraMap_apply, hφ]

include hρ in
theorem sab_eq_sab_image (d : G →* (k ≃ₐ[K] k)) (J : Set X₂) : Sab d ρ₂ J = Sab d ρ₁ (φ '' J) := by
  ext g
  simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap,
    MulAction.mem_stabilizer_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (forall₂_congr fun x _ => ?_)
  change ρ₂ g x = x ↔ ρ₁ g (φ x) = φ x
  rw [hρ]; exact ⟨fun h => by rw [h], fun h => φ.injective h⟩

end PadicSections.G.FixedFieldEquivMap
