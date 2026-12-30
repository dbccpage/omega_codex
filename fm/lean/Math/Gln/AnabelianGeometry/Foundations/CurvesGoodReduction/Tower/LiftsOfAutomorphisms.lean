import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.SectionsActionCocycle
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.ActionAndCocycle

noncomputable section

namespace PadicSections
namespace V

variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

theorem TowSecKeep_lifts_symm {τ : AlgebraicClosure L ≃+* AlgebraicClosure L}
    {s : TowerField₂ L F E p ≃+* TowerField₂ L F E p} (h : TowLifts (FL := FL) p τ s) :
    TowLifts (FL := FL) p τ.symm s.symm := by
  refine ⟨fun c => ?_, fun a => ?_⟩
  · rw [RingEquiv.symm_apply_eq, h.1, RingEquiv.apply_symm_apply]
  · rw [RingEquiv.symm_apply_eq, h.2]

theorem TowSecKeep_keep (hH : TowHyp L FL F E) {τ : AlgebraicClosure L ≃+* AlgebraicClosure L}
    {s : TowerField₂ L F E p ≃+* TowerField₂ L F E p} (h : TowLifts (FL := FL) p τ s) : K.LiftFamilyAction.Keep s := by
  intro a
  let K : Subfield F :=
    ((algebraMap F (TowerField₂ L F E p)).fieldRange).comap (s.toRingHom.comp (algebraMap F (TowerField₂ L F E p)))
  have hK : ∀ z : F, z ∈ K ↔ ∃ b : F, s (algebraMap F (TowerField₂ L F E p) z) = algebraMap F (TowerField₂ L F E p) b := by
    intro z
    simp only [K, Subfield.mem_comap, RingHom.mem_fieldRange, RingHom.coe_comp,
      Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩
  let K' : IntermediateField (AlgebraicClosure L) F := K.toIntermediateField (fun c => (hK _).2 ⟨_, h.1 c⟩)
  have hle : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨b, rfl⟩
    exact (hK _).2 ⟨_, h.2 b⟩
  rw [hH.gen] at hle
  exact (hK a).1 (hle (IntermediateField.mem_top (x := a)))

theorem TowSecKeep_agree (hH : TowHyp L FL F E) {τ : AlgebraicClosure L ≃+* AlgebraicClosure L}
    {s t : TowerField₂ L F E p ≃+* TowerField₂ L F E p} (hs : TowLifts (FL := FL) p τ s)
    (ht : TowLifts (FL := FL) p τ t) (a : F) :
    s (algebraMap F (TowerField₂ L F E p) a) = t (algebraMap F (TowerField₂ L F E p) a) := by
  let K : Subfield F := (s.toRingHom.comp (algebraMap F (TowerField₂ L F E p))).eqLocusField
    (t.toRingHom.comp (algebraMap F (TowerField₂ L F E p)))
  have hK : ∀ z : F, z ∈ K ↔ s (algebraMap F (TowerField₂ L F E p) z) = t (algebraMap F (TowerField₂ L F E p) z) :=
    fun z => Iff.rfl
  let K' : IntermediateField (AlgebraicClosure L) F :=
    K.toIntermediateField (fun c => (hK _).2 (by
      have h1 := hs.1 c
      have h2 := ht.1 c
      unfold ConstantInTowerField at h1 h2
      rw [h1, h2]))
  have hle : IntermediateField.adjoin (AlgebraicClosure L) (Set.range (algebraMap FL F)) ≤ K' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨b, rfl⟩
    refine (hK _).2 ?_
    have h1 := hs.2 b
    have h2 := ht.2 b
    unfold TowIn at h1 h2
    rw [h1, h2]
  rw [hH.gen] at hle
  exact (hK a).1 (hle (IntermediateField.mem_top (x := a)))

variable {Γ : Type} [Group Γ]

def TowSecKeep_act (hH : TowHyp L FL F E) (τ : Γ → (AlgebraicClosure L ≃+* AlgebraicClosure L))
    (s₀ : Γ →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (h : ∀ γ, TowLifts (FL := FL) p (τ γ) (s₀ γ)) :
    Γ →* MulAut (TowGrp L F E p) where
  toFun γ := K.LiftConjugationCocycle.conjAut (s₀ γ) (TowSecKeep_keep hH (h γ))
    (TowSecKeep_keep hH (TowSecKeep_lifts_symm (h γ)))
  map_one' := by
    refine MulEquiv.ext fun φ => AlgEquiv.ext fun a => ?_
    rw [K.LiftConjugationCocycle.conjAut_apply, map_one]
    rfl
  map_mul' γ δ := by
    refine MulEquiv.ext fun φ => AlgEquiv.ext fun a => ?_
    rw [K.LiftConjugationCocycle.conjAut_apply, map_mul]
    rfl

theorem TowSecKeep_act_by (hH : TowHyp L FL F E) (τ : Γ → (AlgebraicClosure L ≃+* AlgebraicClosure L))
    (s₀ : Γ →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (h : ∀ γ, TowLifts (FL := FL) p (τ γ) (s₀ γ)) :
    K.S3ActBy s₀ (TowSecKeep_act hH τ s₀ h) := fun _ _ _ => rfl

def TowerLiftCocycle (hH : TowHyp L FL F E) (τ : Γ → (AlgebraicClosure L ≃+* AlgebraicClosure L))
    (s₀ s : Γ →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (h₀ : ∀ γ, TowLifts (FL := FL) p (τ γ) (s₀ γ))
    (h : ∀ γ, TowLifts (FL := FL) p (τ γ) (s γ)) (γ : Γ) : TowGrp L F E p :=
  AlgEquiv.ofRingEquiv (f := (s₀ γ).symm.trans (s γ)) (fun a => by
    obtain ⟨b, hb⟩ := TowSecKeep_keep hH (TowSecKeep_lifts_symm (h₀ γ)) a
    change s γ ((s₀ γ).symm (algebraMap F (TowerField₂ L F E p) a)) = _
    rw [hb, TowSecKeep_agree hH (h γ) (h₀ γ), ← hb, RingEquiv.apply_symm_apply])

theorem towerLiftCocycle_of (hH : TowHyp L FL F E) (τ : Γ → (AlgebraicClosure L ≃+* AlgebraicClosure L))
    (s₀ s : Γ →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (h₀ : ∀ γ, TowLifts (FL := FL) p (τ γ) (s₀ γ))
    (h : ∀ γ, TowLifts (FL := FL) p (τ γ) (s γ)) :
    K.IsSectionCocycle s₀ s (TowerLiftCocycle hH τ s₀ s h₀ h) := fun _ _ => rfl

end V
end PadicSections

end
