import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
  {l n : ℕ} {S : Fin n → HPlace k₁ L}

namespace GrdOne2R4HeartGalB

variable {N : IntermediateField L (twT k₁ L A l (Set.range S))}
  {K : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))}

theorem stab (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ : σ ∈ grdOneH N) (x : twT k₁ L A l (Set.range S))
    (hx : x ∈ IntermediateField.fixedField K) : σ x ∈ IntermediateField.fixedField K := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro k hk
  have hk' : σ⁻¹ * k * σ⁻¹⁻¹ ∈ K := hn σ⁻¹ (inv_mem hσ) k hk
  rw [inv_inv] at hk'
  have := hx _ hk'
  have e : k (σ x) = σ ((σ⁻¹ * k * σ) x) := by
    simp [AlgEquiv.mul_apply]
  rw [e, this]

def res (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : grdOneH N) : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h where
  toFun x := ⟨(σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) x, stab hn σ σ.2 x x.2⟩
  invFun x := ⟨(σ : towerGaloisGroup₂ k₁ L A l (Set.range S))⁻¹ x, stab hn _ (inv_mem σ.2) x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp
  commutes' c := by
    apply Subtype.ext
    have hc := (IntermediateField.mem_fixingSubgroup_iff _ _).1 σ.2 (c : twT k₁ L A l (Set.range S)) c.2
    exact hc

theorem res_apply (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : grdOneH N) (x : IntermediateField.extendScalars h) :
    ((res h hn σ x : IntermediateField.extendScalars h) : twT k₁ L A l (Set.range S)) =
      (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) x := rfl

def resHom (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) :
    grdOneH N →* (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) where
  toFun := res h hn
  map_one' := by ext; rfl
  map_mul' σ τ := by ext; rfl


theorem resHom_surj (h : N ≤ IntermediateField.fixedField K)
    (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) : Function.Surjective (resHom h hn) := by
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  haveI : Normal N (twT k₁ L A l (Set.range S)) := Normal.tower_top_of_normal L N _
  intro τ
  let τ0 := τ.liftNormal (twT k₁ L A l (Set.range S))
  let σ : towerGaloisGroup₂ k₁ L A l (Set.range S) := τ0.restrictScalars L
  have hσ : σ ∈ grdOneH N := by
    rw [grdOneH, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact τ0.commutes ⟨x, hx⟩
  refine ⟨⟨σ, hσ⟩, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have := AlgEquiv.liftNormal_commutes τ (twT k₁ L A l (Set.range S)) x
  exact this

theorem resHom_ker (h : N ≤ IntermediateField.fixedField K)
    (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) (hcl : IsClosed (K : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))) :
    (resHom h hn).ker = K.subgroupOf (grdOneH N) := by
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h1
    have e := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    change (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) ∈ (⟨K, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))).1
    rw [← e, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := congrArg (fun f : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h =>
      ((f ⟨x, hx⟩ : IntermediateField.extendScalars h) : twT k₁ L A l (Set.range S))) h1
    exact this
  · intro hk
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (IntermediateField.mem_fixedField_iff _ _).1 x.2 _ hk

theorem card_aut (h : N ≤ IntermediateField.fixedField K)
    (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) (hcl : IsClosed (K : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))) :
    Nat.card (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) =
      K.relIndex (grdOneH N) := by
  rw [Subgroup.relIndex, ← resHom_ker h hn hcl, Subgroup.index]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (resHom_surj h hn)).toEquiv).symm

theorem isGalois (h : N ≤ IntermediateField.fixedField K)
    (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) [FiniteDimensional N (IntermediateField.extendScalars h)] :
    IsGalois N (IntermediateField.extendScalars h) := by
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  apply IsGalois.of_fixedField_eq_bot
  rw [eq_bot_iff]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hxN' : (x : twT k₁ L A l (Set.range S)) ∈
      IntermediateField.fixedField (IntermediateField.fixingSubgroup N) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have := hx (resHom h hn ⟨σ, hσ⟩) (Subgroup.mem_top _)
    exact congrArg Subtype.val this
  have hxN : (x : twT k₁ L A l (Set.range S)) ∈ N := by
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at hxN'
  rw [IntermediateField.mem_bot]
  exact ⟨⟨x, hxN⟩, rfl⟩

theorem finDim (h : N ≤ IntermediateField.fixedField K)
    (hop : IsOpen (K : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))) :
    FiniteDimensional N (IntermediateField.extendScalars h) := by
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have hcl := Subgroup.isClosed_of_isOpen K hop
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨K, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
  have hfd : FiniteDimensional L (IntermediateField.fixedField K) := by
    rw [← InfiniteGalois.isOpen_iff_finite]
    have e' : (IntermediateField.fixingSubgroup (IntermediateField.fixedField K)) = K := e
    rw [e']
    exact hop
  haveI : Module.Finite L (IntermediateField.extendScalars h) := hfd
  exact Module.Finite.of_restrictScalars_finite L N _

end GrdOne2R4HeartGalB

end G
end PadicSections
