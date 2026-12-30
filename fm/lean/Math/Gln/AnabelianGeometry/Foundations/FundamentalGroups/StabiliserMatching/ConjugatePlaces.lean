import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerConjugation

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem isOpen_setOf_tower_apply_mem (hAlg : Algebra.IsAlgebraic L A) {S : Set (HPlace k L)} (a : twT k L A l S)
    (P : Set (twT k L A l S)) : IsOpen {σ : towerGaloisGroup₂ k L A l S | σ a ∈ P} := by
  haveI : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  have hi : IsIntegral L a := Algebra.IsIntegral.isIntegral a
  haveI : FiniteDimensional L (IntermediateField.adjoin L {a}) :=
    IntermediateField.adjoin.finiteDimensional hi
  have hO := (IntermediateField.adjoin L {a}).fixingSubgroup_isOpen
  rw [isOpen_iff_forall_mem_open]
  intro σ0 h0
  refine ⟨(fun σ => σ0⁻¹ * σ) ⁻¹'
      ((IntermediateField.adjoin L {a}).fixingSubgroup : Set (towerGaloisGroup₂ k L A l S)), ?_,
    hO.preimage (continuous_const.mul continuous_id), ?_⟩
  · intro σ hσ
    have hm : a ∈ IntermediateField.adjoin L {a} :=
      IntermediateField.subset_adjoin L {a} (Set.mem_singleton a)
    have hfix : (σ0⁻¹ * σ) a = a :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ a hm
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at hfix
    have he : σ a = σ0 a := by
      have := congrArg σ0 hfix
      rw [AlgEquiv.apply_symm_apply] at this
      exact this
    show σ a ∈ P
    rw [he]
    exact h0
  · simp only [Set.mem_preimage, inv_mul_cancel]
    exact Subgroup.one_mem _

theorem isClosed_setOf_tower_apply_mem (hAlg : Algebra.IsAlgebraic L A) {S : Set (HPlace k L)} (a : twT k L A l S)
    (P : Set (twT k L A l S)) : IsClosed {σ : towerGaloisGroup₂ k L A l S | σ a ∈ P} :=
  isOpen_compl_iff.mp (isOpen_setOf_tower_apply_mem hAlg a Pᶜ)

theorem stab_closed (hAlg : Algebra.IsAlgebraic L A) {S : Set (HPlace k L)} (W : towerPlace k L A l S) :
    IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by
  have he : (twStab W : Set (towerGaloisGroup₂ k L A l S)) = ⋂ a, {σ : towerGaloisGroup₂ k L A l S | σ a ∈ W.1 ↔ a ∈ W.1} := by
    ext σ
    simp only [Set.mem_iInter]
    rfl
  rw [he]
  refine isClosed_iInter fun a => ?_
  by_cases ha : a ∈ W.1
  · have : {σ : towerGaloisGroup₂ k L A l S | σ a ∈ W.1 ↔ a ∈ W.1} = {σ | σ a ∈ {x | x ∈ W.1}} := by
      ext σ
      exact ⟨fun h => h.2 ha, fun h => ⟨fun _ => ha, fun _ => h⟩⟩
    rw [this]; exact isClosed_setOf_tower_apply_mem hAlg a _
  · have : {σ : towerGaloisGroup₂ k L A l S | σ a ∈ W.1 ↔ a ∈ W.1} = {σ | σ a ∈ {x | x ∉ W.1}} := by
      ext σ
      exact ⟨fun h h' => ha (h.1 h'), fun h => ⟨fun h' => absurd h' h, fun h' => absurd h' ha⟩⟩
    rw [this]; exact isClosed_setOf_tower_apply_mem hAlg a _

theorem above_comap {S₀ S₁ : Set (HPlace k L)} (W₁ : towerPlace k L A l S₁) (W₀ : towerPlace k L A l S₀)
    (h : TowerRestriction.Above k L A l W₁ W₀) :
    W₁.1.comap (algebraMap L _) = W₀.1.comap (algebraMap L _) := by
  ext x
  simp only [ValuationSubring.mem_comap]
  exact h _ _ ((IntermediateField.coe_algebraMap_apply _ x).trans
    (IntermediateField.coe_algebraMap_apply _ x).symm)

theorem stab_conj {S : Set (HPlace k L)} (W W0 : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W.1 ↔ g.symm a ∈ W0.1) :
    twStab W = (twStab W0).map (MulAut.conj g).toMonoidHom := by
  ext σ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  show (∀ a, σ a ∈ W.1 ↔ a ∈ W.1) ↔ ∀ b, (g⁻¹ * σ * g) b ∈ W0.1 ↔ b ∈ W0.1
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, h]
  constructor
  · intro H b
    have := H (g b)
    simpa using this
  · intro H a
    have := H (g.symm a)
    simpa using this

theorem exists_conjugate_towerPlace {S : Set (HPlace k L)} (W0 : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S) :
    ∃ W : towerPlace k L A l S, (∀ a, a ∈ W.1 ↔ g.symm a ∈ W0.1) ∧
      W.1.comap (algebraMap L _) = W0.1.comap (algebraMap L _) := by
  refine ⟨⟨W0.1.comap (g.symm : twT k L A l S →+* twT k L A l S), ?_, ?_⟩, fun a => Iff.rfl, ?_⟩
  · intro htop
    apply W0.2.1
    ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have : g y ∈ W0.1.comap (g.symm : twT k L A l S →+* twT k L A l S) := by
      rw [htop]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  · intro c
    rw [ValuationSubring.mem_comap]
    simpa using W0.2.2 c
  · ext x
    simp [ValuationSubring.mem_comap]

end StabilizerConjugation
end G
end PadicSections
