import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.AbstractSeries
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.TopologicalComparison

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniLayerStabilizer

open B IntermediateField
open scoped Pointwise

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem fix_layer (hl : l.Prime) (x : towerGaloisGroup₂ k L A l S)
    (hx : ∀ m, x ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m) (E : IntermediateField L A)
    (hE : FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧
      twUnramOff k L A S E) (hle : E ≤ twT k L A l S) (z : A) (hz : z ∈ E) :
    x ⟨z, hle hz⟩ = ⟨z, hle hz⟩ := by
  obtain ⟨hfd, hgal, ⟨a, ha⟩, -⟩ := hE
  set E' : IntermediateField L (twT k L A l S) := IntermediateField.restrict hle with hE'
  let iso : E ≃ₐ[L] E' := IntermediateField.restrictAlgEquiv hle
  have : FiniteDimensional L E' := LinearEquiv.finiteDimensional iso.toLinearEquiv
  have : IsGalois L E' := IsGalois.of_algEquiv iso
  have hcard : Nat.card (E' ≃ₐ[L] E') = l ^ a := by
    rw [IsGalois.card_aut_eq_finrank, ← iso.toLinearEquiv.finrank_eq, ha]
  let r := AlgEquiv.restrictNormalHom (F := L) (K₁ := twT k L A l S) E'
  have hker : r.ker = E'.fixingSubgroup := IntermediateField.restrictNormalHom_ker E'
  have hopen : IsOpen (r.ker : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [hker]; exact IntermediateField.fixingSubgroup_isOpen E'
  have h1 := FrattiniSeriesAntitone.frattiniSeries_le_abstractFrattiniSeries l r hopen a (hx a)
  rw [AbstractGroupFrattiniSeries.frattiniSeriesOfAbstractGroup_bot l hl a _ hcard] at h1
  have h2 : x ∈ E'.fixingSubgroup := by
    rw [← hker]; exact h1
  have hmem : (⟨z, hle hz⟩ : twT k L A l S) ∈ E' := (IntermediateField.mem_restrict hle _).2 hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ x).1 h2 _ hmem

theorem eq_one_of_forall_mem_frattini (hl : l.Prime) (x : towerGaloisGroup₂ k L A l S)
    (hx : ∀ m, x ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ k L A l S) l m) : x = 1 := by
  let F : IntermediateField L (twT k L A l S) := IntermediateField.fixedField (Subgroup.zpowers x)
  have hT : twT k L A l S ≤ IntermediateField.lift F := by
    unfold twT
    refine iSup_le fun E => ?_
    intro z hz
    have hle : E.1 ≤ twT k L A l S := le_iSup (fun E : {E : IntermediateField L A //
      FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧
        twUnramOff k L A S E} => E.1) E
    have hfix := fix_layer hl x hx E.1 E.2 hle z hz
    refine (IntermediateField.mem_lift (⟨z, hle hz⟩ : twT k L A l S)).2 ?_
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    have hst : x ∈ MulAction.stabilizer (towerGaloisGroup₂ k L A l S) (⟨z, hle hz⟩ : twT k L A l S) := hfix
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    exact (MulAction.stabilizer _ _).zpow_mem hst n
  ext y
  have hy : (y : A) ∈ IntermediateField.lift F := hT y.2
  have hyF : y ∈ F := (IntermediateField.mem_lift y).1 hy
  rw [IntermediateField.mem_fixedField_iff] at hyF
  rw [AlgEquiv.one_apply]
  exact congrArg Subtype.val (hyF x (Subgroup.mem_zpowers x))

theorem stab_closed (hA : Algebra.IsAlgebraic L A) (W : towerPlace k L A l S) :
    IsClosed (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by
  have : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  have hset : (twStab W : Set (towerGaloisGroup₂ k L A l S)) =
      ⋂ a : twT k L A l S, {σ : towerGaloisGroup₂ k L A l S | σ a ∈ W.1 ↔ a ∈ W.1} := by
    ext σ; simp [twStab]
  rw [hset]
  refine isClosed_iInter fun a => ?_
  have hopen : ∀ P : Set (twT k L A l S), IsOpen {σ : towerGaloisGroup₂ k L A l S | σ a ∈ P} := by
    intro P
    rw [isOpen_iff_forall_mem_open]
    intro σ hσ
    refine ⟨σ • (MulAction.stabilizer (towerGaloisGroup₂ k L A l S) a : Set (towerGaloisGroup₂ k L A l S)), ?_,
      (stabilizer_isOpen_of_isIntegral a).smul σ, ⟨1, Subgroup.one_mem _, mul_one σ⟩⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have hτa : τ a = a := hτ
    show (σ * τ) a ∈ P
    rw [AlgEquiv.mul_apply, hτa]; exact hσ
  by_cases ha : a ∈ W.1
  · simp only [ha, iff_true]
    convert (hopen {b | b ∉ W.1}).isClosed_compl using 1
    ext σ; simp
  · simp only [ha, iff_false]
    convert (hopen (W.1 : Set (twT k L A l S))).isClosed_compl using 1
    ext σ; simp

end FrattiniLayerStabilizer
end G
end PadicSections
