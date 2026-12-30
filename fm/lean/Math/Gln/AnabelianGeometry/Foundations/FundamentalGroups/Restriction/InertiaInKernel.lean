import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerClosureInKernel

open B FrattiniFrame

section Gen

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem gen_mem_ker_iff {E₀ E₁ : IntermediateField L A} (hle : E₀ ≤ E₁)
    (f : (E₁ ≃ₐ[L] E₁) →* (E₀ ≃ₐ[L] E₀))
    (hf : ∀ si (y : E₀) (y' : E₁), (y' : A) = (y : A) → ((f si y : E₀) : A) = ((si y' : E₁) : A))
    (σ : E₁ ≃ₐ[L] E₁) :
    σ ∈ f.ker ↔ σ ∈ (IntermediateField.restrict hle).fixingSubgroup := by
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    rw [IntermediateField.mem_restrict] at hy
    have h1 := hf σ ⟨(y : A), hy⟩ y rfl
    rw [h, AlgEquiv.one_apply] at h1
    exact Subtype.ext h1.symm
  · intro h
    refine AlgEquiv.ext fun y => Subtype.ext ?_
    have hy : ((IntermediateField.inclusion hle y : E₁) : A) = (y : A) :=
      IntermediateField.coe_inclusion hle y
    have h1 := hf σ y (IntermediateField.inclusion hle y) hy
    have h2 := h (IntermediateField.inclusion hle y)
      ((IntermediateField.mem_restrict hle _).2 (by rw [hy]; exact y.2))
    rw [h1, h2, hy, AlgEquiv.one_apply]

theorem gen_isClosed_ker {E₀ E₁ : IntermediateField L A} [IsGalois L E₁] (hle : E₀ ≤ E₁)
    (f : (E₁ ≃ₐ[L] E₁) →* (E₀ ≃ₐ[L] E₀))
    (hf : ∀ si (y : E₀) (y' : E₁), (y' : A) = (y : A) → ((f si y : E₀) : A) = ((si y' : E₁) : A)) :
    IsClosed (f.ker : Set (E₁ ≃ₐ[L] E₁)) := by
  have : f.ker = (IntermediateField.restrict hle).fixingSubgroup :=
    Subgroup.ext fun σ => gen_mem_ker_iff hle f hf σ
  rw [this]
  exact InfiniteGalois.fixingSubgroup_isClosed _

def genDown {E₀ E₁ : IntermediateField L A} (hle : E₀ ≤ E₁) (W : ValuationSubring E₁) :
    ValuationSubring E₀ :=
  W.comap (IntermediateField.inclusion hle).toRingHom

theorem genDown_mem {E₀ E₁ : IntermediateField L A} (hle : E₀ ≤ E₁) (W : ValuationSubring E₁)
    (a : E₀) : a ∈ genDown hle W ↔ IntermediateField.inclusion hle a ∈ W := Iff.rfl

theorem genDown_comap {E₀ E₁ : IntermediateField L A} (hle : E₀ ≤ E₁) (W : ValuationSubring E₁) :
    (genDown hle W).comap (algebraMap L E₀) = W.comap (algebraMap L E₁) := by
  ext c
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, genDown_mem]
  have : IntermediateField.inclusion hle (algebraMap L E₀ c) = algebraMap L E₁ c :=
    (IntermediateField.inclusion hle).commutes c
  rw [this]

theorem gen_stab {E₀ E₁ : IntermediateField L A} (hle : E₀ ≤ E₁)
    (f : (E₁ ≃ₐ[L] E₁) →* (E₀ ≃ₐ[L] E₀))
    (hf : ∀ si (y : E₀) (y' : E₁), (y' : A) = (y : A) → ((f si y : E₀) : A) = ((si y' : E₁) : A))
    (W : ValuationSubring E₁) (σ : E₁ ≃ₐ[L] E₁) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) :
    ∀ a, f σ a ∈ genDown hle W ↔ a ∈ genDown hle W := by
  intro a
  rw [genDown_mem, genDown_mem]
  have : IntermediateField.inclusion hle (f σ a) = σ (IntermediateField.inclusion hle a) := by
    apply Subtype.ext
    rw [IntermediateField.coe_inclusion]
    exact hf σ a _ (IntermediateField.coe_inclusion hle a)
  rw [this]
  exact hσ _

theorem gen_stab_le {k : Type} [Field k] [Algebra k L] {E₀ E₁ : IntermediateField L A}
    (hle : E₀ ≤ E₁) (S₀ : Set (HPlace k L)) (x : HPlace k L) (hx : x ∉ S₀)
    (f : (E₁ ≃ₐ[L] E₁) →* (E₀ ≃ₐ[L] E₀))
    (hf : ∀ si (y : E₀) (y' : E₁), (y' : A) = (y : A) → ((f si y : E₀) : A) = ((si y' : E₁) : A))
    (hbot : ∀ W₀ : ValuationSubring E₀, W₀ ≠ ⊤ →
      (∀ c : k, algebraMap L E₀ (algebraMap k L c) ∈ W₀) → ¬ twOverSet k L S₀ E₀ W₀ →
      ∀ g : E₀ ≃ₐ[L] E₀, (∀ a, g a ∈ W₀ ↔ a ∈ W₀) → g = 1)
    (W : ValuationSubring E₁) (hW : W.comap (algebraMap L E₁) = x.1)
    (σ : E₁ ≃ₐ[L] E₁) (hσ : ∀ a, σ a ∈ W ↔ a ∈ W) : σ ∈ f.ker := by
  have hc : (genDown hle W).comap (algebraMap L E₀) = x.1 := (genDown_comap hle W).trans hW
  have hne : genDown hle W ≠ ⊤ := by
    intro h
    apply x.2.2
    rw [← hc, h]
    ext c
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩
  have hk : ∀ c : k, algebraMap L E₀ (algebraMap k L c) ∈ genDown hle W := fun c => by
    have h1 : algebraMap k L c ∈ x.1 := x.2.1 c
    rw [← hc, ValuationSubring.mem_comap] at h1
    exact h1
  have hnot : ¬ twOverSet k L S₀ E₀ (genDown hle W) := by
    rintro ⟨V, hV, hVe⟩
    apply hx
    have : V = x := Subtype.ext (hVe.symm.trans hc)
    rw [← this]
    exact hV
  exact MonoidHom.mem_ker.2 (hbot _ hne hk hnot (f σ) (gen_stab hle f hf W σ hσ))

end Gen

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem stab_le_ker (hb : TowerRestriction.TowerRestrictionHypotheses k L A l) {S₀ S₁ : Set (HPlace k L)} (x : HPlace k L)
    (hx : x ∉ S₀) (hle : twT k L A l S₀ ≤ twT k L A l S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hf : ∀ si, IsRes l si (f si))
    (W : towerPlace k L A l S₁) (hW : W.1.comap (algebraMap L _) = x.1) : twStab W ≤ f.ker := by
  intro σ hσ
  refine gen_stab_le hle S₀ x hx f hf (fun W₀ hne hk hnot g hg => ?_) W.1 hW σ hσ
  have hbot := (towerUnramifiedOutside_holds k L A l S₀ hb).2.1 ⟨W₀, hne, hk⟩ hnot
  have hmem : g ∈ twStab (⟨W₀, hne, hk⟩ : towerPlace k L A l S₀) := hg
  rw [hbot, Subgroup.mem_bot] at hmem
  exact hmem

theorem closure_le_ker (hb : TowerRestriction.TowerRestrictionHypotheses k L A l) {S₀ S₁ : Set (HPlace k L)} (x : HPlace k L)
    (hx : x ∉ S₀) (hle : twT k L A l S₀ ≤ twT k L A l S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hf : ∀ si, IsRes l si (f si)) :
    (Subgroup.normalClosure (⋃ (W : towerPlace k L A l S₁)
      (_ : W.1.comap (algebraMap L _) = x.1), (twStab W : Set (towerGaloisGroup₂ k L A l S₁)))).topologicalClosure
      ≤ f.ker := by
  have : IsGalois L (twT k L A l S₁) := tower_isGalois k L A l S₁
  refine Subgroup.topologicalClosure_minimal _ ?_ (gen_isClosed_ker hle f hf)
  refine Subgroup.normalClosure_le_normal ?_
  refine Set.iUnion₂_subset fun W hW => ?_
  exact stab_le_ker hb x hx hle f hf W hW

end StabilizerClosureInKernel
end G
end PadicSections
