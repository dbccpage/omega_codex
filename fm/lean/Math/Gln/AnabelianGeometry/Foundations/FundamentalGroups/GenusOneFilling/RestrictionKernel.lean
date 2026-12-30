import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Kernel

noncomputable section

namespace PadicSections
namespace G
namespace TowerRestrictionKernel

open B FrattiniFrame StabilizerClosureInKernel FixedFieldNormalClosure RestrictionKernelProof

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem mem_subtower_of_mem_fixedField (hb : TowerRestriction.TowerRestrictionHypotheses k L A l) {S₀ S₁ : Set (HPlace k L)}
    (J : Subgroup (towerGaloisGroup₂ k L A l S₁)) [J.Normal]
    (hJ : ∀ (V : HPlace k L), V ∈ S₁ → V ∉ S₀ → ∀ W : towerPlace k L A l S₁,
      W.1.comap (algebraMap L _) = V.1 → twStab W ≤ J)
    (a : twT k L A l S₁) (ha : a ∈ IntermediateField.fixedField J) :
    (a : A) ∈ twT k L A l S₀ := by
  have : IsGalois L (twT k L A l S₁) := tower_isGalois k L A l _
  let K : IntermediateField L (twT k L A l S₁) := IntermediateField.adjoin L {a}
  have : FiniteDimensional L K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  let Ea : IntermediateField L (twT k L A l S₁) :=
    IntermediateField.normalClosure L K (twT k L A l S₁)
  have hEaF : Ea ≤ IntermediateField.fixedField J := normalClosure_le_fixedField J a ha
  let E : IntermediateField L A := Ea.map (twT k L A l S₁).val
  let e : Ea ≃ₐ[L] E := Ea.equivMap (twT k L A l S₁).val
  have : FiniteDimensional L E := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : IsGalois L E := IsGalois.of_algEquiv e
  have hdeg : Module.finrank L E = Module.finrank L Ea :=
    (LinearEquiv.finrank_eq e.toLinearEquiv).symm
  obtain ⟨n, hn⟩ := towerGroup_open_normal_index_eq_pow k L A l _ hb.2.2.2.2.1 Ea.fixingSubgroup
    ((InfiniteGalois.normal_iff_isGalois Ea).2 inferInstance)
    (IntermediateField.fixingSubgroup_isOpen Ea)
  rw [index_fixingSubgroup] at hn
  have hET : E ≤ twT k L A l S₁ := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hunr1 := ((towerUnramifiedOutside_holds k L A l _ hb).1 E hET inferInstance).1
  have hfix : ∀ j ∈ J, ∀ y : E,
      j (IntermediateField.inclusion hET y) = IntermediateField.inclusion hET y := by
    intro j hj y
    obtain ⟨z, hz, hzy⟩ := y.2
    have hzi : IntermediateField.inclusion hET y = z := Subtype.ext (by
      rw [IntermediateField.coe_inclusion]
      exact hzy.symm)
    rw [hzi]
    exact (hEaF hz) ⟨j, hj⟩
  have hunr : twUnramOff k L A S₀ E := by
    intro W hne hk hnot
    by_cases h1 : twOverSet k L S₁ E W
    · obtain ⟨V, hV, hVe⟩ := h1
      by_cases hV0 : V ∈ S₀
      · exact absurd ⟨V, hV0, hVe⟩ hnot
      · have hJ' : ∀ W : ValuationSubring (twT k L A l S₁), W ≠ ⊤ →
            (∀ c : k, algebraMap L _ (algebraMap k L c) ∈ W) →
            W.comap (algebraMap L _) = V.1 → ∀ ρ : towerGaloisGroup₂ k L A l S₁,
            (∀ b, ρ b ∈ W ↔ b ∈ W) → ρ ∈ J :=
          fun W hne hk hc ρ hρ => hJ V hV hV0 ⟨W, hne, hk⟩ hc hρ
        ext g
        constructor
        · intro hg
          exact stab_trivial hET J V.1 hJ' hfix W hne hk hVe g hg.1
        · intro hg
          rw [Set.mem_singleton_iff.1 hg]
          exact one_mem_inertia E W
    · exact hunr1 W hne hk h1
  have hmem : E ≤ twT k L A l S₀ :=
    le_unramifiedTower_of_finrank_eq_pow S₀ E ⟨inferInstance, inferInstance, ⟨n, hdeg.trans hn⟩, hunr⟩
  exact hmem ⟨a, IntermediateField.le_normalClosure K (IntermediateField.mem_adjoin_simple_self L a), rfl⟩

theorem restriction_ker_le_of_stabilizer_le (hb : TowerRestriction.TowerRestrictionHypotheses k L A l) {S₀ S₁ : Set (HPlace k L)}
    (hle : twT k L A l S₀ ≤ twT k L A l S₁)
    (f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀) (hf : ∀ si, IsRes l si (f si))
    (J : Subgroup (towerGaloisGroup₂ k L A l S₁)) [J.Normal] (hJc : IsClosed (J : Set (towerGaloisGroup₂ k L A l S₁)))
    (hJ : ∀ (V : HPlace k L), V ∈ S₁ → V ∉ S₀ → ∀ W : towerPlace k L A l S₁,
      W.1.comap (algebraMap L _) = V.1 → twStab W ≤ J) :
    f.ker ≤ J := by
  have : IsGalois L (twT k L A l S₁) := tower_isGalois k L A l _
  have hk : f.ker = (IntermediateField.restrict hle).fixingSubgroup :=
    Subgroup.ext fun σ => gen_mem_ker_iff hle f hf σ
  rw [hk]
  have h2 := InfiniteGalois.fixingSubgroup_fixedField (⟨J, hJc⟩ : ClosedSubgroup _)
  refine le_of_le_of_eq (IntermediateField.fixingSubgroup_antitone fun a ha =>
    (IntermediateField.mem_restrict hle a).2 (mem_subtower_of_mem_fixedField hb J hJ a ha)) h2

end TowerRestrictionKernel
end G
end PadicSections
