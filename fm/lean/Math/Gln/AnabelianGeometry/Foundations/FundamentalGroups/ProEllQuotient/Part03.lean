import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.TameFrobeniusAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.CuspStabilizers
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.GroupHypothesisTransport

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

theorem topologicalClosure_zpowers_eq_twStab {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] {n : ℕ} {π : E →* HE.GK K} (hπ : Continuous π)
    (c : Fin n → π.ker) (l : ℕ) (a : Fin n → Option (HE.Cl K)) (be : π.ker →* HR.MarkedLineGaloisGroup l a)
    (hbe : Continuous be) (i : Fin n)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a))
    (hW : (Subgroup.zpowers (c i)).topologicalClosure.map be = twStab W) :
    (Subgroup.zpowers (be (c i))).topologicalClosure = twStab W := by
  have hker : IsClosed (π.ker : Set E) := by
    have : (π.ker : Set E) = π ⁻¹' {1} := by ext x; simp [MonoidHom.mem_ker]
    rw [this]; exact isClosed_singleton.preimage hπ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.mp hker.isCompact
  have hcl : IsClosed (twStab W : Set (HR.MarkedLineGaloisGroup l a)) := by
    rw [← hW, Subgroup.coe_map]
    exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image hbe).isClosed
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal _ _ hcl
    rw [Subgroup.zpowers_le, ← hW]
    exact ⟨c i, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩
  · rw [← hW, Subgroup.map_le_iff_le_comap]
    apply Subgroup.topologicalClosure_minimal _ _
      ((Subgroup.isClosed_topologicalClosure _).preimage hbe)
    rw [Subgroup.zpowers_le]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

end GenusZeroPrimeToP
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

theorem centralizer_finite_generator_eq_closure_zpowers {K : Type} [Field K] (p : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p]
    {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] {n : ℕ} (hn : 3 ≤ n) {π : E →* HE.GK K}
    (hπ : Continuous π) (c : Fin n → π.ker) (l : ℕ) (hl : l.Prime) (hlp : l ≠ p)
    (a : Fin n → Option (HE.Cl K)) (ha : HR.PtNorm a) (be : π.ker →* HR.MarkedLineGaloisGroup l a)
    (hBe : IsProLQuotientMatchingInertia π c l a be) : NrLE.Ce (nrLCoreX c l a be) := by
  intro i y hy
  have hy' : y * be (c i.1) = be (c i.1) * y :=
    (Subgroup.mem_centralizer_iff.mp hy (be (c i.1)) rfl).symm
  obtain ⟨W, hWo, hWm⟩ := hBe.2.2.2 i.1
  have hZ := topologicalClosure_zpowers_eq_twStab hπ c l a be hBe.1 i.1 W hWm
  show y ∈ (Subgroup.zpowers (be (c i.1))).topologicalClosure
  rw [hZ]
  apply CyclicQuotientCountsTransferProof.mem_stab_of_act
  by_contra hne
  have hov : twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) (HR.ptS a) _ W.1 := by
    obtain ⟨V, hV, hVe⟩ := hWo
    exact ⟨V, ⟨i.1, hV⟩, hVe⟩
  have hov' : twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) (HR.ptS a) _ (ptCuspA_act y W).1 := by
    obtain ⟨V, hV, hVe⟩ := hov
    exact ⟨V, hV, (CyclicQuotientCountsTransferProof.comap_act y W).trans hVe⟩
  apply GenusZeroUniqueness.cuspStabilizersDistinctCharP_holds (HE.Cl K) p l n hp hl hlp hn a ha.1 _ W hov' hov hne
  rw [CyclicQuotientCountsTransferProof.stab_act, ← hZ]
  have descentField1 : (Subgroup.zpowers (be (c i.1))).topologicalClosure ≤ Subgroup.centralizer {y} := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]; exact hy'
    · have : (Subgroup.centralizer {y} : Set (HR.MarkedLineGaloisGroup l a)) = {g | g * y = y * g} := by
        ext g; simp [Subgroup.mem_centralizer_iff, eq_comm]
      rw [this]
      exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    have := Subgroup.mem_centralizer_iff.mp (descentField1 hh) y rfl
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [this, mul_inv_cancel_right]
    exact hh
  · intro hg
    refine ⟨g, hg, ?_⟩
    have := Subgroup.mem_centralizer_iff.mp (descentField1 hg) y rfl
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [this, mul_inv_cancel_right]

end GenusZeroPrimeToP
end G
end PadicSections

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open B HR

theorem generatorCentralizerProcyclic_holds : GeneratorCentralizerProcyclic := by
  intro p n hp hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπc hπs c S hS hInn hDat u0 hu0 d0 b0 hD kk
    hKS hKG a hPts hExp l hl hlp be hBe hNrm
  have hKp : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact centralizer_finite_generator_eq_closure_zpowers p hp hn hπc c l hl hlp a hPts.1 be hBe

end GenusZeroPrimeToP
end G
end PadicSections
