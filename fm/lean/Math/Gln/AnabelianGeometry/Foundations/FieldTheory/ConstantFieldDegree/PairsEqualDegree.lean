import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Constants
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.OpenSets
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusPowersCongruence

noncomputable section

namespace PadicSections
namespace G
namespace GeneratorPairDegreeEq

open HE

theorem gen {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP (Cl K) p] (D : Datum K)
    (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om) {g : GK K}
    {x : RatFuncZModGaloisGroup p} (h : (g, x) ∈ PartnerPairLimitSet p D e1 t H k0) (a : ProfiniteInteger) (hg : CDegIs p g a) :
    CDegIs p x a := by
  intro n c hc hcn
  have hN : 1 ≤ (n : ℕ) := n.pos
  have hcl := by
    simp only [PartnerPairLimitSet, Set.mem_iInter] at h
    exact h ∅ Set.finite_empty
  have hO : IsOpen ({σ : GK K | ∀ d ∈ FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ (Cl K) p n, σ d = g d} ×ˢ
      {σ : RatFuncZModGaloisGroup p | ∀ d ∈ FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ (RatFuncZModClosure p) p n, σ d = x d}) :=
    (ConstantStabilizerOpen.open_fin g _).prod (ConstantStabilizerOpen.open_fin x _)
  obtain ⟨q, ⟨hq1, hq2⟩, hqP⟩ := mem_closure_iff.mp hcl _ hO ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨-, -, u, -, -, n', hF1, i, -, -, W, hF2, -⟩ := hqP
  have hmod : n' % (n : ℕ) = ((a.1 n).val) % (n : ℕ) := by
    refine FrobeniusPowersModEq.modEq_of (F := Cl K) hp.out hN fun d hd => ?_
    have hdr : d ∈ FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ (Cl K) p n := (FrobeniusFixedRootsCard.mem_frobeniusPowFixedRoots_iff hp.out hN d).mpr hd
    have hdk : d ∈ kSet (K := K) p := ⟨n, hN, hd⟩
    rw [← ConstantsValuationRigidity.fr_const hF1 hdk, hq1 d hdr]
    exact hg n d hdk hd
  have hcr : c ∈ FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ (RatFuncZModClosure p) p n := (FrobeniusFixedRootsCard.mem_frobeniusPowFixedRoots_iff hp.out hN c).mpr hcn
  rw [← hq2 c hcr, ConstantsValuationRigidity.fr_const hF2 hc]
  exact FrobeniusPowersModEq.of_modEq hmod c hcn

end GeneratorPairDegreeEq
end G
end PadicSections

end
