import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.ExtendByZero

noncomputable section

namespace PadicSections
namespace G

open HE

theorem exists_constants_embedding (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (D : HE.Datum K)
    (hR : HE.DensityEvaluationRootConditions p l D) : ∃ io, HE.IsEquivariantConstantEmbedding p D io := by
  have hC : CharP (Cl K) p := ExtendPartialHom.clChar ka
  set A := Subring.closure (algebraicConstants p D) with hA
  obtain ⟨φ⟩ := ConstantFieldEmbedding.emb hp (algebraicConstants p D) (fun x hx => hx) (ExtendPartialHom.p_nonunit hR) (Cl K)
  set io := ExtendPartialHom.ext A φ with hio
  have hH : PartialRingHom.IsRingHomOn₂ A io := ExtendPartialHom.isRingHomOn_ext A φ
  have hsub : ∀ x ∈ algebraicConstants p D, x ∈ A := fun x hx => Subring.subset_closure hx
  have hmaps : Set.MapsTo io (algebraicConstants p D) (kSet (K := K) p) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hx
    refine ⟨k, hk, ?_⟩
    rw [← PartialRingHom.map_pow hH (hsub x ⟨k, hk, hxk⟩), hxk]
  refine ⟨io, ?_, hmaps, hH.1, ?_, ?_⟩
  · intro x hx y hy h
    exact PartialRingHom.inj p hp hH (hsub x hx) (hsub y hy) hx hy h
  · intro x hx y hy
    exact hH.2 x (hsub x hx) y (hsub y hy)
  · intro g x hx
    have hO := hR.2.1
    have hE := hR.2.2.1
    obtain ⟨m, hm⟩ := hO.2.2.1 x
    obtain ⟨k, hk, hck⟩ := hmaps hx
    have hq := FrobeniusOnRoots.two_le hp hk
    have hFG := hO.2.2.2.2.2.2.2.1 m
    haveI : FiniteDimensional K (D.Km m) := hFG.1
    haveI : IsGalois K (D.Km m) := hFG.2
    haveI : FiniteDimensional K (StableNormalSubgroups.cF (K := K) (p ^ k)) := StableNormalSubgroups.finiteDimensional_cF _
    obtain ⟨hNo, hNn⟩ := StableNormalSubgroups.inter_open_normal (D.Km m) (StableNormalSubgroups.cF (K := K) (p ^ k))
      (fun g x hx => StableNormalSubgroups.stable_of_normal _ g hx) (fun g x hx => StableNormalSubgroups.cF_galois_stable _ g hx)
    obtain ⟨i, hi⟩ := hE.2.1 x
    obtain ⟨S, hS, hG⟩ := GoodEvaluation.aa hE i
    obtain ⟨u, hu, hb, ph, n, -, hF, hgN⟩ := hR.1.2.2 _ hNo hNn g S hS
    have hGu := hG u hu hb
    have hph : ph • x = x ^ (p ^ n) := GoodEvaluation.frobenius_smul_eq_pow_of_mem_algebraicConstants hp hE hGu hF hx hi
    have hN1 : g⁻¹ * ph ∈ (D.Km m).fixingSubgroup := hgN.1
    have hN2 : g⁻¹ * ph ∈ (StableNormalSubgroups.cF (K := K) (p ^ k)).fixingSubgroup := hgN.2
    have hphg : ph = g * (g⁻¹ * ph) := by group
    have e1 : g • x = ph • x := by
      rw [hphg, mul_smul, hO.2.2.2.2.2.2.2.2.1 m _ hN1 x hm]
    have e2 : g (io x) = ph (io x) := by
      rw [hphg, AlgEquiv.mul_apply]
      congr 1
      exact ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hN2 _
        (StableNormalSubgroups.mem_cF_of_pow_eq_self hq hck)).symm
    rw [e1, e2, hph, PartialRingHom.map_pow hH (hsub x hx), FrobeniusOnRoots.fr_const hp hF (hmaps hx)]

end G
end PadicSections
