import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B GenusOneLevelSubgroup

def IsCompatibleInvolution (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (io : π.ker ≃* π.ker) : Prop :=
  (∀ e : E, ∃ e' : E, π e' = π e ∧ ∀ x : π.ker,
    ((io ⟨e * x.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem x.1 x.2 e⟩ : π.ker) : E) =
      e' * ((io x : π.ker) : E) * e'⁻¹) ∧
  ∀ (b : ℕ), baseN l ≤ l ^ b → ∀ (h0 : 0 < n), ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀,
  ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
    GenusOneDatumAtPlace p l π c u d S al ph e →
  ∀ (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))),
    IsLayerTriple S ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr →
    (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨0, h0⟩)).topologicalClosure →
    (∀ h1 : 1 < n, (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨1, h1⟩)).topologicalClosure) →
  ∀ jt : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
    (∀ x : kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom),
      jt (x : twT (kF (K := K) p) L A l (Set.range S)) = (Tr.io x : twT (kF (K := K) p) L A l (Set.range S))) →
  ∃ f : π.ker, ∀ si si' : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S), twIsConj jt si si' →
    al si' = f * io (al si) * f⁻¹

def CompatibleInvolutionExists (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ _K _ _E _ _ _ π c S₀ la => (n = 1 ∨ n = 2) →
    ∃ io : π.ker ≃* π.ker, Continuous io ∧ Continuous io.symm ∧ IsCompatibleInvolution p l π c S₀ la io

end GenusOneFreeBasis
end G
end PadicSections
