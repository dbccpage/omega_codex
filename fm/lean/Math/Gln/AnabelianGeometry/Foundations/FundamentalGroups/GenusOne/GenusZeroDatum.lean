import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.InvolutionSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.Involution

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B GenusOneLevelSubgroup

def LabelEquivalent (l n M : ℕ) (ta ta' : Fin 2 → ZMod M) : Prop :=
  if n = 1 then (if l = 2 then ta' = ta ∨ ta' = lb0 M - ta else ta' = ta ∨ ta' = -ta) else ta' = ta

def IsLabelClassSection (l n M : ℕ) {n0 : ℕ} (sec : Fin n0 → (Fin 2 → ZMod M)) : Prop :=
  3 ≤ n0 ∧ (∀ s : Fin n0, (s.1 = 0 → sec s = lb0 M) ∧ (s.1 = 1 → sec s = lb1 M) ∧ (s.1 = 2 → sec s = lb2 M)) ∧
  (∀ ta, ∃ s, LabelEquivalent l n M ta (sec s)) ∧ ∀ s s', LabelEquivalent l n M (sec s) (sec s') → s = s'

def HasLabelsAtLevel (l : ℕ) [Fact l.Prime] {F : Type} [Group F] (la : F →* Multiplicative (Fin 2 → ℤ_[l])) (b : ℕ)
    {n0 : ℕ} (sec : Fin n0 → (Fin 2 → ZMod (l ^ b))) (fs : Fin n0 → F) : Prop :=
  ∀ s, laM l la b (fs s) = Multiplicative.ofAdd (sec s)

def GenusZeroQuotientDatum (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ K _ E _ _ _ π c S₀ la => (n = 1 ∨ n = 2) →
  ∀ io : π.ker ≃* π.ker, Continuous io → Continuous io.symm → IsCompatibleInvolution p l π c S₀ la io →
  ∀ (b : ℕ), baseN l ≤ l ^ b → ∀ (h0 : 0 < n) (x0 : π.ker),
    (l = 2 → laM l la b x0 = Multiplicative.ofAdd (lb0 (l ^ b))) →
  ∀ j0 : π.ker ≃* π.ker,
    IsAdaptedInvolution c (l ^ b) io j0
      (if l = 2 ∧ n = 1 then MulAut.conj x0 • CuspGroupInKernel c ⟨0, h0⟩ else CuspGroupInKernel c ⟨n - 1, by omega⟩) h0 →
  ∀ EM : Subgroup E, (∀ e, e ∈ EM ↔ KeepsCuspGroupClasses c (l ^ b) e) →
  ∀ (n0 : ℕ) (sec : Fin n0 → (Fin 2 → ZMod (l ^ b))), IsLabelClassSection l n (l ^ b) sec →
  ∀ fs : Fin n0 → π.ker, HasLabelsAtLevel l la b sec fs →
  ∃ (E0 : Type) (_ : Group E0) (_ : TopologicalSpace E0) (_ : IsTopologicalGroup E0) (_ : CompactSpace E0)
    (_ : T2Space E0) (_ : TotallyDisconnectedSpace E0) (q : EM →* E0), Continuous q ∧ Function.Surjective q ∧
    q.ker = ((InvertedElementsClosure c (l ^ b) j0).map π.ker.subtype).subgroupOf EM ∧
  ∃ π0 : E0 →* HE.GK K, π0.comp q = π.comp EM.subtype ∧ Continuous π0 ∧
  ∃ c0 : Fin n0 → π0.ker, (∀ s, ∃ y : EM, (y : E) = (fs s : E) * (c ⟨0, h0⟩ : E) * (fs s : E)⁻¹ ∧
      ((c0 s : π0.ker) : E0) = q y) ∧
    InertiaInnerOutside π0 S₀ ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀,
  ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
    GenusOneDatumAtPlace p l π c u d S al ph e →
  ∀ (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))),
    IsLayerTriple S ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr →
    (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨0, h0⟩)).topologicalClosure →
    (∀ h1 : 1 < n, (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨1, h1⟩)).topologicalClosure) →
  ∀ g ∈ EM.map π, ∀ D : ℕ, HE.Fr p g u D →
    (∀ s, Option.map (fun x => x ^ (p ^ D)) (Tr.z (sec s)) = Tr.z (sec s)) ∧
    ∃ al0 : HR.MarkedLineGaloisGroup l (Tr.z ∘ sec) ≃ₜ* π0.ker, HR.Mark π0.ker c0 l (Tr.z ∘ sec) al0 ∧
    ∃ ph0 : HR.MarkedLineTower l (Tr.z ∘ sec) ≃+* HR.MarkedLineTower l (Tr.z ∘ sec), HR.FixesLineCoordinate l (Tr.z ∘ sec) ph0 ∧
      HR.ActsAsPowOnConstants l (Tr.z ∘ sec) (p ^ D) ph0 ∧
    ∃ e0 : E0, π0 e0 = g ∧ HR.Rel π0.ker l (Tr.z ∘ sec) ph0 al0 e0 ∧
    ∀ (hn0 : 0 < n0) (zeu : ℕ → kF (K := K) p), HasTameValue W (al.symm (c ⟨0, h0⟩)) zeu →
      ∀ (j : ℕ) (r : HR.MarkedLineTower l (Tr.z ∘ sec)), r ^ (l ^ j) = HR.tM l (Tr.z ∘ sec) →
        (al0.symm (c0 ⟨0, hn0⟩)) r = HR.cM l (Tr.z ∘ sec) (zeu j) * r

end GenusOneFreeBasis
end G
end PadicSections
