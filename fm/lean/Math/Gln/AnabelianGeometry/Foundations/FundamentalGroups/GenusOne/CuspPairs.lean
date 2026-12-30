import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.QuotientDatum
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.GroupOfLifts

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

section TriS

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n l M : ℕ}

def IsTwoCuspLayerTriple (S : Fin n → HPlace k L) (i j : Fin n)
    (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W Ws : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) : Prop :=
  Continuous lam ∧ Function.Surjective lam ∧
  (∀ W' : towerPlace k L A l (Set.range S), twOverSet k L (Set.range S) _ W'.1 → twStab W' ≤ lam.ker) ∧
  IsFreeGenusOneAction l (lb0 M) (lb1 M) (lb2 M) T ∧
  (∀ (σ : towerGaloisGroup₂ k L A l (Set.range S)) (x : kernelFixedField₂ lam),
    ((T.tr (lam σ) x : kernelFixedField₂ lam) : twT k L A l (Set.range S)) = σ x) ∧
  twOverSet k L {S i} _ W.1 ∧ IsLayerPlaceUnder lam W T.O ∧
  (i ≠ j → twOverSet k L {S j} _ Ws.1 ∧ IsLayerPlaceUnder lam Ws T.Q) ∧
  (i = j → l ≠ 2 → T.Q = T.O) ∧
  (i = j → l = 2 → CarriesPlace₂ (T.tr (Multiplicative.ofAdd (lb0 M))) T.O T.Q)

end TriS

section TriS1
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l M : ℕ}
theorem isTwoCuspLayerTriple_one (S : Fin 1 → HPlace k L)
    (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod M))
    (W Ws : towerPlace k L A l (Set.range S)) (T : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod M)) :
    IsTwoCuspLayerTriple S 0 0 lam W Ws T ↔ IsLayerTriple S lam W Ws T := by
  unfold IsTwoCuspLayerTriple IsLayerTriple
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10⟩
    exact ⟨h1, h2, h3, h4, h5, ⟨Nat.one_pos, h6⟩, h7, fun h => by omega, fun _ => h9 rfl,
      fun _ => h10 rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, ⟨_, h6⟩, h7, _, h9, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun h => absurd rfl h, fun _ => h9 rfl, fun _ => h10 rfl⟩

end TriS1

def IsTwoCuspQuotientSolution (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (i j : Fin n) (b : ℕ) (GM : Subgroup (HE.GK K))
    (z : (Fin 2 → ZMod (l ^ b)) → Option (HE.Cl K)) (ze : ℕ → kF (K := K) p) : Prop :=
  GM.Normal ∧ IsOpen (GM : Set (HE.GK K)) ∧
  (∀ g ∈ GM, ∃ e : E, π e = g ∧
    (∀ f : π.ker, laM l la b ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ = laM l la b f) ∧
    ∀ i', ∃ x ∈ LevelSubgroup₆ c (l ^ b),
      (MulAut.conj e • ((Subgroup.zpowers (c i')).topologicalClosure.map π.ker.subtype)) =
        MulAut.conj (x : E) • ((Subgroup.zpowers (c i')).topologicalClosure.map π.ker.subtype)) ∧
  twRoots (kF (K := K) p) l ze ∧
  (∀ g ∈ GM, ∀ ta, Option.map (⇑g) (z ta) = z ta) ∧
  (∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, HE.below u ∉ T →
    ∃ zu : (Fin 2 → ZMod (l ^ b)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u (z ta) (zu ta)) ∧ (∀ ta ta', zu ta = zu ta' → z ta = z ta')) ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∀ zu : (Fin 2 → ZMod (l ^ b)) → Option (kF (K := K) p),
    (∀ ta, GenusZeroPrimeToP.RedEq p u (z ta) (zu ta)) → (∀ ta ta', zu ta = zu ta' → z ta = z ta') →
  ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
    GenusOneDatumAtPlace p l π c u d S al ph e →
  ∀ (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))),
    IsTwoCuspLayerTriple S i j ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr →
    (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c i)).topologicalClosure →
    (i ≠ j → (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c j)).topologicalClosure) →
  ∀ zeu : ℕ → kF (K := K) p, HasTameValue W (al.symm (c i)) zeu →
  ∃ si : kF (K := K) p ≃+* kF (K := K) p, (∀ ta, zu ta = (Tr.z ta).map si) ∧ ∀ j', si (zeu j') = ze j'

end GenusOneDeterminantLaw
end G
end PadicSections
