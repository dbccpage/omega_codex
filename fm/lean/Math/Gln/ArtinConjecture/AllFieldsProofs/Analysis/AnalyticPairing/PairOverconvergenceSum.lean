import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.HolderOverconvergence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem asmOver_sum {J : Type} {h' r : ℕ} {W : Set (GL (Fin N) K × GL (Fin N) K)} (t : Finset J)
    (C : J → Set (GL (Fin N) K × GL (Fin N) K)) (φ : GL (Fin N) K × GL (Fin N) K → ℂ_[p])
    (hdis : (t : Set J).PairwiseDisjoint C) (hun : W = ⋃ i ∈ t, C i) {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K}
    (eq : algebraMap _ ℂ_[p] ∘ Ω = W.indicator φ) (hbase : ∀ i ∈ t, (C i).indicator φ ∈ base N F h') (α β)
    (ho : ∀ i ∈ t, ∀ Ω' : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K, algebraMap _ ℂ_[p] ∘ Ω' = (C i).indicator φ →
      (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω') α β).Over r r) :
    (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β).Over r r := by
  classical
  let P : t → GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K := fun i => (C i).indicator Ω
  have sW (i : t) : C i ⊆ W := hun ▸ Set.subset_biUnion_of_mem (u := C) i.2
  have eP (i : t) : algebraMap (NormalClosureIntegers K) ℂ_[p] ∘ P i = (C i).indicator φ := funext fun k => by
    have e := congrFun eq k
    simp only [Function.comp_apply, P, Set.indicator_apply] at e ⊢
    split_ifs with hk
    · rw [e, if_pos (sW i hk)]
    · exact map_zero _
  have HP (i : t) : IsHolder F h' 1 (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ P i) :=
    HolderOverconvergence.hol_map (HolderOverconvergence.hol_base ((eP i).symm ▸ hbase i.1 i.2)) _
  have hsum : algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ Ω = ∑ i : t, (1 : E.𝔸 (NormalClosureIntegers K)) • (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) ∘ P i) := funext fun k => by
    simp only [Finset.sum_apply, one_smul, Function.comp_apply, ← map_sum]
    congr 1
    by_cases hk : k ∈ W
    · rw [hun, Set.mem_iUnion₂] at hk
      obtain ⟨i, hi, hk⟩ := hk
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · exact (Set.indicator_of_mem hk _).symm
      · exact fun l _ ne => Set.indicator_of_notMem (fun hk' => Set.disjoint_left.1 (hdis l.2 hi fun e => ne (Subtype.ext e)) hk' hk) _
      · exact fun n => (n (Finset.mem_univ _)).elim
    · have e := congrFun eq k
      rw [Function.comp_apply, Set.indicator_of_notMem hk, show algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k) = algebraMap (PadicAlgCl p) _ (Ω k).1 from rfl,
        map_eq_zero] at e
      rw [show Ω k = 0 from Subtype.ext e]
      exact (Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hk' => hk (sW i hk')) _).symm
  rw [hsum, (HolderOverconvergence.mu₂_sum (S := S) (s := s) HP (fun _ => 1) .univ α β).2]
  exact .sum _ fun i _ => by
    rw [one_mul]
    exact ho i.1 i.2 (P i) (eP i)

end ArtinAllFieldsProofs.AnalyticPairing
