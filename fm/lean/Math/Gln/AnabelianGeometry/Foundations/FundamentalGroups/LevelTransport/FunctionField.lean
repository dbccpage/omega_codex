import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.AlgebraicOverFinite

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem finiteExtensionIsFunctionField_holds : FiniteExtensionIsFunctionField₂ := by
  intro p _ ka K _ _ _ _ _ hFF M hM
  classical
  haveI : FiniteDimensional K M := hM
  have hp : p.Prime := Fact.out
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP M p := (algebraMap M (HE.Cl K)).charP (algebraMap M (HE.Cl K)).injective p
  obtain ⟨d0, hd0, hd⟩ := constantsAreFrobeniusRoots_holds p ka K hFF M hM
  let F : Subfield M := Subfield.comap (algebraMap M (HE.Cl K)) (ProfiniteFrobeniusOnConstants.kF p)
  have hmemF : ∀ y : M, y ∈ F ↔ ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y := by
    intro y
    show (∃ n : ℕ, 1 ≤ n ∧ (y : HE.Cl K) ^ (p ^ n) = (y : HE.Cl K)) ↔ _
    constructor
    · rintro ⟨n, hn, h⟩; exact ⟨n, hn, Subtype.ext (by simpa using h)⟩
    · rintro ⟨n, hn, h⟩; exact ⟨n, hn, by simpa using congrArg Subtype.val h⟩
  have hfinSet : {c : HE.Cl K | c ^ (p ^ d0) = c}.Finite := by
    have hP0 : (X ^ p ^ d0 - X : (HE.Cl K)[X]) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero (HE.Cl K) hd0.ne' hp.one_lt
    refine (X ^ p ^ d0 - X : (HE.Cl K)[X]).roots.toFinset.finite_toSet.subset ?_
    intro c hc
    simp only [Set.mem_ofPred_eq] at hc
    simp [Polynomial.mem_roots hP0, hc]
  haveI : Finite F := by
    haveI := hfinSet.to_subtype
    refine Finite.of_injective (fun y : F => (⟨((y : M) : HE.Cl K), (hd _).1 ⟨(y : M).2, y.2⟩⟩ :
      {c : HE.Cl K | c ^ (p ^ d0) = c})) ?_
    intro a b h
    have h2 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h2)
  haveI : CharP F p := (algebraMap F M).charP (algebraMap F M).injective p
  have hka : ∀ c : ka, algebraMap K M (algebraMap ka K c) ∈ F := by
    intro c
    rw [hmemF]
    haveI := Fintype.ofFinite ka
    obtain ⟨n, -, hcard⟩ := FiniteField.card ka p
    exact ⟨n, n.pos, by rw [← map_pow, ← map_pow, ← hcard, FiniteField.pow_card]⟩
  have hadj : ∀ I : IntermediateField F M, ∀ S0 : Set K, (∀ s ∈ S0, algebraMap K M s ∈ I) →
      ∀ k ∈ IntermediateField.adjoin ka S0, algebraMap K M k ∈ I := by
    intro I S0 hS k hk
    induction hk using IntermediateField.adjoin_induction with
    | mem x hx => exact hS x hx
    | algebraMap x => exact I.algebraMap_mem ⟨_, hka x⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  obtain ⟨hfg, ⟨x0, hx0, halg⟩, -⟩ := hFF
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hfg
    let b := Module.finBasis K M
    refine ⟨t.image (algebraMap K M) ∪ Finset.univ.image (fun i => (b i : M)), ?_⟩
    rw [eq_top_iff]
    intro y _
    have hK : ∀ k : K, algebraMap K M k ∈ IntermediateField.adjoin F
        (((t.image (algebraMap K M) ∪ Finset.univ.image (fun i => (b i : M))) : Finset M) : Set M) := by
      intro k
      have hk : k ∈ IntermediateField.adjoin ka (t : Set K) := by rw [ht]; trivial
      exact hadj _ _ (fun s hs => IntermediateField.subset_adjoin _ _ (by
        simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image]
        exact Or.inl ⟨s, hs, rfl⟩)) k hk
    rw [← b.sum_repr y]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hK _) (IntermediateField.subset_adjoin _ _ (by simp))
  · refine ⟨algebraMap K M x0, ?_, ?_⟩
    · intro hx
      obtain ⟨n, hn, h⟩ := exists_pow_pow_eq_self_of_isAlgebraic p _ hx
      apply hx0
      refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_pow_sub_X_ne_zero ka (by omega) hp.one_lt, ?_⟩
      have h' : x0 ^ (p ^ n) = x0 := (algebraMap K M).injective (by rw [map_pow]; exact h)
      simp [h']
    · have hKalg : ∀ k : K, IsAlgebraic (IntermediateField.adjoin F ({algebraMap K M x0} : Set M))
          (algebraMap K M k) := by
        intro k
        have hmem : ∀ s : IntermediateField.adjoin ka ({x0} : Set K), algebraMap K M s ∈
            IntermediateField.adjoin F ({algebraMap K M x0} : Set M) := fun s =>
          hadj _ _ (fun s hs => by
            rw [Set.mem_singleton_iff.1 hs]; exact IntermediateField.mem_adjoin_simple_self _ _) s s.2
        let φ := RingHom.codRestrict ((algebraMap K M).comp
          (algebraMap (IntermediateField.adjoin ka ({x0} : Set K)) K)) _ hmem
        exact isAlgebraic_map_of_algebraMap_comm φ (algebraMap K M) (fun s => rfl) k (halg.isAlgebraic k)
      have hKC : ∀ k : K, algebraMap K M k ∈
          algebraicClosure (IntermediateField.adjoin F ({algebraMap K M x0} : Set M)) M :=
        fun k => mem_algebraicClosure_iff.2 (hKalg k)
      haveI : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M
      refine ⟨fun y => ?_⟩
      let φ2 := RingHom.codRestrict (algebraMap K M) _ hKC
      have hyC := isAlgebraic_map_of_algebraMap_comm φ2 (RingHom.id M) (fun k => rfl) y
        (Algebra.IsAlgebraic.isAlgebraic y)
      exact hyC.restrictScalars _
  · intro a ha
    obtain ⟨n, hn, h⟩ := exists_pow_pow_eq_self_of_isAlgebraic p a ha
    exact ⟨⟨a, (hmemF a).2 ⟨n, hn, h⟩⟩, rfl⟩

end G
end PadicSections
