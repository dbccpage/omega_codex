import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootAdjunctionDegree

namespace PadicSections
namespace G

open IntermediateField in
theorem exists_galois_prime_pow_finrank_root_mem {B L : Type} [Field B] [Field L] [Algebra B L] [Normal B L] {l : ℕ}
    (hl : l.Prime) (hl0 : (l : L) ≠ 0) (E : IntermediateField B L) [FiniteDimensional B E]
    [IsGalois B E] {a : ℕ} (ha : Module.finrank B E = l ^ a) {ζ : L}
    (hζ : IsPrimitiveRoot ζ l) (hζE : ζ ∈ E) (f : E) (hf : f ≠ 0) {y : L}
    (hy : y ^ l = f) :
    ∃ N : IntermediateField B L, FiniteDimensional B N ∧ IsGalois B N ∧
      (∃ c, Module.finrank B N = l ^ c) ∧ y ∈ N := by
  classical
  let T : Finset L := Finset.univ.image (fun τ : E ≃ₐ[B] E => ((τ f : E) : L))
  let R : Finset L := T.biUnion (fun c => (Polynomial.nthRoots l c).toFinset)
  have hR : ∀ w, w ∈ R ↔ ∃ τ : E ≃ₐ[B] E, w ^ l = τ f := by
    intro w
    simp only [R, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Multiset.mem_toFinset, Polynomial.mem_nthRoots hl.pos]
    constructor
    · rintro ⟨c, ⟨τ, rfl⟩, h⟩
      exact ⟨τ, h⟩
    · rintro ⟨τ, h⟩
      exact ⟨_, ⟨τ, rfl⟩, h⟩
  let N : IntermediateField B L := adjoin B ((E : Set L) ∪ (R : Set L))
  have hEN : E ≤ N := fun x hx => subset_adjoin B _ (Or.inl hx)
  have hyN : y ∈ N := subset_adjoin B _ (Or.inr ((hR y).2 ⟨1, by simpa using hy⟩))
  obtain ⟨k, hk⟩ := relfinrank_adjoin_roots_eq_prime_pow hl E hζ hζE R (fun w hw => by
    obtain ⟨τ, hτ⟩ := (hR w).1 hw
    rw [hτ]
    exact (τ f).2)
  have hdeg : Module.finrank B N = l ^ (a + k) := by
    rw [← relfinrank_bot_left, ← relfinrank_mul_relfinrank bot_le hEN, relfinrank_bot_left, ha,
      hk, pow_add]
  have hfin : FiniteDimensional B N :=
    Module.finite_of_finrank_pos (by rw [hdeg]; exact pow_pos hl.pos _)
  have hsep : Algebra.IsSeparable B N := by
    rw [← le_separableClosure_iff B L]
    apply adjoin_le_iff.2
    rintro x (hx | hx)
    · have h1 := Algebra.IsSeparable.isSeparable B (⟨x, hx⟩ : E)
      apply mem_separableClosure_iff.2
      unfold IsSeparable at h1 ⊢
      rw [← minpoly.algebraMap_eq (algebraMap E L).injective] at h1
      exact h1
    · obtain ⟨τ, hτ⟩ := (hR x).1 hx
      have hc0 : τ f ≠ 0 := fun h => hf (τ.injective (h.trans (map_zero τ).symm))
      have hlE : ((l : ℕ) : E) ≠ 0 := fun h => hl0 (by
        have := congrArg (algebraMap E L) h
        simpa using this)
      have hps := Polynomial.separable_X_pow_sub_C (τ f) hlE hc0
      have h2 : IsSeparable E x := hps.of_dvd (minpoly.dvd E x (by simp [hτ]))
      apply mem_separableClosure_iff.2
      exact IsSeparable.of_algebra_isSeparable_of_isSeparable B h2
  have hnorm : Normal B N := by
    rw [normal_iff_forall_map_le']
    intro σ
    show (adjoin B ((E : Set L) ∪ (R : Set L))).map (σ : L →ₐ[B] L) ≤
      adjoin B ((E : Set L) ∪ (R : Set L))
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hx | hx
    · exact subset_adjoin B _ (Or.inl
        ((normal_iff_forall_map_le'.1 (inferInstance : Normal B E) σ) ⟨x, hx, rfl⟩))
    · obtain ⟨τ, hτ⟩ := (hR x).1 hx
      refine subset_adjoin B _ (Or.inr ((hR _).2 ⟨τ.trans (σ.restrictNormal E), ?_⟩))
      rw [← map_pow, hτ, AlgEquiv.trans_apply]
      exact (AlgEquiv.restrictNormal_commutes σ E (τ f)).symm
  exact ⟨N, hfin, isGalois_iff.2 ⟨hsep, hnorm⟩, ⟨a + k, hdeg⟩, hyN⟩

theorem exists_pow_eq_in_maxProL {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
    (hl : l.Prime) (hl0 : (l : ka) ≠ 0) (f : M ka K l) : ∃ y : M ka K l, y ^ l = f := by
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, zero_pow hl.ne_zero]⟩
  have hlK : (l : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ka K)]; exact (map_ne_zero _).2 hl0
  have hlL : (l : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K))]; exact (map_ne_zero _).2 hlK
  have : NeZero (l : K) := ⟨hlK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) l
  have hζK : ζ ∈ ConstantFieldCompositum₃ ka K :=
    mem_constantExtension_of_mem_constSet (mem_constSet_of_pow_prime_pow_eq_one hl hl0 (a := 1) (by rw [pow_one]; exact hζ.pow_eq_one))
  obtain ⟨E, hfin, hgal, ⟨a, ha⟩, hfE⟩ := mem_proL_iff_exists_galois_prime_pow hl f.2
  have hζE : ζ ∈ E := by simpa using E.algebraMap_mem ⟨ζ, hζK⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f : AlgebraicClosure K) hl.pos
  have : Normal (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
    Normal.tower_top_of_normal K (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)
  have hf' : (⟨f, hfE⟩ : E) ≠ 0 := fun h => hf (Subtype.ext (by
    simpa using congrArg Subtype.val h))
  obtain ⟨N, hNf, hNg, ⟨c, hc⟩, hyN⟩ := exists_galois_prime_pow_finrank_root_mem hl hlL E ha hζ hζE ⟨f, hfE⟩ hf' hy
  have hle : N ≤ proL ka K l :=
    le_iSup (fun E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a} => E.1) ⟨N, hNf, hNg, c, hc⟩
  exact ⟨⟨y, (IntermediateField.mem_restrictScalars _).2 (hle hyN)⟩, Subtype.ext hy⟩

theorem ksDiv : MaxProLIsDivisible := by
  intro l ka K _ _ _ _ hl hl0 f a
  induction a with
  | zero => exact ⟨f, by simp⟩
  | succ a ih =>
    obtain ⟨y1, hy1⟩ := ih
    obtain ⟨y, hy⟩ := exists_pow_eq_in_maxProL hl hl0 y1
    exact ⟨y, by rw [pow_succ', pow_mul, hy, hy1]⟩

end G
end PadicSections
