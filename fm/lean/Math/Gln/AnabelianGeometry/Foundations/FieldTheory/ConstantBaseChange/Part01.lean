import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RootsOfUnityValuation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem exists_pow_pow_eq_self_of_root {k E : Type} [Field k] [Field E] [Finite k] (p : ℕ) [CharP k p]
    (emb : k →+* E) (R : k[X]) (hR : R ≠ 0) (a : E) (ha : R.eval₂ emb a = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ a ^ (p ^ m) = a := by
  let _ : Algebra k E := emb.toAlgebra
  have halg : IsAlgebraic k a := ⟨R, hR, by rw [aeval_def]; exact ha⟩
  have : FiniteDimensional k (IntermediateField.adjoin k ({a} : Set E)) := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : Finite (IntermediateField.adjoin k ({a} : Set E)) := Module.finite_of_finite k
  letI := Fintype.ofFinite (IntermediateField.adjoin k ({a} : Set E))
  have : CharP (IntermediateField.adjoin k ({a} : Set E)) p := charP_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k ({a} : Set E))).injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card (IntermediateField.adjoin k ({a} : Set E)) p
  refine ⟨m, m.pos, ?_⟩
  have := FiniteField.pow_card (⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ : (IntermediateField.adjoin k ({a} : Set E)))
  rw [hm] at this
  exact congrArg Subtype.val this

theorem exists_forall_root_pow_pow_eq_self {k E : Type} [Field k] [Field E] [Finite k] (p : ℕ) [CharP k p]
    (emb : k →+* E) (R : k[X]) (hR : R ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : E, R.eval₂ emb a = 0 → a ^ (p ^ m) = a := by
  classical
  have key := exists_pow_pow_eq_self_of_root p emb R hR
  let f : E → ℕ := fun a => if h : R.eval₂ emb a = 0 then Classical.choose (key a h) else 1
  have hf1 : ∀ a, 1 ≤ f a := by
    intro a
    simp only [f]
    split_ifs with h
    · exact (Classical.choose_spec (key a h)).1
    · exact le_rfl
  have hf2 : ∀ a, R.eval₂ emb a = 0 → a ^ (p ^ f a) = a := by
    intro a h
    simp only [f, dif_pos h]
    exact (Classical.choose_spec (key a h)).2
  set Z := (R.map emb).roots.toFinset
  refine ⟨∏ a ∈ Z, f a, Finset.one_le_prod' (fun a _ => hf1 a), ?_⟩
  intro a ha
  have hmem : a ∈ Z := by
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hR), IsRoot, eval_map]
    exact ha
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem f hmem
  rw [ht]
  exact pow_pow_mul_eq_self_of_fixed₃ p (f a) t a (hf2 a ha)

def constantsToConstantExtension {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type) [Field k]
    [Algebra k K2] (p n : ℕ) : k →+* constantExtensionInClosure K2 p n :=
  (IntermediateField.inclusion (le_constantExtension K2 p n)).toRingHom.comp (algebraMap k K2)

theorem constantsToConstantExtension_comp {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (p n : ℕ) :
    ((constantExtensionInClosure K2 p n).val : constantExtensionInClosure K2 p n →ₐ[K'] Cl K').toRingHom.comp
      (constantsToConstantExtension K2 k p n) = constantsEmbedding₂ K2 k := by
  ext x
  rfl

theorem splits_map_constantsToConstantExtension {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (p n : ℕ) (R : k[X]) (hR : R ≠ 0)
    (hpow : ∀ a : Cl K', R.eval₂ (constantsEmbedding₂ K2 k) a = 0 → a ^ (p ^ n) = a) :
    (R.map (constantsToConstantExtension K2 k p n)).Splits ∧
      ∀ b ∈ (R.map (constantsToConstantExtension K2 k p n)).roots,
        R.eval₂ (constantsEmbedding₂ K2 k) (b : Cl K') = 0 ∧ (b : Cl K') ^ (p ^ n) = b := by
  set ι := ((constantExtensionInClosure K2 p n).val : constantExtensionInClosure K2 p n →ₐ[K'] Cl K').toRingHom
  have hmap : (R.map (constantsToConstantExtension K2 k p n)).map ι = R.map (constantsEmbedding₂ K2 k) := by
    rw [Polynomial.map_map, constantsToConstantExtension_comp]
  have hev : ∀ b : constantExtensionInClosure K2 p n, (R.map (constantsToConstantExtension K2 k p n)).IsRoot b →
      R.eval₂ (constantsEmbedding₂ K2 k) (b : Cl K') = 0 := by
    intro b hb
    have := congrArg ι hb
    rw [map_zero, ← Polynomial.eval_map_apply, hmap, eval_map] at this
    exact this
  refine ⟨Splits.of_splits_map_of_injective (i := ι) ι.injective ?_ ?_, ?_⟩
  · rw [hmap]; exact IsAlgClosed.splits _
  · intro a ha
    rw [hmap, mem_roots (Polynomial.map_ne_zero hR), IsRoot, eval_map] at ha
    exact ⟨⟨a, mem_constantExtension_of_pow_eq_self K2 p n a (hpow a ha)⟩, rfl⟩
  · intro b hb
    have h1 := hev b (isRoot_of_mem_roots hb)
    exact ⟨h1, hpow _ h1⟩

end KummerReductionSourceData
end G
end PadicSections
