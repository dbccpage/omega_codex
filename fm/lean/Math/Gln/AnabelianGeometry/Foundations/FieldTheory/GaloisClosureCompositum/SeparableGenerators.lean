import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.ConstantsInclusion

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE IntermediateField Polynomial

abbrev adjoinBaseInClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (y : K2)
    (p n : ℕ) (k3 : Type) [Field k3] [Algebra k3 (constantExtensionInClosure K2 p n)] :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    IntermediateField k3 (Cl K') :=
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  adjoin k3 {((y : K2) : Cl K')}

theorem adjoinToClosure_mem_adjoinBaseInClosure {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (hk : Finite k) (p n : ℕ) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n))
    (a : adjoin k {y}) :
    adjoinToClosure K2 k y a ∈ adjoinBaseInClosure K2 y p n k3 := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  obtain ⟨a, ha⟩ := a
  show ((a : K2) : Cl K') ∈ adjoin k3 {((y : K2) : Cl K')}
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact subset_adjoin _ _ rfl
  | algebraMap c =>
    obtain ⟨b, hb⟩ := exists_algebraMap_eq_constantsEmbedding K2 k hk p n k3 hF3 c
    have : algebraMap k3 (Cl K') b = constantsEmbedding₂ K2 k c := hb
    rw [show ((algebraMap k K2 c : K2) : Cl K') = constantsEmbedding₂ K2 k c from rfl, ← this]
    exact IntermediateField.algebraMap_mem _ b
  | add x z _ _ h1 h2 =>
    push_cast
    exact add_mem h1 h2
  | inv x _ h1 =>
    push_cast
    exact inv_mem h1
  | mul x z _ _ h1 h2 =>
    push_cast
    exact mul_mem h1 h2

def compositumGenerators {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) (p n : ℕ) : Set (Cl K') :=
  minpolyRootsSet K2 k y ∪ {x | x ^ (p ^ n) = x}

theorem compositumGenerators_separable {K' : Type} [Field K'] (K2 : IntermediateField K' (Cl K')) (k : Type)
    [Field k] [Algebra k K2] (y : K2) {p n : ℕ} (hk : Finite k) (hch : CharP k p) (hn : 1 ≤ n)
    (hsep : Algebra.IsSeparable (adjoin k {y}) K2) (k3 : Type) [Field k3]
    [Algebra k3 (constantExtensionInClosure K2 p n)] (hF3 : B.IsFunField k3 (constantExtensionInClosure K2 p n)) :
    letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
    ∀ z ∈ compositumGenerators K2 k y p n, IsSeparable (adjoinBaseInClosure K2 y p n k3) z ∧
      (minpoly (adjoinBaseInClosure K2 y p n k3) z).rootSet (Cl K') ⊆ compositumGenerators K2 k y p n := by
  letI := closureAlgebra (constantExtensionInClosure K2 p n) k3
  set Bc := adjoinBaseInClosure K2 y p n k3
  rintro z (⟨x, hx⟩ | hz)
  · let ψ : adjoin k {y} →+* Bc :=
      (adjoinToClosure K2 k y).codRestrict Bc (adjoinToClosure_mem_adjoinBaseInClosure K2 k y hk p n k3 hF3)
    set m := (minpoly (adjoin k {y}) x).map ψ
    have hmap : m.map (algebraMap Bc (Cl K')) = (minpoly (adjoin k {y}) x).map (adjoinToClosure K2 k y) := by
      rw [Polynomial.map_map]; rfl
    have hm : aeval z m = 0 := by
      rw [aeval_def, ← eval_map, hmap]; exact hx
    have hdvd := minpoly.dvd Bc z hm
    have hms : m.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable (adjoin k {y}) x)
    refine ⟨hms.of_dvd hdvd, fun w hw => Or.inl ⟨x, ?_⟩⟩
    rw [mem_rootSet'] at hw
    obtain ⟨c, hc⟩ := hdvd
    have : aeval w m = 0 := by rw [hc, map_mul, hw.2, zero_mul]
    rw [aeval_def, ← eval_map, hmap] at this
    exact this
  · have h1 : CharP K2 p := (Algebra.charP_iff k K2 p).1 hch
    have h2 : CharP (Cl K') p := (Algebra.charP_iff K2 (Cl K') p).1 h1
    have h3 : CharP Bc p := (Algebra.charP_iff Bc (Cl K') p).2 h2
    have hp : p ∣ p ^ n := dvd_pow_self p (by omega)
    set m : Polynomial Bc := X ^ (p ^ n) - X
    have hm : aeval z m = 0 := by
      simp only [m, map_sub, map_pow, aeval_X]; rw [hz]; exact sub_self z
    have hdvd := minpoly.dvd Bc z hm
    have hms : m.Separable := galois_poly_separable p (p ^ n) hp
    refine ⟨hms.of_dvd hdvd, fun w hw => Or.inr ?_⟩
    rw [mem_rootSet'] at hw
    obtain ⟨c, hc⟩ := hdvd
    have : aeval w m = 0 := by rw [hc, map_mul, hw.2, zero_mul]
    simp only [m, map_sub, map_pow, aeval_X] at this
    exact sub_eq_zero.1 this

end KummerReductionSourceData
end G
end PadicSections
