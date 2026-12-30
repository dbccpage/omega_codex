import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.Reduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Divisible
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TrivialValuationRing

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem unramifiedOff_univ (E : IntermediateField L A) [FiniteDimensional L E] :
    twUnramOff k L A Set.univ E := by
  intro W hW hk hn
  exfalso
  apply hn
  exact ⟨⟨W.comap (algebraMap L E), fun c => ValuationSubring.mem_comap.2 (hk c),
    fun h => hW (top_of_comap W h)⟩, trivial, rfl⟩

theorem exists_galois_finrank_pow_of_mem_maximalProL {l : ℕ} (hl : l.Prime) {f : A} (hf : f ∈ maximalProLExtension k L A l) :
    ∃ E : IntermediateField L A, FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ f ∈ E := by
  let ι := {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
    (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A Set.univ E}
  have hne : Nonempty ι := ⟨⟨⊥, inferInstance, inferInstance, ⟨0, by simp⟩, unramifiedOff_univ ⊥⟩⟩
  have hdir : Directed (· ≤ ·) (fun E : ι => E.1) := by
    rintro ⟨E1, f1, g1, ⟨a, ha⟩, -⟩ ⟨E2, f2, g2, ⟨b, hb⟩, -⟩
    obtain ⟨c, hc⟩ := exists_finrank_sup_eq_prime_pow hl E1 E2 ha hb
    have : IsGalois L ↥(E1 ⊔ E2) := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
    exact ⟨⟨E1 ⊔ E2, inferInstance, this, ⟨c, hc⟩, unramifiedOff_univ _⟩, le_sup_left, le_sup_right⟩
  have h := hf
  unfold maximalProLExtension twT at h
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir] at h
  obtain ⟨E, hE⟩ := Set.mem_iUnion.1 h
  exact ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, hE⟩

theorem exists_pow_prime_eq_tower {l : ℕ} (hk : IsAlgClosed k) (hA : IsAlgClosed A)
    (hAl : Algebra.IsAlgebraic L A) (hl : l.Prime) (hl0 : (l : k) ≠ 0) (f : maximalProLExtension k L A l) :
    ∃ y : maximalProLExtension k L A l, y ^ l = f := by
  by_cases hf : f = 0
  · exact ⟨0, by rw [hf, zero_pow hl.ne_zero]⟩
  have := hk
  have : IsAlgClosure L A := ⟨hA, hAl⟩
  have hlA : (l : A) ≠ 0 := by
    rw [← map_natCast (algebraMap L A), ← map_natCast (algebraMap k L)]
    exact (map_ne_zero _).2 ((map_ne_zero _).2 hl0)
  have : NeZero (l : k) := ⟨hl0⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  have hζ : IsPrimitiveRoot (algebraMap L A (algebraMap k L ξ)) l :=
    hξ.map_of_injective (f := (algebraMap L A).comp (algebraMap k L))
      ((algebraMap L A).comp (algebraMap k L)).injective
  obtain ⟨E, hfin, hgal, ⟨a, ha⟩, hfE⟩ := exists_galois_finrank_pow_of_mem_maximalProL (k := k) hl f.2
  have hζE : algebraMap L A (algebraMap k L ξ) ∈ E := E.algebraMap_mem _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (f : A) hl.pos
  have hf' : (⟨f, hfE⟩ : E) ≠ 0 := fun h => hf (Subtype.ext (by
    simpa using congrArg Subtype.val h))
  obtain ⟨N, hNf, hNg, ⟨c, hc⟩, hyN⟩ := exists_galois_prime_pow_finrank_root_mem hl hlA E ha hζ hζE ⟨f, hfE⟩ hf' hy
  have hle : N ≤ maximalProLExtension k L A l := by
    have := hNf
    show N ≤ twT k L A l Set.univ
    unfold twT
    exact le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A Set.univ E} => E.1)
      ⟨N, hNf, hNg, ⟨c, hc⟩, unramifiedOff_univ N⟩
  exact ⟨⟨y, hle hyN⟩, Subtype.ext hy⟩

theorem towerPrimeDivisible_holds : TowerPrimeDivisible := by
  intro l k L A _ _ _ _ _ hk hA hAl hl hl0 f a
  induction a with
  | zero => exact ⟨f, by simp⟩
  | succ a ih =>
    obtain ⟨y1, hy1⟩ := ih
    obtain ⟨y, hy⟩ := exists_pow_prime_eq_tower hk hA hAl hl hl0 y1
    exact ⟨y, by rw [pow_succ', pow_mul, hy, hy1]⟩

end G
end PadicSections

end
