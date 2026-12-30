import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedAlgebraic

open Polynomial IntermediateField

theorem exists_frobenius_pow_fixed_of_isAlgebraic {k E : Type*} [Field k] [Field E] [Algebra k E] [Finite k]
    (p : ℕ) [Fact p.Prime] [CharP E p] {a : E} (ha : IsAlgebraic k a) :
    ∃ e : ℕ, 1 ≤ e ∧ a ^ (p ^ e) = a := by
  have hi : IsIntegral k a := ha.isIntegral
  have : FiniteDimensional k k⟮a⟯ := IntermediateField.adjoin.finiteDimensional hi
  haveI : Finite k⟮a⟯ := Module.finite_of_finite k
  haveI : Fintype k⟮a⟯ := Fintype.ofFinite _
  have : CharP k⟮a⟯ p := (RingHom.charP_iff_charP (algebraMap k⟮a⟯ E) p).mpr inferInstance
  obtain ⟨n, -, hn⟩ := FiniteField.card k⟮a⟯ p
  refine ⟨n, n.2, ?_⟩
  have h := FiniteField.pow_card (⟨a, IntermediateField.mem_adjoin_simple_self k a⟩ : k⟮a⟯)
  rw [hn] at h
  exact congrArg Subtype.val h

theorem isAlgebraic_of_frobenius_pow_fixed (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
    (p : ℕ) [Fact p.Prime] {a : E} {e : ℕ} (he : 1 ≤ e) (ha : a ^ (p ^ e) = a) :
    IsAlgebraic K a := by
  have hq : 1 < p ^ e := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  refine ⟨X ^ (p ^ e) - X, FiniteField.X_pow_card_sub_X_ne_zero K hq, ?_⟩
  simp [ha]

theorem exists_monic_natDegree_le_finrank_aeval_eq_zero {k M E : Type*} [Field k] [Field M] [Field E] [Algebra k M]
    [Algebra M E] [Algebra k E] [IsScalarTower k M E] (p : ℕ) [Fact p.Prime] [CharP M p]
    [FiniteDimensional M E]
    (hc : ∀ c : M, IsAlgebraic k c → c ∈ Set.range (algebraMap k M))
    {a : E} {e : ℕ} (he : 1 ≤ e) (ha : a ^ (p ^ e) = a) :
    ∃ g : k[X], g.Monic ∧ g.natDegree ≤ Module.finrank M E ∧ aeval a g = 0 := by
  have : CharP E p := (RingHom.charP_iff_charP (algebraMap M E) p).mp inferInstance
  set f := minpoly M a with hf
  have hint : IsIntegral M a := IsIntegral.of_finite M a
  have hmon : f.Monic := minpoly.monic hint
  set φ := iterateFrobenius M p e with hφ
  have hcomp : (algebraMap M E).comp φ = (iterateFrobenius E p e).comp (algebraMap M E) := by
    ext c; simp [hφ, iterateFrobenius_def]
  have hroot : aeval a (f.map φ) = 0 := by
    have h1 := hom_eval₂ f (algebraMap M E) (iterateFrobenius E p e) a
    have h2 : iterateFrobenius E p e a = a := ha
    rw [h2, ← hcomp] at h1
    rw [aeval_def, eval₂_map, ← h1, ← aeval_def, hf, minpoly.aeval, map_zero]
  have hdvd : f ∣ f.map φ := minpoly.dvd M a hroot
  have hdeg : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective φ.injective f
  have heq : f.map φ = f := eq_of_monic_of_dvd_of_natDegree_le hmon (hmon.map φ) hdvd hdeg.le
  have hlift : f ∈ lifts (algebraMap k M) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply hc
    have h3 : (f.coeff i) ^ (p ^ e) = f.coeff i := by
      have h4 := congrArg (fun g => g.coeff i) heq
      simpa [coeff_map, hφ, iterateFrobenius_def] using h4
    exact isAlgebraic_of_frobenius_pow_fixed k p he h3
  obtain ⟨g, hgm, hgd, hgmon⟩ := lifts_and_natDegree_eq_and_monic hlift hmon
  refine ⟨g, hgmon, ?_, ?_⟩
  · rw [hgd]; exact minpoly.natDegree_le a
  · rw [← aeval_map_algebraMap M, hgm]; exact minpoly.aeval M a

theorem finite_frobenius_pow_fixed_elements {k M E : Type*} [Field k] [Field M] [Field E] [Algebra k M]
    [Algebra M E] [Algebra k E] [IsScalarTower k M E] [Finite k] (p : ℕ) [Fact p.Prime]
    [CharP M p] [FiniteDimensional M E]
    (hc : ∀ c : M, IsAlgebraic k c → c ∈ Set.range (algebraMap k M)) :
    {a : E | ∃ e : ℕ, 1 ≤ e ∧ a ^ (p ^ e) = a}.Finite := by
  classical
  set d := Module.finrank M E
  set G : Set k[X] := {g | g.Monic ∧ g.natDegree ≤ d} with hGdef
  have hG : G.Finite := by
    have hinj : Set.InjOn (fun g : k[X] => fun i : Fin (d + 1) => g.coeff i) G := by
      intro g hg g' hg' h
      ext i
      by_cases hi : i ≤ d
      · exact congrFun h ⟨i, by omega⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.2; omega),
          coeff_eq_zero_of_natDegree_lt (by have := hg'.2; omega)]
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  have hsub : {a : E | ∃ e : ℕ, 1 ≤ e ∧ a ^ (p ^ e) = a} ⊆ ⋃ g ∈ G, {a : E | aeval a g = 0} := by
    rintro a ⟨e, he, ha⟩
    obtain ⟨g, hm, hd, hg⟩ := exists_monic_natDegree_le_finrank_aeval_eq_zero p hc he ha
    exact Set.mem_biUnion (show g ∈ G from ⟨hm, hd⟩) hg
  refine Set.Finite.subset (hG.biUnion fun g hg => ?_) hsub
  have hne : g.map (algebraMap k E) ≠ 0 := Polynomial.map_ne_zero hg.1.ne_zero
  refine ((g.map (algebraMap k E)).roots.toFinset.finite_toSet).subset fun a ha => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hne, IsRoot, eval_map_algebraMap]
  exact ha

end FrobeniusFixedAlgebraic
end G
end PadicSections
