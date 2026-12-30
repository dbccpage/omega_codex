import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.ClassGroup
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.FrobeniusPower

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem exists_castHom_eq_of_pow_char_eq_self {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p] (u : F)
    (hu : u ^ p = u) : ∃ j : ZMod p, ZMod.castHom (dvd_refl p) F j = u := by
  by_contra h
  push Not at h
  set P : F[X] := X ^ p - X with hP
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hdeg : P.natDegree = p := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [hdeg, natDegree_zero] at this
    omega
  have hroot : ∀ x : F, x ^ p = x → x ∈ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp [hP, hx]
  set S : Finset F := insert u (Finset.univ.image (ZMod.castHom (dvd_refl p) F)) with hS
  have hsub : S ⊆ P.roots.toFinset := by
    intro x hx
    rw [hS, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨j, -, rfl⟩
    · exact hroot _ hu
    · exact hroot _ (by rw [← map_pow, ZMod.pow_card])
  have hcS : S.card = p + 1 := by
    rw [hS, Finset.card_insert_of_notMem (by
      rw [Finset.mem_image]; rintro ⟨j, -, hj⟩; exact h j hj),
      Finset.card_image_of_injective _ (ZMod.castHom (dvd_refl p) F).injective,
      Finset.card_univ, ZMod.card]
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  omega

theorem isSeparable_of_artinSchreier_root {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] (y : HE.Cl K) (e : K)
    (h : y ^ p - y = algebraMap K (HE.Cl K) e) : IsSeparable K y := by
  set P : K[X] := X ^ p - X - C e with hP
  have hder : derivative P = -1 := by
    simp [hP, derivative_X_pow, CharP.cast_eq_zero]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  refine hsep.of_dvd (minpoly.dvd K y ?_)
  simp [hP, h]

theorem mem_range_algebraMap_of_isSeparable_of_fixed₃ {K : Type} [Field K] (y : HE.Cl K) (hs : IsSeparable K y)
    (hf : ∀ σ : HE.GK K, σ y = y) : y ∈ (algebraMap K (HE.Cl K)).range := by
  by_contra hy
  have hint : IsIntegral K y := hs.isIntegral
  have h1 : (minpoly K y).natDegree ≠ 1 := fun h => hy ((minpoly.natDegree_eq_one_iff).1 h)
  have h0 : 0 < (minpoly K y).natDegree := minpoly.natDegree_pos hint
  have hcard := card_rootSet_eq_natDegree (K := HE.Cl K) hs (IsAlgClosed.splits _)
  have hmem : y ∈ (minpoly K y).rootSet (HE.Cl K) := by
    rw [mem_rootSet]; exact ⟨minpoly.ne_zero hint, minpoly.aeval K y⟩
  obtain ⟨y', hy', hne⟩ : ∃ y' ∈ (minpoly K y).rootSet (HE.Cl K), y' ≠ y := by
    by_contra hc
    push Not at hc
    have : Fintype.card ((minpoly K y).rootSet (HE.Cl K)) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => Subtype.ext ((hc a a.2).trans (hc b b.2).symm))
    omega
  have : Normal K (HE.Cl K) := IsAlgClosure.normal K (HE.Cl K)
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic ((mem_rootSet.1 hy').2)
  exact hne (hσ.symm.trans (hf σ))

end FunctionFieldLFunctionRoots
end G
end PadicSections
