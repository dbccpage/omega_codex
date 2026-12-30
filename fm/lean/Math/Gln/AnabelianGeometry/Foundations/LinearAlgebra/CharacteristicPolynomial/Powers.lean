import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.PolynomialLemmas
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.CharacterPowers

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands.CharpolyPowSplitting

open Polynomial Matrix CharpolyRootsOfUnityProduct

variable {R : Type} [CommRing R]

theorem split_ext [Nontrivial R] {q : R[X]} (hq : q.Monic) :
    ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (f : R →+* S) (B : Multiset S),
      Function.Injective f ∧ q.map f = (B.map fun b => X - C b).prod := by
  obtain ⟨S, _, _, _, _, _, hS⟩ := hq.exists_splits_map
  obtain ⟨B, hB⟩ := Polynomial.splits_iff_exists_multiset.mp hS
  simp only [hq.map _, Monic.leadingCoeff, map_one, one_mul] at hB
  exact ⟨S, inferInstance, inferInstance, algebraMap R S, B,
    FaithfulSMul.algebraMap_injective R S, hB⟩

theorem card_eq [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hB : M.charpoly = (B.map fun b => X - C b).prod) : Multiset.card B = n := by
  have := M.charpoly_natDegree_eq_dim
  rw [hB, natDegree_multiset_prod_X_sub_C_eq_card] at this
  simpa using this

theorem pow_of_list [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hB : M.charpoly = (B.map fun b => X - C b).prod) (k : ℕ) (hk : 0 < k) (L : List R)
    (hL : (L.map fun z => 1 - C z * X).prod = 1 - X ^ k) :
    (M ^ k).charpoly = (B.map fun b => X - C (b ^ k)).prod := by
  have hc := card_eq M B hB
  have key := charpoly_of_rev (M ^ k) (B.map (· ^ k)) (by simp [hc])
  rw [Multiset.map_map, Multiset.map_map] at key
  refine key ?_
  apply expand_injective hk
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, ← det_comp]
  set N : Matrix (Fin n) (Fin n) R[X] := (X : R[X]) • M.map C with hN
  have e1 : (X ^ k : R[X]) • (M ^ k).map C = N ^ k := by rw [hN, _root_.smul_pow, Matrix.map_pow]
  have e2 : (1 : Matrix (Fin n) (Fin n) R[X]) - N ^ k = aeval N (1 - X ^ k : R[X]) := by simp
  rw [e1, e2, ← hL, map_list_prod, ← Matrix.coe_detMonoidHom, map_list_prod,
    List.map_map, List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe]
  simp only [Function.comp_def, Matrix.coe_detMonoidHom, aeval_one_sub, hN, smul_smul_X, det_comp,
    charpolyRev_of M B hB, multiset_prod_comp, Multiset.map_map]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [Multiset.prod_map_prod_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  rw [← Multiset.prod_coe, ← Multiset.map_coe] at hL
  have := congrArg (fun p => p.comp (C b * X)) hL
  simp only [multiset_prod_comp, Multiset.map_map, Function.comp_def, sub_comp, one_comp, mul_comp,
    C_comp, X_comp, pow_comp] at this
  rw [C_pow, ← mul_pow, ← this]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  ring

theorem map_lin {S : Type} [CommRing S] (f : R →+* S) (B : Multiset R) :
    ((B.map fun b => X - C b).prod).map f = ((B.map f).map fun b => X - C b).prod := by
  simp [Polynomial.map_multiset_prod]

theorem map_lin_pow {S : Type} [CommRing S] (f : R →+* S) (B : Multiset R) (k : ℕ) :
    ((B.map fun b => X - C (b ^ k)).prod).map f = ((B.map f).map fun b => X - C (b ^ k)).prod := by
  simp [Polynomial.map_multiset_prod]

theorem pow_of_split [Nontrivial R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (B : Multiset R)
    (hB : M.charpoly = (B.map fun b => X - C b).prod) (k : ℕ) :
    (M ^ k).charpoly = (B.map fun b => X - C (b ^ k)).prod := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Matrix.charpoly_one, card_eq M B hB]
  obtain ⟨S, _, _, f, Z, hf, hZ⟩ := split_ext (monic_X_pow_sub_C (1 : R) hk.ne')
  have hZ' : (X ^ k - C 1 : S[X]) = (Z.map fun b => X - C b).prod := by simpa using hZ
  have hc : Multiset.card Z = k := by
    rw [← natDegree_multiset_prod_X_sub_C_eq_card, ← hZ', natDegree_X_pow_sub_C]
  have r := reflect_prod Z
  rw [← hZ', hc, reflect_sub, reflect_monomial, revAt_le le_rfl, Nat.sub_self, reflect_C] at r
  apply Polynomial.map_injective f hf
  rw [← charpoly_map, Matrix.map_pow, map_lin_pow]
  refine pow_of_list _ _ (by rw [charpoly_map, hB, map_lin]) k hk Z.toList ?_
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, ← r]
  simp

end PadicSections.G.FunctionFieldLanglands.CharpolyPowSplitting

namespace PadicSections.G.FunctionFieldLanglands

open Polynomial Matrix CharpolyPowSplitting

theorem cyclotomicCharZPow_holds : CharpolyFactorPow := by
  intro R _ m m' j U₁ U₂ A _ h
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  obtain ⟨S, _, _, f, B, hf, hB⟩ := split_ext (charpoly_monic U₂)
  apply Polynomial.map_injective f hf
  have h2 := pow_of_split (U₂.map f) B (by rw [charpoly_map, hB]) j
  have h1 := pow_of_split (U₁.map f) (A.map f + B)
    (by rw [charpoly_map, h, Polynomial.map_mul, hB, map_lin, Multiset.map_add, Multiset.prod_add]) j
  rw [Polynomial.map_mul, ← charpoly_map, ← charpoly_map, Matrix.map_pow, Matrix.map_pow, h1, h2,
    map_lin_pow, Multiset.map_add, Multiset.prod_add]

end PadicSections.G.FunctionFieldLanglands
