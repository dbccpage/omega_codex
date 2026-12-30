import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs

namespace PadicSections
namespace H

open PadicSections.B Polynomial

lemma degree_X_add_C_lt_of_two_le (q : ℕ) (hq : 2 ≤ q) {K : Type} [CommRing K] (c : K) :
    (X + C c).degree < (q : WithBot ℕ) := by
  have h1 : (X + C c).degree ≤ 1 := by
    refine (degree_add_le _ _).trans (max_le degree_X_le ?_)
    exact (degree_C_le).trans (by decide)
  exact lt_of_le_of_lt h1 (by exact_mod_cast (show 1 < q by omega))

lemma monic_X_pow_sub_X_sub_C_X_sq (q : ℕ) (hq : 2 ≤ q) (k : Type) [Field k] :
    (X ^ q - X - C (X ^ 2) : Polynomial (Polynomial k)).Monic := by
  rw [sub_sub]; exact monic_X_pow_sub (degree_X_add_C_lt_of_two_le q hq (X ^ 2 : Polynomial k))

lemma degree_X_pow_sub_X_sub_C_X_sq_ne_zero (q : ℕ) (hq : 2 ≤ q) (k : Type) [Field k] :
    (X ^ q - X - C (X ^ 2) : Polynomial (Polynomial k)).degree ≠ 0 := by
  rw [sub_sub, degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_X_add_C_lt_of_two_le q hq (X ^ 2 : Polynomial k)),
    degree_X_pow]
  exact_mod_cast (show q ≠ 0 by omega)

lemma artinSchreierRing_mem_adjoin (q : ℕ) (k : Type) [Field k] (a : ArtinSchreierRing q k) :
    a ∈ Algebra.adjoin k ({AdjoinRoot.of _ X, AdjoinRoot.root _} : Set (ArtinSchreierRing q k)) := by
  set S := Algebra.adjoin k ({AdjoinRoot.of _ X, AdjoinRoot.root _} : Set (ArtinSchreierRing q k))
  have hof : ∀ b : Polynomial k, AdjoinRoot.of (X ^ q - X - C (X ^ 2)) b ∈ S := by
    intro b
    induction b using Polynomial.induction_on with
    | C c =>
      have : AdjoinRoot.of (X ^ q - X - C (X ^ 2)) (C c) = algebraMap k (ArtinSchreierRing q k) c := rfl
      rw [this]; exact S.algebraMap_mem c
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
    | monomial n c _ =>
      rw [map_mul, map_pow (AdjoinRoot.of (X ^ q - X - C (X ^ 2))) X (n + 1)]
      have : AdjoinRoot.of (X ^ q - X - C (X ^ 2)) (C c) = algebraMap k (ArtinSchreierRing q k) c := rfl
      rw [this]
      exact S.mul_mem (S.algebraMap_mem c)
        (S.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) _)
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C c => rw [AdjoinRoot.mk_C]; exact hof c
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
    | monomial n c _ =>
      rw [map_mul, map_pow (AdjoinRoot.mk (X ^ q - X - C (X ^ 2))) X (n + 1), AdjoinRoot.mk_C,
        AdjoinRoot.mk_X]
      exact S.mul_mem (hof c) (S.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)) _)

lemma artinSchreier_root_pow_sub_sub_sq_eq_zero (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] :
    ArtinSchreierRoot q k ^ q - ArtinSchreierRoot q k - ArtinSchreierBaseCoord q k ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ q - X - C (X ^ 2) : Polynomial (Polynomial k))
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h
  have e : AdjoinRoot.of (X ^ q - X - C (X ^ 2)) (X ^ 2 : Polynomial k) =
      AdjoinRoot.of (X ^ q - X - C (X ^ 2)) X ^ 2 := map_pow _ _ _
  rw [e] at h
  unfold ArtinSchreierRoot ArtinSchreierBaseCoord
  rw [← map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)),
    ← map_pow (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)),
    ← map_sub (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)),
    ← map_sub (algebraMap (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)), h, map_zero]

lemma artinSchreier_ring_mem_adjoin (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] (c : ArtinSchreierRing q k) : algebraMap _ (ArtinSchreierFunctionField q k) c ∈
    IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k, ArtinSchreierRoot q k} : Set (ArtinSchreierFunctionField q k)) := by
  have hle : Algebra.adjoin k ({AdjoinRoot.of _ X, AdjoinRoot.root _} : Set (ArtinSchreierRing q k)) ≤
      (IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k, ArtinSchreierRoot q k} : Set (ArtinSchreierFunctionField q k))).toSubalgebra.comap
        (IsScalarTower.toAlgHom k (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)) := by
    rw [Algebra.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  exact hle (artinSchreierRing_mem_adjoin q k c)

lemma artinSchreier_adjoin_eq_top (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] :
    IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k, ArtinSchreierRoot q k} : Set (ArtinSchreierFunctionField q k)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := ArtinSchreierRing q k) x
  exact div_mem (artinSchreier_ring_mem_adjoin q k a) (artinSchreier_ring_mem_adjoin q k b)

lemma transcendental_artinSchreierBaseCoord (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] (hq : 2 ≤ q) : Transcendental k (ArtinSchreierBaseCoord q k) := by
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have e : aeval (AdjoinRoot.of (X ^ q - X - C (X ^ 2)) (X : Polynomial k)) p =
      AdjoinRoot.of (X ^ q - X - C (X ^ 2)) p :=
    (aeval_algHom_apply (IsScalarTower.toAlgHom k (Polynomial k) (ArtinSchreierRing q k)) X p).trans
      (by rw [aeval_X_left_apply]; rfl)
  have h1 : AdjoinRoot.of (X ^ q - X - C (X ^ 2)) p = 0 := by
    apply IsFractionRing.injective (ArtinSchreierRing q k) (ArtinSchreierFunctionField q k)
    rw [map_zero, ← e, ← aeval_algebraMap_apply]
    exact hp
  exact AdjoinRoot.of.injective_of_degree_ne_zero (degree_X_pow_sub_X_sub_C_X_sq_ne_zero q hq k) (h1.trans (map_zero _).symm)

lemma artinSchreier_root_isAlgebraic (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] (hq : 2 ≤ q) :
    IsAlgebraic (IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k))) (ArtinSchreierRoot q k) := by
  have hmem : ArtinSchreierBaseCoord q k ^ 2 ∈ IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)) :=
    IntermediateField.pow_mem _ (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) 2
  let c : IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)) := ⟨ArtinSchreierBaseCoord q k ^ 2, hmem⟩
  refine ⟨X ^ q - X - C c, ?_, ?_⟩
  · rw [sub_sub (X ^ q) X (C c)]; exact (monic_X_pow_sub (degree_X_add_C_lt_of_two_le q hq c)).ne_zero
  · rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
    exact artinSchreier_root_pow_sub_sub_sq_eq_zero q k

lemma isAlgebraic_artinSchreierFunctionField (q : ℕ) (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] (hq : 2 ≤ q) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)))
      (ArtinSchreierFunctionField q k) := by
  have hle : IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k, ArtinSchreierRoot q k} : Set (ArtinSchreierFunctionField q k)) ≤
      (algebraicClosure (IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k)))
        (ArtinSchreierFunctionField q k)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (rfl | rfl)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨ArtinSchreierBaseCoord q k, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩ :
          IntermediateField.adjoin k ({ArtinSchreierBaseCoord q k} : Set (ArtinSchreierFunctionField q k))))
    · exact mem_algebraicClosure_iff.mpr (artinSchreier_root_isAlgebraic q k hq)
  rw [artinSchreier_adjoin_eq_top q k] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hle IntermediateField.mem_top)⟩

end H
end PadicSections
