import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.Triangularisation
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.Minors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open Matrix ArtinAllFieldsProofs.PotentialDiagonalisability Polynomial

variable {K : Type} [Field K] {n : ℕ}

theorem minorsM_one (i : ℕ) : minorsM i (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext s t
  simp only [minorsM]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    convert Matrix.det_one (n := Fin i) (R := K) using 2
    exact Matrix.submatrix_one_embedding (s.1.orderEmbOfFin s.2).toEmbedding
  · rw [Matrix.one_apply_ne hst]
    obtain ⟨l, hls, hlt⟩ : ∃ l ∈ s.1, l ∉ t.1 := by
      by_contra hcon
      push Not at hcon
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [s.2, t.2])))
    obtain ⟨k, hk⟩ : ∃ k, s.1.orderEmbOfFin s.2 k = l := by
      have hy : l ∈ Set.range (s.1.orderEmbOfFin s.2) := by rw [Finset.range_orderEmbOfFin]; exact hls
      exact hy
    refine Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_
    rw [Matrix.submatrix_apply, Matrix.one_apply_ne]
    rw [hk]
    intro he
    exact hlt (he ▸ Finset.orderEmbOfFin_mem t.1 t.2 j)

def key {i : ℕ} (s : {s : Finset (Fin n) // s.card = i}) : Lex (Fin i → ℕ) :=
  toLex fun k => ((s.1.orderEmbOfFin s.2 k : Fin n) : ℕ)

theorem key_injective (i : ℕ) : Function.Injective (key (n := n) (i := i)) := by
  intro s t hst
  have h : ∀ k, s.1.orderEmbOfFin s.2 k = t.1.orderEmbOfFin t.2 k := fun k =>
    Fin.ext (congrFun (toLex.injective hst) k)
  apply Subtype.ext
  have hfun : ⇑(s.1.orderEmbOfFin s.2) = ⇑(t.1.orderEmbOfFin t.2) := funext h
  rw [← Finset.coe_inj, ← Finset.range_orderEmbOfFin s.1 s.2, ← Finset.range_orderEmbOfFin t.1 t.2, hfun]

def KeyOrderedSubsetsOfCard (n i : ℕ) : Type := {s : Finset (Fin n) // s.card = i}
instance (i : ℕ) : Fintype (KeyOrderedSubsetsOfCard n i) := inferInstanceAs (Fintype {s : Finset (Fin n) // s.card = i})
instance (i : ℕ) : DecidableEq (KeyOrderedSubsetsOfCard n i) := inferInstanceAs (DecidableEq {s : Finset (Fin n) // s.card = i})
instance (i : ℕ) : LinearOrder (KeyOrderedSubsetsOfCard n i) :=
  LinearOrder.lift' (fun s : KeyOrderedSubsetsOfCard n i => key (n := n) (i := i) s) (key_injective i)

theorem le_of_perm {i : ℕ} (s t : {s : Finset (Fin n) // s.card = i}) (σ : Equiv.Perm (Fin i))
    (h : ∀ k, s.1.orderEmbOfFin s.2 (σ k) ≤ t.1.orderEmbOfFin t.2 k) (k : Fin i) :
    s.1.orderEmbOfFin s.2 k ≤ t.1.orderEmbOfFin t.2 k := by
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter fun j : Fin i => j ≤ k).map σ.toEmbedding ⊆ Finset.univ.filter fun j : Fin i => j < k := by
    intro j hj
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    by_contra hge
    push Not at hge
    have h1 := h j'
    have h2 : t.1.orderEmbOfFin t.2 j' ≤ t.1.orderEmbOfFin t.2 k := (t.1.orderEmbOfFin t.2).monotone hj'
    have h3 : s.1.orderEmbOfFin s.2 k ≤ s.1.orderEmbOfFin s.2 (σ j') := (s.1.orderEmbOfFin s.2).monotone hge
    exact absurd (h3.trans (h1.trans h2)) (not_le.2 hlt)
  have := Finset.card_le_card hsub
  rw [Finset.card_map] at this
  have cnt : ∀ c : ℕ, (Finset.univ.filter fun j : Fin i => j.val < c).card = min c i := by
    intro c
    rw [← Finset.card_map Fin.valEmbedding]
    have e : (Finset.univ.filter fun j : Fin i => j.val < c).map Fin.valEmbedding = Finset.range (min c i) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
        Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro hx; exact ⟨⟨x, by omega⟩, by simp only; omega, rfl⟩
    rw [e, Finset.card_range]
  have c1 : (Finset.univ.filter fun j : Fin i => j ≤ k).card = k.val + 1 := by
    rw [Finset.filter_congr (q := fun j : Fin i => j.val < k.val + 1) (fun j _ => by rw [Fin.le_def]; omega), cnt]
    omega
  have c2 : (Finset.univ.filter fun j : Fin i => j < k).card = k.val := by
    rw [Finset.filter_congr (q := fun j : Fin i => j.val < k.val) (fun j _ => Fin.lt_def), cnt]
    omega
  omega

theorem minorsM_tri_upper (T : Matrix (Fin n) (Fin n) K) (hT : T.BlockTriangular id) (i : ℕ)
    (s t : {s : Finset (Fin n) // s.card = i}) (hts : key t < key s) : minorsM i T s t = 0 := by
  by_contra hne
  simp only [minorsM, Matrix.det_apply] at hne
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hprod : ∏ k, T (s.1.orderEmbOfFin s.2 (σ k)) (t.1.orderEmbOfFin t.2 k) ≠ 0 := by
    intro h0; apply hσ; simp only [Matrix.submatrix_apply]; rw [h0, smul_zero]
  have hle : ∀ k, s.1.orderEmbOfFin s.2 (σ k) ≤ t.1.orderEmbOfFin t.2 k := by
    intro k
    by_contra hlt
    push Not at hlt
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ k) (hT hlt))
  have hpt : ∀ k, s.1.orderEmbOfFin s.2 k ≤ t.1.orderEmbOfFin t.2 k := le_of_perm s t σ hle
  have hkey : key s ≤ key t := Pi.toLex_monotone fun k => Fin.le_def.1 (hpt k)
  exact absurd hts (not_lt.2 hkey)

theorem minorsM_tri_diag (T : Matrix (Fin n) (Fin n) K) (hT : T.BlockTriangular id) {i : ℕ}
    (s : {s : Finset (Fin n) // s.card = i}) :
    minorsM i T s s = ∏ k, T (s.1.orderEmbOfFin s.2 k) (s.1.orderEmbOfFin s.2 k) := by
  simp only [minorsM]
  rw [Matrix.det_of_isUpperTriangular]
  · rfl
  · intro a b hab
    exact hT ((s.1.orderEmbOfFin s.2).strictMono hab)

theorem roots_prod_X_sub_C' {ι : Type} [Fintype ι] (f : ι → K) :
    (∏ j, (X - C (f j))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun j _ => X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  exact Multiset.bind_singleton _ _

theorem roots_minorsM_tri (T : Matrix (Fin n) (Fin n) K) (hT : T.BlockTriangular id) (i : ℕ) :
    (minorsM i T).charpoly.roots =
      Finset.univ.val.map fun s : {s : Finset (Fin n) // s.card = i} =>
        ∏ k, T (s.1.orderEmbOfFin s.2 k) (s.1.orderEmbOfFin s.2 k) := by
  have h := Matrix.charpoly_of_isUpperTriangular (n := KeyOrderedSubsetsOfCard n i) (minorsM i T)
    (fun a b hab => minorsM_tri_upper T hT i a b hab)
  rw [show (minorsM i T).charpoly = Matrix.charpoly (n := KeyOrderedSubsetsOfCard n i) (minorsM i T) from rfl, h, roots_prod_X_sub_C']
  exact Multiset.map_congr rfl fun s _ => minorsM_tri_diag T hT s

theorem ext_roots [IsAlgClosed K] (M : Matrix (Fin n) (Fin n) K) (i : ℕ) (x : K)
    (hx : x ∈ (minorsM i M).charpoly.roots) : ∃ s ≤ M.charpoly.roots, s.card = i ∧ x = s.prod := by
  obtain ⟨U, T, hU, hMU, hT⟩ := tri_exists n M
  have hUi : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hiU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hM : M = U * (T * U⁻¹) := by
    rw [← Matrix.mul_assoc, ← hMU, Matrix.mul_assoc, hUi, Matrix.mul_one]
  have hcM : M.charpoly = T.charpoly := by
    rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hiU, Matrix.mul_one]
  have hcm : (minorsM i M).charpoly = (minorsM i T).charpoly := by
    have e1 : minorsM i M = minorsM i U * (minorsM i T * minorsM i U⁻¹) := by
      rw [hM, minorsM_mul, minorsM_mul]
    have e2 : minorsM i U⁻¹ * minorsM i U = 1 := by rw [← minorsM_mul, hiU, minorsM_one]
    rw [e1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, e2, Matrix.mul_one]
  rw [hcm, roots_minorsM_tri T hT i] at hx
  obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 hx
  refine ⟨s.1.val.map fun l => T l l, ?_, by simp [s.2], ?_⟩
  · rw [hcM, Matrix.charpoly_of_isUpperTriangular _ (fun a b h => hT h), roots_prod_X_sub_C']
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.subset_univ _))
  · rw [Finset.prod_map_val]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
    rw [Finset.prod_map]
    rfl

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
