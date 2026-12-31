import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.CauchyBinet
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
open Matrix ArtinAllFieldsProofs.PotentialDiagonalisability

variable {R : Type} [CommRing R] {n : ℕ}

theorem minorsM_mul (i : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    minorsM i (A * B) = minorsM i A * minorsM i B := by
  ext s t
  simp only [minorsM, Matrix.mul_apply]
  rw [show (A * B).submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2) =
      A.submatrix (s.1.orderEmbOfFin s.2) id * B.submatrix id (t.1.orderEmbOfFin t.2) from
    (Matrix.submatrix_mul A B (s.1.orderEmbOfFin s.2) id (t.1.orderEmbOfFin t.2) Function.bijective_id).symm,
    det_mul_cauchyBinet]
  rfl

def MinDvd (i : ℕ) (x : R) (M : Matrix (Fin n) (Fin n) R) : Prop := ∀ s t, x ∣ minorsM i M s t

theorem MinDvd.mul {i : ℕ} {x y : R} {A B : Matrix (Fin n) (Fin n) R} (hA : MinDvd i x A) (hB : MinDvd i y B) :
    MinDvd i (x * y) (A * B) := by
  intro s t
  rw [minorsM_mul, Matrix.mul_apply]
  exact Finset.dvd_sum fun S _ => mul_dvd_mul (hA s S) (hB S t)

theorem MinDvd.one_any (i : ℕ) (A : Matrix (Fin n) (Fin n) R) : MinDvd i 1 A := fun _ _ => one_dvd _

theorem MinDvd.list_prod {i : ℕ} : ∀ (L : List (R × Matrix (Fin n) (Fin n) R)), (∀ q ∈ L, MinDvd i q.1 q.2) →
    MinDvd i (L.map Prod.fst).prod (L.map Prod.snd).prod
  | [], _ => by simpa using MinDvd.one_any i (1 : Matrix (Fin n) (Fin n) R)
  | q :: L, h => by
    simp only [List.map_cons, List.prod_cons]
    exact (h q List.mem_cons_self).mul (MinDvd.list_prod L fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem pow_dvd_minors_diagonal (i : ℕ) (d : R) (a : ℕ) : MinDvd i (d ^ (i + min a n - n)) (PadicHodge.Dm n d a) := by
  intro s t
  simp only [minorsM, PadicHodge.Dm]
  by_cases hst : s = t
  · subst hst
    rw [show (Matrix.diagonal fun l : Fin n => if (l : ℕ) < a then d else 1).submatrix (s.1.orderEmbOfFin s.2)
        (s.1.orderEmbOfFin s.2) = Matrix.diagonal fun k => (if ((s.1.orderEmbOfFin s.2 k : Fin n) : ℕ) < a then d else 1)
        from Matrix.submatrix_diagonal_embedding _ _, Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one]
    apply pow_dvd_pow
    have hbad : (Finset.univ.filter fun k : Fin i => ¬ ((s.1.orderEmbOfFin s.2 k : Fin n) : ℕ) < a).card ≤ n - a := by
      calc _ ≤ (Finset.Ico a n).card := by
            refine Finset.card_le_card_of_injOn (fun k => ((s.1.orderEmbOfFin s.2 k : Fin n) : ℕ)) ?_ ?_
            · intro k hk
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
              simp only [Finset.coe_Ico, Set.mem_Ico]
              exact ⟨not_lt.1 hk, (s.1.orderEmbOfFin s.2 k).2⟩
            · intro k _ l _ hkl
              exact (s.1.orderEmbOfFin s.2).injective (Fin.ext hkl)
        _ = n - a := Nat.card_Ico a n
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin i))) (fun k : Fin i => ((s.1.orderEmbOfFin s.2 k : Fin n) : ℕ) < a)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  · obtain ⟨l, hls, hlt⟩ : ∃ l ∈ s.1, l ∉ t.1 := by
      by_contra hcon
      push Not at hcon
      exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [s.2, t.2])))
    obtain ⟨k, hk⟩ : ∃ k, s.1.orderEmbOfFin s.2 k = l := by
      have hy : l ∈ Set.range (s.1.orderEmbOfFin s.2) := by rw [Finset.range_orderEmbOfFin]; exact hls
      exact hy
    rw [Matrix.det_eq_zero_of_row_eq_zero k fun j => ?_]
    · exact dvd_zero _
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply_ne]
    rw [hk]
    intro he
    exact hlt (he ▸ Finset.orderEmbOfFin_mem t.1 t.2 j)

theorem tupleMatrix_map {S : Type} [CommRing S] (f : R →+* S) {N : ℕ} (hs : Fin (N + 1) → Matrix (Fin n) (Fin n) R)
    (Ds : Fin N → Matrix (Fin n) (Fin n) R) :
    (PadicHodge.tup hs Ds).map f = PadicHodge.tup (fun j => (hs j).map f) (fun j => (Ds j).map f) := by
  simp only [PadicHodge.tup]
  rw [← RingHom.mapMatrix_apply, map_mul, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, RingHom.mapMatrix_apply, Matrix.map_mul]

theorem diagonalMatrix_map {S : Type} [CommRing S] (f : R →+* S) (d : R) (a : ℕ) :
    (PadicHodge.Dm n d a).map f = PadicHodge.Dm n (f d) a := by
  ext k l
  simp only [PadicHodge.Dm, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem minDvd_tupleMatrix (i : ℕ) {N : ℕ} (hs : Fin (N + 1) → Matrix (Fin n) (Fin n) R) (d : Fin N → R) (a : Fin N → ℕ) :
    MinDvd i (∏ j, d j ^ (i + min (a j) n - n)) (PadicHodge.tup hs fun j => PadicHodge.Dm n (d j) (a j)) := by
  have hL := MinDvd.list_prod (i := i)
    (List.ofFn fun j : Fin N => (d j ^ (i + min (a j) n - n) * 1, PadicHodge.Dm n (d j) (a j) * hs j.succ))
    (by
      intro q hq
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq
      exact (pow_dvd_minors_diagonal i (d j) (a j)).mul (MinDvd.one_any i _))
  have h0 := (MinDvd.one_any i (hs 0)).mul hL
  simp only [List.map_ofFn, Function.comp_def, mul_one, List.prod_ofFn, one_mul] at h0
  exact h0

end ArtinAllFieldsProofs.CauchyBinetNewtonPolygon
