import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.DirectSum
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneDecomposition
open LocalCorrespondence ArtinGalois.EL Matrix

variable {x : LocalCorrespondence.LF}

theorem hom_irr {n m : ℕ} {V : WD x n} {U : WD x m} (hV : V.Irr) (hU : U.Irr) :
    hom V U = if V.tr = U.tr then 1 else 0 := schur V U hV hU (iso_of_tr V U)

theorem hom_symm {n m : ℕ} (V : WD x n) (U : WD x m) : hom V U = hom U V := by
  obtain ⟨k, d, A, j, hA, hj⟩ := dec_ex V
  obtain ⟨l, d', B, j', hB, hj'⟩ := dec_ex U
  rw [hom_dec_left hj, hom_dec_left hj']
  simp only [hom_dec_right hj, hom_dec_right hj']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hom_irr (hA i).1 (hB b).1, hom_irr (hB b).1 (hA i).1]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem hom_count {n k : ℕ} {d : Fin k → ℕ} {V : WD x n} {A : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (hA : ∀ i, (A i).Irr) (hj : Dec V A j) {p : ℕ} (Y : WD x p)
    (hY : Y.Irr) : hom V Y = (Multiset.map (fun i => (A i).tr) Finset.univ.val).count Y.tr := by
  rw [hom_dec_left hj, Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hom_irr (hA i) hY]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem hom_det {n m : ℕ} (V : WD x n) (V' : WD x m)
    (h : ∀ (l : ℕ) (U : WD x l), U.Irr → hom V U = hom V' U) : V.tr = V'.tr := by
  obtain ⟨k, d, A, j, hA, hj⟩ := dec_ex V
  obtain ⟨l, d', B, j', hB, hj'⟩ := dec_ex V'
  have hA' : ∀ i, (A i).Irr := fun i => (hA i).1
  have hB' : ∀ i, (B i).Irr := fun i => (hB i).1
  have e : Multiset.map (fun i => (A i).tr) Finset.univ.val = Multiset.map (fun i => (B i).tr) Finset.univ.val := by
    refine Multiset.ext' fun t => ?_
    by_cases hta : t ∈ Multiset.map (fun i => (A i).tr) Finset.univ.val
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hta
      rw [← hom_count hA' hj (A i) (hA' i), ← hom_count hB' hj' (A i) (hA' i)]
      exact h _ (A i) (hA' i)
    · by_cases htb : t ∈ Multiset.map (fun i => (B i).tr) Finset.univ.val
      · obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 htb
        rw [← hom_count hA' hj (B b) (hB' b), ← hom_count hB' hj' (B b) (hB' b)]
        exact h _ (B b) (hB' b)
      · rw [Multiset.count_eq_zero.2 hta, Multiset.count_eq_zero.2 htb]
  rw [tr_dec hj, tr_dec hj', Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, e]

theorem main : WDa := by
  intro x
  refine ⟨fun n m V U e => iso_of_tr V U e, fun n V => ?_, fun n m V U => ⟨hom_symm V U, fun hV hU => hom_irr hV hU⟩,
    fun k l m d d' V V' U e => ?_, fun n m V V' h => hom_det V V' h⟩
  · obtain ⟨k, d, U, j, hU, hj⟩ := dec_ex V
    exact ⟨k, d, U, hU, tr_dec hj⟩
  · obtain ⟨S, j, hS⟩ := sum_ex V
    obtain ⟨S', j', hS'⟩ := sum_ex V'
    rw [← hom_dec_left hS U, ← hom_dec_left hS' U]
    exact (hom_tr (by rw [tr_dec hS, tr_dec hS', e]) U).1

end ArtinGaloisProofs.WeilDeligneDecomposition

namespace ArtinGalois.EL
theorem weilRepFirstReduction_holds : ArtinGalois.EL.NWDa := fun _ => ArtinGaloisProofs.WeilDeligneDecomposition.main
end ArtinGalois.EL
