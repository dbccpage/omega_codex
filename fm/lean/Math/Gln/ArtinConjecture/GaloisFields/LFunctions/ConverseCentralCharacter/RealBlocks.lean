import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseCentralCharacter.SmallExponentLists
set_option autoImplicit false
open scoped Classical
open Complex
noncomputable section
namespace ArtinGaloisProofs.ConverseArchimedeanParameters
open Finset

section fin
variable {m : ℕ} (k : ℕ → ℕ)

theorem sc_iff (i : Fin m) : UnitaryWhittaker.GammaStripBound.sc (fun j : Fin m => k j) i ↔ HasPositivePredecessor k i := by
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨by omega, by rw [show (i : ℕ) - 1 = j by omega]; exact hk⟩
  · rintro ⟨h0, hk⟩
    exact ⟨⟨i - 1, by omega⟩, by simp; omega, hk⟩

theorem st_val (i : Fin m) : ((ArchimedeanWhittakerTheory.R.st (fun j : Fin m => k j) i : Fin m) : ℕ) = ST k i := by
  unfold ArchimedeanWhittakerTheory.R.st ST
  split
  · next h => have := h.choose_spec.1; rw [if_pos ((sc_iff k i).1 h)]; omega
  · next h => rw [if_neg (fun h2 => h ((sc_iff k i).2 h2))]

theorem off_eq (i : Fin m) : ArchimedeanWhittakerTheory.R.off (fun j : Fin m => k j) i = HalfWeightOffset k i := by
  unfold ArchimedeanWhittakerTheory.R.off HalfWeightOffset
  have hs := st_val k i
  by_cases h : HasPositivePredecessor k i
  · have h1 := h.1
    have hne : ArchimedeanWhittakerTheory.R.st (fun j : Fin m => k j) i ≠ i := fun e => by
      rw [e] at hs; unfold ST at hs; rw [if_pos h] at hs; omega
    rw [if_neg hne, if_pos h]
    simp only [hs, ST, if_pos h]
  · have heq : ArchimedeanWhittakerTheory.R.st (fun j : Fin m => k j) i = i := Fin.ext (by rw [hs]; unfold ST; rw [if_neg h])
    rw [if_pos heq, if_neg h]
end fin

theorem filter_map_eq {α β : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → β) :
    (s.filter p).val.map f = ∑ i ∈ s, if p i then ({f i} : Multiset β) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_eq_multiset_sum]
  have : ((s.filter p).val.map fun i => ({f i} : Multiset β)) = ((s.filter p).val.map f).map fun b => {b} := by
    rw [Multiset.map_map]; rfl
  rw [this, Multiset.sum_map_singleton]

theorem exists_real_block_decomposition (m : ℕ) (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) (hd : (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = m)
    (hs : ∀ c ∈ P, |c.2| < 1 / 2) :
    ∃ (e kk : Fin m → ℕ) (c : Fin m → ℂ),
      (∀ i, 0 < kk i → ∃ j : Fin m, j.val = i.val + 1 ∧ kk j = 0) ∧
      (∀ i j : Fin m, 0 < kk i → j.val = i.val + 1 → (e i + e j + kk i + 1) % 2 = 0) ∧
      (∀ i, |(c (ArchimedeanWhittakerTheory.R.st kk i)).re| < 1 / 2) ∧ CyclicBaseChange.C.blockRealParameter e kk c = P ∧
      (ArtinGalois.Par.detReal P).1 = (-1) ^ (∑ i, e i) ∧ (ArtinGalois.Par.detReal P).2 = ∑ i, (c (ArchimedeanWhittakerTheory.R.st kk i) + ArchimedeanWhittakerTheory.R.off kk i) := by
  obtain ⟨L, rfl⟩ : ∃ L : List El, (L : Multiset El) = P := Quot.exists_rep P
  have hD : D L = m := by rw [← hd]; simp [D]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inv_all L hs
  subst hD
  refine ⟨fun i => E L i, fun i => K L i, fun i => C L i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hk
    obtain ⟨a, b⟩ := h1 i i.2 hk
    exact ⟨⟨i + 1, a⟩, rfl, b⟩
  · intro i j hk hj
    have := h2 i i.2 hk
    simp only [hj]; exact this
  · intro i
    have := st_val (K L) i
    have hle : ST (K L) i < D L := by unfold ST; split_ifs <;> omega
    simp only [this]; exact h3 _ hle
  · unfold CyclicBaseChange.C.blockRealParameter
    rw [filter_map_eq, ← h4, ← Fin.sum_univ_eq_sum_range (fun i => if HasPositivePredecessor (K L) i then (0 : Multiset El) else {G L i})]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sc_iff (K L) i]
    by_cases h : HasPositivePredecessor (K L) i
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, if_false]; rfl
  · rw [h5, ← Fin.sum_univ_eq_sum_range (fun i => E L i)]
  · rw [h6, ← Fin.sum_univ_eq_sum_range (fun i => C L (ST (K L) i) + HalfWeightOffset (K L) i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [off_eq (K L) i]
    simp only [st_val (K L) i]

end ArtinGaloisProofs.ConverseArchimedeanParameters
