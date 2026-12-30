import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PDivisionStatements
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.AdditivePolynomialRoot

noncomputable section

open Classical

namespace PadicSections.G.PDivisionFrobenius

open PadicSections.G.FrobeniusSpanSeparableRoot

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem eta_pow {p : ℕ} (hp : p.Prime) [CharP Ω p] (L' : IntermediateField K Ω) [IsSepClosed L']
    {n : ℕ} (η : Fin n → Ω) (A : Fin n → Fin n → Ω) (b : Fin n → Ω) (hA : ∀ i j, A i j ∈ L')
    (hb : ∀ i, b i ∈ L') (hη : ∀ i, η i ^ p = ∑ j, A i j * η j + b i) (i : Fin n) :
    η i ^ p ^ n ∈ L' := by
  choose a B ha hB h using fun m : Fin (n + 1) => frob_span hp L' η A b hA hb hη i m
  let v : Fin (n + 1) → (Fin n → L') := fun m j => ⟨B m j, hB m j⟩
  have hnli : ¬ LinearIndependent L' v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, m1, hm1⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hj : ∀ j, ∑ m, (g m : Ω) * B m j = 0 := by
    intro j
    have := congrArg (fun w : Fin n → L' => ((w j : L') : Ω)) hg
    simpa [v, Finset.sum_apply] using this
  have e : ∑ m, (g m : Ω) * η i ^ p ^ (m : ℕ) = ∑ m, (g m : Ω) * a m := by
    calc ∑ m, (g m : Ω) * η i ^ p ^ (m : ℕ)
        = ∑ m, ((g m : Ω) * a m + ∑ j, ((g m : Ω) * B m j) * η j) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [h m, mul_add, Finset.mul_sum]
          simp only [mul_assoc]
      _ = ∑ m, (g m : Ω) * a m + ∑ j, (∑ m, (g m : Ω) * B m j) * η j := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ = ∑ m, (g m : Ω) * a m := by simp [hj]
  have hsum : ∑ m, (g m : Ω) * η i ^ p ^ (m : ℕ) ∈ L' := by
    rw [e]
    exact sum_mem fun m _ => mul_mem (g m).2 (ha m)
  have hg0 : g ≠ 0 := fun h0 => hm1 (by rw [h0]; rfl)
  obtain ⟨m, hm, hxm⟩ := sep_root hp L' (η i) g hg0 hsum
  rw [← Nat.sub_add_cancel hm, pow_add, mul_comm, pow_mul]
  exact pow_mem hxm _

theorem p_division_frobenius_statement : PadicSections.G.PDivisionStatements.RPf := by
  intro p K Ω _ _ _ hp hch L' hsep n η A b hA hb hη a ha
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar Ω p := ExpChar.prime hp
  let S : IntermediateField K Ω :=
    (L'.toSubfield.comap (iterateFrobenius Ω p n)).toIntermediateField fun c => by
      show iterateFrobenius Ω p n (algebraMap K Ω c) ∈ L'
      rw [iterateFrobenius_def, ← map_pow]
      exact L'.algebraMap_mem _
  have hmem : ∀ x, x ∈ S ↔ x ^ p ^ n ∈ L' := fun x => by
    show iterateFrobenius Ω p n x ∈ L' ↔ _
    rw [iterateFrobenius_def]
  have hle : IntermediateField.adjoin K ((L' : Set Ω) ∪ Set.range η) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    refine Set.union_subset (fun x hx => (hmem x).2 (pow_mem hx _)) ?_
    rintro x ⟨i, rfl⟩
    exact (hmem _).2 (eta_pow hp L' η A b hA hb hη i)
  exact (hmem a).1 (hle ha)

end PadicSections.G.PDivisionFrobenius
