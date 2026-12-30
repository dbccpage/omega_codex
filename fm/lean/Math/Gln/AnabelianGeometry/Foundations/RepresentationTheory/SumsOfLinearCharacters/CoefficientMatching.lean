import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CyclotomicRelations

namespace PadicSections.G.FreeT1Match

open Finset

theorem index_sum {m : ℕ} {ω z : ℂ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (hz : z ^ m = 1) :
    ∃ i < m, ω ^ i = z ∧ ∀ {M : Type} [AddCommMonoid M] (F : ℕ → M),
      ∑ j ∈ range m, (if z = ω ^ j then F j else 0) = F i := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, hi, hiz⟩ := hω.eq_pow_of_pow_eq_one hz
  refine ⟨i, hi, hiz, fun F => ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [if_pos hiz.symm]
  · intro j hj hji
    rw [if_neg]
    intro h
    rw [Finset.mem_range] at hj
    exact hji (hω.pow_inj hj hi (h.symm.trans hiz.symm))
  · intro h; exact absurd (Finset.mem_range.2 hi) h

variable {X : Type}

theorem match_core {r k n : ℕ} (hr : r.Prime) {ω ζ : ℂ} (hω : IsPrimitiveRoot ω (r ^ (k + 1)))
    (hζ : ζ ^ (r ^ (k + 1)) = 1)
    (S : Finset X) (b : X → ℤ) (val : X → ℂ) (hval : ∀ χ ∈ S, val χ ^ (r ^ (k + 1)) = 1)
    (hinj : ∀ χ ∈ S, ∀ χ' ∈ S, val χ = val χ' → χ = χ') (f : Fin n → ℕ)
    (heq : ∑ χ ∈ S, (b χ : ℂ) * val χ = ∑ i, ζ ^ f i)
    (hmass : ∑ χ ∈ S, |b χ| + n < r) :
    (∀ χ ∈ S, b χ = ((univ.filter fun i => ζ ^ f i = val χ).card : ℤ)) ∧
      (∀ i, ∃ χ ∈ S, ζ ^ f i = val χ) := by
  set m := r ^ (k + 1) with hm
  have hmpos : 0 < m := pow_pos hr.pos _
  have hζf : ∀ i, (ζ ^ f i) ^ m = 1 := fun i => by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  let c : ℕ → ℤ := fun j => (∑ χ ∈ S, if val χ = ω ^ j then b χ else 0) -
    ∑ i, if ζ ^ f i = ω ^ j then (1 : ℤ) else 0
  have hsum : ∑ j ∈ range m, (c j : ℂ) * ω ^ j = 0 := by
    simp only [c, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one, sub_mul,
      Finset.sum_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := range m)]
    have h1 : ∀ χ ∈ S, ∑ j ∈ range m, (if val χ = ω ^ j then (b χ : ℂ) * ω ^ j else 0) =
        (b χ : ℂ) * val χ := by
      intro χ hχ
      obtain ⟨i, _, hi, hF⟩ := index_sum hω hmpos (hval χ hχ)
      rw [hF (fun j => (b χ : ℂ) * ω ^ j), hi]
    have h2 : ∀ i : Fin n, ∑ j ∈ range m, (if ζ ^ f i = ω ^ j then ω ^ j else 0) = ζ ^ f i := by
      intro i
      obtain ⟨l, _, hl, hF⟩ := index_sum hω hmpos (hζf i)
      rw [hF (fun j => ω ^ j), hl]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun i _ => h2 i), heq, sub_self]
  have hbound : ∀ j, |c j| ≤ (∑ χ ∈ S, if val χ = ω ^ j then |b χ| else 0) +
      ∑ i, if ζ ^ f i = ω ^ j then (1 : ℤ) else 0 := by
    intro j
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun χ _ => ?_
      split_ifs <;> simp
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)]
  have hcnt : ∀ i : Fin n, ∑ j ∈ range m, (if ζ ^ f i = ω ^ j then (1 : ℤ) else 0) = 1 := fun i => by
    obtain ⟨l, _, _, hF⟩ := index_sum hω hmpos (hζf i)
    exact hF (fun _ => (1 : ℤ))
  have htot : ∑ j ∈ range m, ((∑ χ ∈ S, if val χ = ω ^ j then |b χ| else 0) +
      ∑ i, if ζ ^ f i = ω ^ j then (1 : ℤ) else 0) = ∑ χ ∈ S, |b χ| + n := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := range m)]
    congr 1
    · refine Finset.sum_congr rfl fun χ hχ => ?_
      obtain ⟨i, _, _, hF⟩ := index_sum hω hmpos (hval χ hχ)
      exact hF (fun _ => |b χ|)
    · rw [Finset.sum_congr rfl (fun i _ => hcnt i)]
      simp
  have hc0 := PadicSections.G.FreeT1Rel.rel_zero hr hω c hsum (by
    calc ∑ j ∈ range m, |c j| ≤ _ := Finset.sum_le_sum fun j _ => hbound j
      _ = _ := htot
      _ < r := hmass)
  constructor
  · intro χ hχ
    obtain ⟨j, hj, hjv, _⟩ := index_sum hω hmpos (hval χ hχ)
    have h0 := hc0 j hj
    simp only [c] at h0
    have e1 : (∑ χ' ∈ S, if val χ' = ω ^ j then b χ' else 0) = b χ := by
      rw [Finset.sum_eq_single χ]
      · rw [if_pos hjv.symm]
      · intro χ' hχ' hne
        rw [if_neg]
        intro h
        exact hne (hinj _ hχ' _ hχ (h.trans hjv))
      · intro h; exact absurd hχ h
    have e2 : (∑ i, if ζ ^ f i = ω ^ j then (1 : ℤ) else 0) =
        ((univ.filter fun i => ζ ^ f i = val χ).card : ℤ) := by
      rw [Finset.sum_boole, hjv]
    omega
  · intro i
    obtain ⟨j, hj, hjv, _⟩ := index_sum hω hmpos (hζf i)
    have h0 := hc0 j hj
    simp only [c] at h0
    by_contra hno
    push Not at hno
    have e1 : (∑ χ ∈ S, if val χ = ω ^ j then b χ else 0) = 0 := by
      refine Finset.sum_eq_zero fun χ hχ => ?_
      rw [if_neg]
      intro h
      exact hno χ hχ (hjv.symm.trans h.symm)
    have e2 : (1 : ℤ) ≤ ∑ i', if ζ ^ f i' = ω ^ j then (1 : ℤ) else 0 := by
      have := Finset.single_le_sum (f := fun i' => if ζ ^ f i' = ω ^ j then (1 : ℤ) else 0)
        (fun i' _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      simpa [hjv] using this
    omega

end PadicSections.G.FreeT1Match
