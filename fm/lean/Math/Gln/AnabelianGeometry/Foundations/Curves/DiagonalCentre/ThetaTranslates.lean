import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem fx_add_of_fx {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {a b : T.M}
    (ha : T.IsFixedOverSubfield L a) (hb : T.IsFixedOverSubfield L b) : T.IsFixedOverSubfield L (a + b) := fun σ hσ => by
  rw [smul_add, ha σ hσ, hb σ hσ]

theorem fx_neg_of_fx {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {a : T.M}
    (ha : T.IsFixedOverSubfield L a) : T.IsFixedOverSubfield L (-a) := fun σ hσ => by
  rw [smul_neg, ha σ hσ]

theorem fx_nsmul_of_fx {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {a : T.M} (n : ℕ)
    (ha : T.IsFixedOverSubfield L a) : T.IsFixedOverSubfield L (n • a) := fun σ hσ => by
  rw [smul_comm σ n a, ha σ hσ]

theorem prime_not_dvd_one_neg_one (hp : p.Prime) : ∀ n ∈ ({1, -1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
  intro n hn hd
  have h1 : (p : ℤ) ∣ 1 := by
    rcases Finset.mem_insert.1 hn with rfl | hn'
    · exact hd
    · rw [Finset.mem_singleton] at hn'; subst hn'; exact (dvd_neg).1 hd
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem exists_translates_sum_zero_theta_ne_zero (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (F : Finset T.M) (n : ℕ)
    (hn : 2 ≤ n) :
    ∃ B : Fin n → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', n = k' + 2 := ⟨n - 2, by omega⟩
  obtain ⟨A₁, hA₁, hA₁F⟩ := hT.o11 F {1, -1} (prime_not_dvd_one_neg_one hp)
  obtain ⟨A₂, hA₂, hA₂F⟩ := hT.o11 (F.image (· + A₁) ∪ F.image (· - (k' + 1) • A₁)) {1, -1}
    (prime_not_dvd_one_neg_one hp)
  have h1 : (1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
  have hm1 : (-1 : ℤ) ∈ ({1, -1} : Finset ℤ) := by simp
  refine ⟨Fin.cons (-((k' + 1) • A₁) - A₂) (Fin.cons (A₁ + A₂) (fun _ => A₁)), ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · simp only [Fin.cons_zero, sub_eq_add_neg]
      exact fx_add_of_fx (fx_neg_of_fx (fx_nsmul_of_fx _ hA₁)) (fx_neg_of_fx hA₂)
    · simp only [Fin.cons_succ, Fin.cons_zero]
      exact fx_add_of_fx hA₁ hA₂
    · simp only [Fin.cons_succ]
      exact hA₁
  · rw [Fin.sum_cons, Fin.sum_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [succ_nsmul]
    abel
  · intro X hX
    unfold ThetaVarietyData.ThetaTranslateProduct
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · have := hA₂F (X - (k' + 1) • A₁) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hX)) (-1) hm1
      rw [neg_one_zsmul] at this
      convert this using 2; abel
    · have := hA₂F (X + A₁) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hX)) 1 h1
      rw [one_zsmul] at this
      convert this using 2; abel
    · rw [Finset.prod_ne_zero_iff]
      intro _ _
      have := hA₁F X hX 1 h1
      rwa [one_zsmul] at this

end PadicSections.G
