import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.SectionZeroInvariance

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem fx_neg_nsmul_add {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω} {A A' : T.M} (hA : T.IsFixedOverSubfield L A) (hA' : T.IsFixedOverSubfield L A')
    (j : ℕ) : T.IsFixedOverSubfield L (-(j • A + A')) := by
  intro σ hσ
  rw [smul_neg, smul_add, hA' σ hσ]
  have : σ • (j • A) = j • (σ • A) := by
    induction j with
    | zero => simp
    | succ n ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]
  rw [this, hA σ hσ]

theorem not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have : p ∣ 1 := by exact_mod_cast h
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem exB {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m) (X : T.M) :
    ∃ B : Fin m → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ T.ThetaTranslateProduct B X ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨A, hA, hAX⟩ := hT.o11 {X} {1} (by simpa using not_dvd_one hp)
  obtain ⟨A', hA', hA'X⟩ := hT.o11 {X, X - j • A} {1, -1} (by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact not_dvd_one hp
    · rw [dvd_neg]; exact not_dvd_one hp)
  let g : ℕ → T.M := fun i => if i < j then A else if i = j then A' else -(j • A + A')
  refine ⟨fun i => g i.val, fun i => ?_, ?_, ?_⟩
  · simp only [g]
    split_ifs
    · exact hA
    · exact hA'
    · exact fx_neg_nsmul_add hA hA' j
  · rw [Fin.sum_univ_eq_sum_range (fun i => g i) (j + 2), Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ∑ x ∈ Finset.range j, g x = j • A := by
      rw [Finset.sum_congr rfl (g := fun _ => A) (fun x hx => by
        simp only [g, if_pos (Finset.mem_range.mp hx)])]
      simp
    have h2 : g j = A' := by simp [g]
    have h3 : g (j + 1) = -(j • A + A') := by
      simp only [g]; rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2, h3]; abel
  · unfold ThetaVarietyData.ThetaTranslateProduct
    rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [g]
    have e1 := hAX X (by simp) 1 (by simp)
    have e2 := hA'X X (by simp) 1 (by simp)
    have e3 := hA'X (X - j • A) (by simp) (-1) (by simp)
    simp only [one_smul, neg_smul] at e1 e2 e3
    split_ifs
    · exact e1
    · exact e2
    · convert e3 using 2; abel

theorem section_zero_iff_add_mem {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m)
    {f : T.M → Ω} (hf : f ∈ T.Sec (k0 K k Ω) m 0) (X : T.M) {y : T.M} (hy : y ∈ T.Λ) :
    f (X + y) = 0 ↔ f X = 0 := by
  obtain ⟨B, hB, hs, hD⟩ := exB (k := k) hp hT hm X
  have hR := hf B hB hs
  have hD' : T.ThetaTranslateProduct B (X + y) ≠ 0 := by
    unfold ThetaVarietyData.ThetaTranslateProduct at hD ⊢
    rw [Finset.prod_ne_zero_iff] at hD ⊢
    intro i hi
    have e := hT.o1 (X + B i) ⟨y, hy⟩
    rw [show X + y + B i = X + B i + y by abel, e]
    refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) ?_) (hD i hi)
    unfold ThetaVarietyData.χv; exact Units.ne_zero _
  have hg := (hR.1 X hD).2.1 y hy
  simp only at hg
  constructor
  · intro h0
    have : f X / T.ThetaTranslateProduct B X = 0 := by rw [← hg, h0, zero_div]
    exact (div_eq_zero_iff.mp this).resolve_right hD
  · intro h0
    have : f (X + y) / T.ThetaTranslateProduct B (X + y) = 0 := by rw [hg, h0, zero_div]
    exact (div_eq_zero_iff.mp this).resolve_right hD'

theorem section_out_cl_eq_zero_iff {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : 2 ≤ m)
    {f : T.M → Ω} (hf : f ∈ T.Sec (k0 K k Ω) m 0) (X : T.M) :
    f (Quotient.out (cl T X)) = 0 ↔ f X = 0 := by
  have hq : cl T (Quotient.out (cl T X)) = cl T X := Quotient.out_eq _
  have hy : -X + Quotient.out (cl T X) ∈ T.Λ := (QuotientAddGroup.eq).mp hq.symm
  have := section_zero_iff_add_mem (k := k) hp hT hm hf X hy
  rw [add_neg_cancel_left] at this
  exact this

end PadicSections.G.SectionZeroInvariance
