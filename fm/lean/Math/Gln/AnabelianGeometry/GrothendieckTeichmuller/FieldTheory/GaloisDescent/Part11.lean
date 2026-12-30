import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def finiteSetVanishingPoly {S : Set ℂ} (hS : S.Finite) : ℂ[X] := ∏ s ∈ hS.toFinset, (X - C s)

theorem exists_vanishingPoly_pow_mul_eq_eval {S : Set ℂ} (hS : S.Finite) (c : C(Lf S, ℂ)) (hc : c ∈ LineFunctionAlgebra S) :
    ∃ M : ℕ, ∃ P : ℂ[X], ∀ z : Lf S, (finiteSetVanishingPoly hS).eval z.1 ^ M * c z = P.eval z.1 := by
  induction hc using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with hf | ⟨s, hs, hf⟩
    · exact ⟨0, X, fun z => by simp [hf z]⟩
    · refine ⟨1, ∏ t ∈ hS.toFinset.erase s, (X - C t), fun z => ?_⟩
      have hs' : s ∈ hS.toFinset := hS.mem_toFinset.2 hs
      simp only [finiteSetVanishingPoly, pow_one, eval_prod, eval_sub, eval_X, eval_C]
      rw [← Finset.mul_prod_erase _ _ hs', mul_comm (z.1 - s), mul_assoc, mul_comm (z.1 - s), hf z,
        mul_one]
  | algebraMap r => exact ⟨0, C r, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨M1, P1, h1⟩ := hf
    obtain ⟨M2, P2, h2⟩ := hg
    refine ⟨M1 + M2, finiteSetVanishingPoly hS ^ M2 * P1 + finiteSetVanishingPoly hS ^ M1 * P2, fun z => ?_⟩
    simp only [ContinuousMap.add_apply, eval_add, eval_mul, eval_pow, ← h1 z, ← h2 z]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨M1, P1, h1⟩ := hf
    obtain ⟨M2, P2, h2⟩ := hg
    refine ⟨M1 + M2, P1 * P2, fun z => ?_⟩
    simp only [ContinuousMap.mul_apply, eval_mul, ← h1 z, ← h2 z]
    ring


theorem exists_mem_intP_eq_vanishingPoly_pow_mul {S : Set ℂ} (hS : S.Finite) {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S))
    (h : C(Y, ℂ)) (hh : h ∈ IntegralFunctions (LineFunctionAlgebra S) p) :
    ∃ M : ℕ, ∃ g ∈ PolynomialIntegralFunctions ⊤ p, ∀ y, g y = (finiteSetVanishingPoly hS).eval (p y).1 ^ M * h y := by
  obtain ⟨n, c, hc, he⟩ := hh
  choose Mi Pi hP using fun i => exists_vanishingPoly_pow_mul_eq_eval hS (c i) (hc i)
  set M := ∑ i, Mi i with hM
  have hMi : ∀ i, Mi i ≤ M := fun i =>
    Finset.single_le_sum (f := Mi) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let Q : Fin n → ℂ[X] := fun i => finiteSetVanishingPoly hS ^ (M * (n - i) - Mi i) * Pi i
  have hQ : ∀ i (z : Lf S), (Q i).eval z.1 = ((finiteSetVanishingPoly hS).eval z.1 ^ M) ^ (n - (i : ℕ)) * c i z := by
    intro i z
    have h1 : Mi i ≤ M * (n - i) := by
      have : 1 ≤ n - (i : ℕ) := by omega
      calc Mi i ≤ M := hMi i
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (n - i) := Nat.mul_le_mul_left _ this
    simp only [Q, eval_mul, eval_pow, ← hP i z, ← mul_assoc, pow_sub_mul_pow _ h1, ← pow_mul]
  let g : C(Y, ℂ) := ⟨fun y => (finiteSetVanishingPoly hS).eval (p y).1 ^ M * h y,
    (((finiteSetVanishingPoly hS).continuous.comp (continuous_subtype_val.comp p.continuous)).pow M).mul h.continuous⟩
  refine ⟨M, g, ⟨X ^ n + ∑ i : Fin n, C (Q i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _),
    fun _ _ => Subfield.mem_top _, fun y => ?_⟩, fun y => rfl⟩
  simp only [evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum, evalEval_mul, evalEval_C,
    hQ]
  set d := (finiteSetVanishingPoly hS).eval (p y).1 ^ M
  show (d * h y) ^ n + ∑ i : Fin n, d ^ (n - (i : ℕ)) * c i (p y) * (d * h y) ^ (i : ℕ) = 0
  have : ∀ i : Fin n, d ^ (n - (i : ℕ)) * c i (p y) * (d * h y) ^ (i : ℕ) =
      d ^ n * (c i (p y) * h y ^ (i : ℕ)) := by
    intro i
    rw [mul_pow, ← pow_sub_mul_pow d (le_of_lt i.2)]
    ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, mul_pow, ← mul_add, he y, mul_zero]


theorem exists_mem_intP_separating_pairs {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S)) (hR : FunctionRingVariant S Y p)
    (T : Finset (Y × Y)) (hT : ∀ pr ∈ T, pr.1 ≠ pr.2 → ∃ g ∈ PolynomialIntegralFunctions ⊤ p, g pr.1 ≠ g pr.2) :
    ∃ f ∈ PolynomialIntegralFunctions ⊤ p, ∀ pr ∈ T, pr.1 ≠ pr.2 → f pr.1 ≠ f pr.2 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.const Y 0, (hR ⊤).2.1 0 (Subfield.mem_top _), by simp⟩
  | insert a T haT ih =>
    obtain ⟨f, hf, hfs⟩ := ih fun pr hpr => hT pr (Finset.mem_insert_of_mem hpr)
    by_cases ha : a.1 = a.2
    · refine ⟨f, hf, fun pr hpr hne => ?_⟩
      rcases Finset.mem_insert.1 hpr with rfl | hpr
      · exact absurd ha hne
      · exact hfs pr hpr hne
    obtain ⟨g, hg, hga⟩ := hT a (Finset.mem_insert_self a T) ha
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
      ((insert a T).image fun pr => (f pr.1 - f pr.2) / (g pr.2 - g pr.1))
    have hcg : ContinuousMap.const Y l * g ∈ PolynomialIntegralFunctions ⊤ p :=
      ((hR ⊤).1 _ ((hR ⊤).2.1 l (Subfield.mem_top _)) g hg).2
    refine ⟨f + ContinuousMap.const Y l * g, ((hR ⊤).1 f hf _ hcg).1, fun pr hpr hne => ?_⟩
    have hor : f pr.1 ≠ f pr.2 ∨ g pr.1 ≠ g pr.2 := by
      rcases Finset.mem_insert.1 hpr with rfl | hpr
      · exact Or.inr hga
      · exact Or.inl (hfs pr hpr hne)
    intro heq
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply] at heq
    by_cases hgg : g pr.1 = g pr.2
    · rw [hgg] at heq hor
      exact hor.elim (fun h => h (add_right_cancel heq)) (fun h => h rfl)
    · apply hl
      refine Finset.mem_image.2 ⟨pr, hpr, ?_⟩
      have hd : g pr.2 - g pr.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hgg)
      rw [div_eq_iff hd]
      linear_combination heq

theorem b1_separationImplication : separationImplication := by
  intro hR1 hV1 hRNG S Y _ p hS hp u
  classical
  have hR := hRNG S Y p hS hp
  have hE : Emb (IntegralFunctions (LineFunctionAlgebra S) p) := hR1 (Lf S) Y (LineFunctionAlgebra S) p (hV1 S hS) hp
  have hD : (finiteSetVanishingPoly hS).eval u.1 ≠ 0 := by
    simp only [finiteSetVanishingPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun s hs =>
      sub_ne_zero.2 fun h => u.2 (h ▸ hS.mem_toFinset.1 hs)
  set F := (hp.2 u).toFinset
  obtain ⟨f, hf, hsep⟩ := exists_mem_intP_separating_pairs p hR (F ×ˢ F) (by
    intro pr hpr hne
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpr
    have e1 : p pr.1 = u := (hp.2 u).mem_toFinset.1 h1
    have e2 : p pr.2 = u := (hp.2 u).mem_toFinset.1 h2
    obtain ⟨h, hh⟩ : ∃ h : IntegralFunctions (LineFunctionAlgebra S) p, h.1 pr.1 ≠ h.1 pr.2 := by
      by_contra H
      push Not at H
      exact hne (hE.injective (funext H))
    obtain ⟨M, g, hg, hgv⟩ := exists_mem_intP_eq_vanishingPoly_pow_mul hS p h.1 h.2
    refine ⟨g, hg, ?_⟩
    rw [hgv, hgv, e1, e2]
    exact fun h' => hh (mul_left_cancel₀ (pow_ne_zero M hD) h'))
  refine ⟨f, hf, fun r hr r' hr' hrr => ?_⟩
  by_contra hne
  exact hsep (r, r') (Finset.mem_product.2 ⟨(hp.2 u).mem_toFinset.2 hr, (hp.2 u).mem_toFinset.2 hr'⟩)
    hne hrr


end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
