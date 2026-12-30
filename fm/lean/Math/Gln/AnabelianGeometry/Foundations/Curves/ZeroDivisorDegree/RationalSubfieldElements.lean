import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.LowerBound

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_place_iff_of_mem_adjoin {a : K} (hta : Transcendental ka a) {c : ka} {x x0 : B.HPlace ka K}
    (hx : x.1.valuation (a - algebraMap ka K c) < 1) (hx0 : x0.1.valuation (a - algebraMap ka K c) < 1)
    {ψ : K} (hψ : ψ ∈ IntermediateField.adjoin ka ({a} : Set K)) : ψ ∈ x.1 ↔ ψ ∈ x0.1 := by
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 hψ
  rw [hPQ]
  by_cases hP : P = 0
  · simp [hP]
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [aeval_div_mem_iff_rootMultiplicity_le₂ x hta hx P Q hP hQ, aeval_div_mem_iff_rootMultiplicity_le₂ x0 hta hx0 P Q hP hQ]

theorem valuation_lt_one_iff_of_mem_adjoin {a : K} (hta : Transcendental ka a) {c : ka} {x x0 : B.HPlace ka K}
    (hx : x.1.valuation (a - algebraMap ka K c) < 1) (hx0 : x0.1.valuation (a - algebraMap ka K c) < 1)
    {ψ : K} (hψ : ψ ∈ IntermediateField.adjoin ka ({a} : Set K)) :
    x.1.valuation ψ < 1 ↔ x0.1.valuation ψ < 1 := by
  by_cases h0 : ψ = 0
  · simp [h0]
  rw [valuation_lt_one_iff_inv_not_mem₁₀ _ h0, valuation_lt_one_iff_inv_not_mem₁₀ _ h0, mem_place_iff_of_mem_adjoin hta hx hx0 (inv_mem hψ)]

theorem valuation_le_sub_const_of_mem_adjoin {a : K} (hta : Transcendental ka a) {c : ka} {x : B.HPlace ka K}
    (hx : x.1.valuation (a - algebraMap ka K c) < 1)
    {ψ : K} (hψ : ψ ∈ IntermediateField.adjoin ka ({a} : Set K)) (hl : x.1.valuation ψ < 1) :
    x.1.valuation ψ ≤ x.1.valuation (a - algebraMap ka K c) := by
  have hu0 : a - algebraMap ka K c ≠ 0 := fun h => hta (by
    have : a = algebraMap ka K c := sub_eq_zero.1 h
    rw [this]; exact isAlgebraic_algebraMap c)
  by_cases h0 : ψ = 0
  · simp [h0]
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 hψ
  have hP : P ≠ 0 := by rintro rfl; apply h0; rw [hPQ]; simp
  have hQ : Q ≠ 0 := by rintro rfl; apply h0; rw [hPQ]; simp
  have hinv : aeval a Q / aeval a P ∉ x.1 := by
    have := (valuation_lt_one_iff_inv_not_mem₁₀ _ h0).1 hl
    rwa [hPQ, inv_div] at this
  rw [aeval_div_mem_iff_rootMultiplicity_le₂ x hta hx Q P hQ hP, not_le] at hinv
  have hQX : Q * (X - C c) ≠ 0 := mul_ne_zero hQ (X_sub_C_ne_zero c)
  have hm : aeval a P / aeval a (Q * (X - C c)) ∈ x.1 := by
    rw [aeval_div_mem_iff_rootMultiplicity_le₂ x hta hx P _ hP hQX, rootMultiplicity_mul hQX, rootMultiplicity_X_sub_C_self]
    omega
  rw [valuation_le_iff_div_mem₅ _ hu0, hPQ]
  have he : aeval a P / aeval a (Q * (X - C c)) = aeval a P / aeval a Q / (a - algebraMap ka K c) := by
    rw [map_mul, map_sub, aeval_X, aeval_C, div_div]
  rwa [← he]

theorem exists_common_residue_of_mem_adjoin {a : K} (hta : Transcendental ka a) {c : ka} {x0 : B.HPlace ka K}
    (hx0 : x0.1.valuation (a - algebraMap ka K c) < 1)
    {ψ : K} (hψ : ψ ∈ IntermediateField.adjoin ka ({a} : Set K)) (hm : ψ ∈ x0.1) :
    ∃ r : ka, ∀ x : B.HPlace ka K, x.1.valuation (a - algebraMap ka K c) < 1 →
      x.1.valuation (ψ - algebraMap ka K r) < 1 := by
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff ka _).1 hψ
  by_cases hP : P = 0
  · refine ⟨0, fun x _ => ?_⟩
    have : ψ = 0 := by rw [hPQ, hP]; simp
    simp [this]
  by_cases hQ : Q = 0
  · refine ⟨0, fun x _ => ?_⟩
    have : ψ = 0 := by rw [hPQ, hQ]; simp
    simp [this]
  rw [hPQ, aeval_div_mem_iff_rootMultiplicity_le₂ x0 hta hx0 P Q hP hQ] at hm
  obtain ⟨r, hr⟩ := exists_valuation_aeval_div_sub_const_lt_one x0 hta hx0 P Q hP hQ hm
  refine ⟨r, fun x hx => ?_⟩
  rw [hPQ]
  exact (valuation_lt_one_iff_of_mem_adjoin hta hx hx0 (sub_mem (hPQ ▸ hψ) (IntermediateField.algebraMap_mem _ r))).2 hr

theorem exists_residue_independent_family_deg (x : B.HPlace ka K) (hdeg : 1 ≤ x.deg) :
    ∃ β : Fin x.deg → K, (∀ j, β j ∈ x.1) ∧ ∀ r : Fin x.deg → ka,
      x.1.valuation (∑ j, algebraMap ka K (r j) * β j) < 1 → r = 0 := by
  have hpos : 0 < Module.finrank ka (x.ring ⧸ (x.max).comap x.ring.subtype) := by
    unfold B.HPlace.deg at hdeg; omega
  have hfin := Module.finite_of_finrank_pos hpos
  let bQ := Module.finBasisOfFinrankEq ka (x.ring ⧸ (x.max).comap x.ring.subtype)
    (rfl : Module.finrank ka (x.ring ⧸ (x.max).comap x.ring.subtype) = x.deg)
  choose s hs using fun j => Submodule.Quotient.mk_surjective _ (bQ j)
  refine ⟨fun j => ((s j : x.ring) : K), fun j => (s j).2, fun r hr => ?_⟩
  have hsum : (∑ j, r j • s j : x.ring) ∈ (x.max).comap x.ring.subtype := by
    rw [Submodule.mem_comap]
    show x.1.valuation (((∑ j, r j • s j : x.ring) : K)) < 1
    rw [Submodule.coe_sum]
    simpa [Algebra.smul_def] using hr
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hsum
  change Submodule.mkQ _ (∑ j, r j • s j) = 0 at h0
  rw [map_sum] at h0
  simp only [map_smul, Submodule.mkQ_apply] at h0
  have h1 : ∑ j, r j • bQ j = 0 := by
    rw [← h0]; exact Finset.sum_congr rfl (fun j _ => by rw [hs j])
  have := Fintype.linearIndependent_iff.1 bQ.linearIndependent r h1
  funext j; exact this j

theorem pow_le_pow_of_le_one_of_exponent_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h1 : γ ≤ 1) {m n : ℕ}
    (h : n ≤ m) : γ ^ m ≤ γ ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; exact mul_le_of_le_one_right' (pow_le_one' h1 k)

theorem place_valuation_const_le_one₂ (x : B.HPlace ka K) (r : ka) : x.1.valuation (algebraMap ka K r) ≤ 1 :=
  (x.1.valuation_le_one_iff _).2 (x.2.1 r)

theorem not_place_valuation_one_lt_one (x : B.HPlace ka K) : ¬ x.1.valuation (1 : K) < 1 := by
  rw [map_one]; exact lt_irrefl 1

theorem valuation_mul_sub_mul_le_of_sub_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {ψ z w r : K} {B0 : Γ} (hz : v z ≤ 1)
    (hψr : v (ψ - r) ≤ B0) (hr : v r ≤ 1) (hzw : v (z - w) ≤ B0) :
    v (ψ * z - r * w) ≤ B0 := by
  have he : ψ * z - r * w = (ψ - r) * z + r * (z - w) := by ring
  rw [he]
  refine le_trans (v.map_add _ _) (max_le ?_ ?_)
  · rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hz) hψr
  · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hr) hzw

theorem valuation_le_of_sub_le_of_le {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {z w : K} {A : Γ}
    (h1 : v (z - w) ≤ A) (h2 : v w ≤ A) : v z ≤ A := by
  have : z = (z - w) + w := by ring
  rw [this]; exact le_trans (v.map_add _ _) (max_le h1 h2)

theorem zerosAdjoinElement_indep {a : K} (hta : Transcendental ka a) {c : ka} {T : Type} [Fintype T]
    [DecidableEq T] (pl : T → B.HPlace ka K)
    (hzr : ∀ y, (pl y).1.valuation (a - algebraMap ka K c) < 1)
    (π : T → K) (hπ : ∀ y, B.IsUnif (pl y) (π y)) (e : T → ℕ)
    (he : ∀ y, (pl y).1.valuation (a - algebraMap ka K c) = (pl y).1.valuation (π y) ^ e y)
    (β : ∀ y, Fin (pl y).deg → K) (hβ : ∀ y j, β y j ∈ (pl y).1)
    (hβi : ∀ y (r : Fin (pl y).deg → ka),
      (pl y).1.valuation (∑ j, algebraMap ka K (r j) * β y j) < 1 → r = 0)
    (z : (Σ y : T, Fin (e y) × Fin (pl y).deg) → K)
    (hz1 : ∀ i, (pl i.1).1.valuation (z i - π i.1 ^ (i.2.1 : ℕ) * β i.1 i.2.2) ≤
      (pl i.1).1.valuation (π i.1) ^ e i.1)
    (hz2 : ∀ i y, y ≠ i.1 → (pl y).1.valuation (z i) ≤ (pl y).1.valuation (π y) ^ e y) :
    LinearIndependent (IntermediateField.adjoin ka ({a} : Set K)) z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨is, -, his⟩ := Finset.exists_max_image Finset.univ
    (fun i => (pl i0.1).1.valuation (g i : K)) ⟨i0, Finset.mem_univ _⟩
  have hgs : (g is : K) ≠ 0 := by
    intro h
    have h1 := his i0 (Finset.mem_univ _)
    rw [h, map_zero] at h1
    have h2 : (g i0 : K) ≠ 0 := fun h2 => hi0 (Subtype.ext h2)
    exact h2 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  set ψ : (Σ y : T, Fin (e y) × Fin (pl y).deg) → K := fun i => (g i : K) / (g is : K) with hψdef
  have hψF : ∀ i, ψ i ∈ IntermediateField.adjoin ka ({a} : Set K) := fun i => div_mem (g i).2 (g is).2
  have hsum : ∑ i, ψ i * z i = 0 := by
    have h1 := congrArg (fun s : K => s / (g is : K)) hg
    simp only [zero_div, Finset.sum_div] at h1
    rw [← h1]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hψdef]; ring
  have hψ0 : ∀ i, ψ i ∈ (pl i0.1).1 := fun i => by
    rw [← (pl i0.1).1.valuation_le_one_iff, map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hgs))]
    exact his i (Finset.mem_univ _)
  have hψall : ∀ i y, ψ i ∈ (pl y).1 := fun i y =>
    (mem_place_iff_of_mem_adjoin hta (hzr y) (hzr i0.1) (hψF i)).2 (hψ0 i)
  choose r hr using fun i => exists_common_residue_of_mem_adjoin hta (hzr i0.1) (hψF i) (hψ0 i)
  have hR : ∃ i, r i ≠ 0 := by
    by_contra h; push Not at h
    have h1 := hr is (pl i0.1) (hzr i0.1)
    rw [h is, map_zero, sub_zero] at h1
    have h2 : ψ is = 1 := div_self hgs
    rw [h2] at h1; exact not_place_valuation_one_lt_one _ h1
  obtain ⟨i1, hi1, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun i => r i ≠ 0))
    (fun i => (i.2.1 : ℕ)) (by
      obtain ⟨i, hi⟩ := hR; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
  have hri1 : r i1 ≠ 0 := (Finset.mem_filter.1 hi1).2
  obtain ⟨y1, l1, j1⟩ := i1
  set l0 : ℕ := (l1 : ℕ) with hyp439
  set p1 := (pl y1).1.valuation (π y1) with hyp465
  have hp1 : p1 < 1 := (hπ y1).1
  have hp10 : p1 ≠ 0 := PadicSections.B.Voc_unif_ne_zero _ (hπ y1)
  have hl0 : l0 + 1 ≤ e y1 := l1.2
  have hbd : p1 ^ e y1 ≤ p1 ^ (l0 + 1) := pow_le_pow_of_le_one_of_exponent_le hp1.le hl0
  have hbd1 : p1 ^ (l0 + 1) ≤ 1 := pow_le_one' hp1.le _
  have hF4 : ∀ φ ∈ IntermediateField.adjoin ka ({a} : Set K), (pl y1).1.valuation φ < 1 →
      (pl y1).1.valuation φ ≤ p1 ^ (l0 + 1) := fun φ hφ hl =>
    le_trans (by rw [← he y1]; exact valuation_le_sub_const_of_mem_adjoin hta (hzr y1) hφ hl) hbd
  have hψ1 : ∀ i, (pl y1).1.valuation (ψ i) ≤ 1 := fun i =>
    ((pl y1).1.valuation_le_one_iff _).2 (hψall i y1)
  have hzin : ∀ i, (pl y1).1.valuation (z i) ≤ 1 := by
    intro i
    by_cases hy : i.1 = y1
    · obtain ⟨y, l, j⟩ := i
      simp only at hy
      subst hy
      refine valuation_le_of_sub_le_of_le _ (le_trans (hz1 ⟨y, l, j⟩) (pow_le_one' hp1.le _)) ?_
      rw [map_mul, map_pow]
      exact mul_le_one' (pow_le_one' hp1.le _) (((pl y).1.valuation_le_one_iff _).2 (hβ y j))
    · exact le_trans (hz2 i y1 (Ne.symm hy)) (pow_le_one' hp1.le _)
  set Tm : (Σ y : T, Fin (e y) × Fin (pl y).deg) → K := fun i =>
    if i.1 = y1 ∧ (i.2.1 : ℕ) = l0 then
      algebraMap ka K (r i) * (π i.1 ^ (i.2.1 : ℕ) * β i.1 i.2.2) else 0 with hTm
  have hterm : ∀ i, (pl y1).1.valuation (ψ i * z i - Tm i) ≤ p1 ^ (l0 + 1) := by
    intro i
    by_cases hy : i.1 = y1
    · obtain ⟨y, l, j⟩ := i
      simp only at hy
      subst hy
      by_cases hl : (l : ℕ) = l0
      · have hT : Tm ⟨y, l, j⟩ = algebraMap ka K (r ⟨y, l, j⟩) * (π y ^ (l : ℕ) * β y j) := by
          rw [hTm]; simp [hl]
        rw [hT]
        refine valuation_mul_sub_mul_le_of_sub_le _ (hzin _) ?_ (place_valuation_const_le_one₂ _ _) ?_
        · exact hF4 _ (sub_mem (hψF _) (IntermediateField.algebraMap_mem _ _))
            (hr ⟨y, l, j⟩ (pl y) (hzr y))
        · exact le_trans (hz1 ⟨y, l, j⟩) hbd
      · have hT : Tm ⟨y, l, j⟩ = 0 := by rw [hTm]; simp [hl]
        rw [hT, sub_zero, map_mul]
        by_cases hri : r ⟨y, l, j⟩ = 0
        · have h1 := hr ⟨y, l, j⟩ (pl y) (hzr y)
          rw [hri, map_zero, sub_zero] at h1
          exact le_trans (mul_le_of_le_one_right' (hzin _)) (hF4 _ (hψF _) h1)
        · have hle := hmin ⟨y, l, j⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hri⟩)
          simp only at hle
          have hlt : l0 + 1 ≤ (l : ℕ) := by omega
          refine le_trans (mul_le_of_le_one_left' (hψ1 _)) ?_
          refine valuation_le_of_sub_le_of_le _ (le_trans (hz1 ⟨y, l, j⟩) hbd) ?_
          rw [map_mul, map_pow]
          exact le_trans (mul_le_of_le_one_right' (((pl y).1.valuation_le_one_iff _).2 (hβ y j)))
            (pow_le_pow_of_le_one_of_exponent_le hp1.le hlt)
    · have hT : Tm i = 0 := by rw [hTm]; simp [hy]
      rw [hT, sub_zero, map_mul]
      exact le_trans (mul_le_of_le_one_left' (hψ1 _))
        (le_trans (hz2 i y1 (Ne.symm hy)) hbd)
  have hTsum : (pl y1).1.valuation (∑ i, Tm i) ≤ p1 ^ (l0 + 1) := by
    have h1 : ∑ i, Tm i = -(∑ i, (ψ i * z i - Tm i)) := by
      rw [Finset.sum_sub_distrib, hsum]; ring
    rw [h1, Valuation.map_neg]
    exact Valuation.map_sum_le _ (fun i _ => hterm i)
  have hTeq : ∑ i, Tm i = π y1 ^ l0 * ∑ j, algebraMap ka K (r ⟨y1, l1, j⟩) * β y1 j := by
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single y1 (fun y _ hy => Finset.sum_eq_zero (fun p _ => by
      rw [hTm]; simp [hy])) (by simp)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single l1 (fun l _ hl => Finset.sum_eq_zero (fun j _ => by
      rw [hTm]; simp [hyp439, Fin.val_inj, hl])) (by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hTm]; simp [hyp439]; ring
  rw [hTeq, map_mul, map_pow] at hTsum
  have hS : (pl y1).1.valuation (∑ j, algebraMap ka K (r ⟨y1, l1, j⟩) * β y1 j) ≤ p1 := by
    rw [pow_succ] at hTsum
    have hpl : p1 ^ l0 ≠ 0 := pow_ne_zero _ hp10
    calc (pl y1).1.valuation (∑ j, algebraMap ka K (r ⟨y1, l1, j⟩) * β y1 j)
        = (p1 ^ l0)⁻¹ * (p1 ^ l0 * (pl y1).1.valuation
            (∑ j, algebraMap ka K (r ⟨y1, l1, j⟩) * β y1 j)) := by
          rw [inv_mul_cancel_left₀ hpl]
      _ ≤ (p1 ^ l0)⁻¹ * (p1 ^ l0 * p1) := by gcongr
      _ = p1 := inv_mul_cancel_left₀ hpl _
  have h0 := hβi y1 (fun j => r ⟨y1, l1, j⟩) (lt_of_le_of_lt hS hp1)
  exact hri1 (congrFun h0 j1)
