import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.LastRow

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingCosetRepresentatives
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

theorem sum_castLE {M : Type} [AddCommMonoid M] {p n : ℕ} (h : p ≤ n) (f : Fin n → M)
    (hf : ∀ c : Fin n, p ≤ c.val → f c = 0) : ∑ c, f c = ∑ c : Fin p, f (Fin.castLE h c) := by
  have e : ∑ c : Fin p, f (Fin.castLE h c) = ∑ c ∈ Finset.univ.map (Fin.castLEEmb h), f c := by
    rw [Finset.sum_map]; rfl
  rw [e]; symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply hf
  by_contra hlt; push Not at hlt
  exact hc (Finset.mem_map.2 ⟨⟨c, hlt⟩, Finset.mem_univ _, rfl⟩)

theorem mul_up_apply {K : Type} [Field K] {n p : ℕ} (hM : MatApi K n) (h : p ≤ n) (X : GL (Fin n) K)
    (B : GL (Fin p) K) (a b : Fin n) : (X * up h B).val a b =
      if hb : b.val < p then ∑ c : Fin p, X.val a (Fin.castLE h c) * B.val c ⟨b, hb⟩ else X.val a b := by
  have e := (hM.up p h B).2.2.2.2
  rw [Units.val_mul, mul_apply]
  simp_rw [e]
  split_ifs with hb
  · rw [sum_castLE h]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [dif_pos ⟨by simp, hb⟩]; rfl
    · intro c hc
      have hne : c ≠ b := fun e' => by subst e'; omega
      rw [dif_neg (fun q => by omega), if_neg hne, mul_zero]
  · rw [Finset.sum_eq_single b]
    · rw [dif_neg (fun q => hb q.2), if_pos rfl, mul_one]
    · intro c _ hc; rw [dif_neg (fun q => hb q.2), if_neg hc, mul_zero]
    · intro q; exact absurd (Finset.mem_univ _) q

theorem key {K : Type} [Field K] {n p : ℕ} (hS : St_mat) (h : p ≤ n) (hp : 0 < p) (γ : GL (Fin n) K)
    (hγ : IsUnipotentFromRow p γ) (A : GL (Fin p) K) :
    IsUnipotentFromRow (p - 1) (γ * (up h A)⁻¹) ↔ lastRow₄ A = fun b => γ.val ⟨p - 1, by omega⟩ (Fin.castLE h b) := by
  set L' : Fin n := ⟨p - 1, by omega⟩ with hL'
  set r : Fin p → K := fun b => γ.val L' (Fin.castLE h b) with hr
  have F1 : ∀ a : Fin n, p ≤ a.val → ∀ c : Fin p, γ.val a (Fin.castLE h c) = 0 := by
    intro a ha c
    have hc := c.isLt
    rw [hγ a (Fin.castLE h c) ha (by rw [Fin.le_def]; simp; omega), if_neg]
    intro e; rw [Fin.ext_iff] at e; simp at e; omega
  have E : ∀ a b : Fin n, (γ * (up h A)⁻¹).val a b = if hb : b.val < p then
      ∑ c : Fin p, γ.val a (Fin.castLE h c) * (A⁻¹).val c ⟨b, hb⟩ else γ.val a b := by
    intro a b; rw [← map_inv]; exact mul_up_apply (hS K n) h γ A⁻¹ a b
  have V : ∀ w : Fin p → K, ∀ j, ∑ c : Fin p, w c * (A⁻¹).val c j = (w ᵥ* (A⁻¹).val) j := by
    intro w j; simp [vecMul, dotProduct]
  have L1 : ∀ j : Fin p, lastRow₄ (1 : GL (Fin p) K) j = if (⟨p - 1, by omega⟩ : Fin p) = j then 1 else 0 := by
    intro j; rw [lastRow_apply₄ hp]; rfl
  constructor
  · intro hq
    have hv : r ᵥ* (A⁻¹).val = lastRow₄ (1 : GL (Fin p) K) := by
      funext j
      have hj := j.isLt
      have q := hq L' (Fin.castLE h j) le_rfl (by rw [Fin.le_def]; simp [L']; omega)
      rw [E, dif_pos (by simp)] at q
      rw [← V, L1]
      have ej : (⟨(Fin.castLE h j).val, by simp⟩ : Fin p) = j := Fin.ext rfl
      rw [ej] at q
      rw [q]
      by_cases hh : j.val = p - 1
      · have hh' : p - 1 = j.val := hh.symm
        simp [Fin.ext_iff, L', hh']
      · have hh' : ¬ p - 1 = j.val := fun e => hh e.symm
        simp [Fin.ext_iff, L', hh']
    have := (hS K p).lrow 1 A
    rw [one_mul] at this
    rw [this, ← hv, vecMul_vecMul, Units.inv_mul, vecMul_one]
  · intro hl
    have hv : r ᵥ* (A⁻¹).val = lastRow₄ (1 : GL (Fin p) K) := by
      rw [← hl, ← (hS K p).lrow, mul_inv_cancel]
    intro a b ha hba
    have hba' : b.val ≤ a.val := hba
    rw [E]
    by_cases hb : b.val < p
    · rw [dif_pos hb]
      by_cases hap : p ≤ a.val
      · rw [Finset.sum_eq_zero (fun c _ => by rw [F1 a hap c, zero_mul]), if_neg]
        intro e; subst e; omega
      · have eaL : a = L' := Fin.ext (by simp [L']; omega)
        rw [eaL]
        rw [show (∑ c : Fin p, γ.val L' (Fin.castLE h c) * (A⁻¹).val c ⟨b, hb⟩) = (r ᵥ* (A⁻¹).val) ⟨b, hb⟩ from V r _]
        rw [hv, L1]
        by_cases hh : b.val = p - 1
        · have hh' : p - 1 = b.val := hh.symm
          simp [Fin.ext_iff, L', hh']
        · have hh' : ¬ p - 1 = b.val := fun e => hh e.symm
          simp [Fin.ext_iff, L', hh']
    · rw [dif_neg hb]
      have hap : p ≤ a.val := by omega
      exact hγ a b hap hba

theorem main : St_mat → St_rep := by
  intro hS k _ n p h hp
  have rep_l : ∀ ξ : Fin p → k, ξ ≠ 0 → lastRow₄ (rep ξ) = ξ := fun ξ hξ => by
    have hex : ∃ γ : GL (Fin p) k, lastRow₄ γ = ξ := exists_lastRow_eq_of_ne_zero ξ hξ
    unfold rep; rw [dif_pos hex]; exact hex.choose_spec
  refine ⟨rep_l, fun γ hγ => ?_⟩
  set L' : Fin n := ⟨p - 1, by omega⟩ with hL'
  set r : Fin p → k := fun b => γ.val L' (Fin.castLE h b) with hr
  have hrz : r ≠ 0 := by
    intro hz
    have hinv : IsUnipotentFromRow p γ⁻¹ := ((hS k n).qs p).2.2 γ hγ
    have e : (γ.val * (γ⁻¹).val) L' L' = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq]
    rw [mul_apply, Finset.sum_eq_zero] at e
    · exact zero_ne_one e
    intro c _
    by_cases hc : c.val < p
    · have : γ.val L' c = r ⟨c, hc⟩ := rfl
      rw [this, hz, Pi.zero_apply, zero_mul]
    · have q := hinv c L' (by omega) (by rw [Fin.le_def]; simp [L']; omega)
      rw [q, if_neg (fun e => by rw [Fin.ext_iff] at e; simp [L'] at e; omega), mul_zero]
  refine ⟨⟨r, hrz⟩, (key hS h hp γ hγ (rep r)).2 (rep_l r hrz), ?_⟩
  rintro ⟨ξ, hξ⟩ hq
  have := (key hS h hp γ hγ (rep ξ)).1 hq
  rw [rep_l ξ hξ] at this
  exact Subtype.ext this

end GeneralLinearForms.Proofs₂.UnfoldingCosetRepresentatives
