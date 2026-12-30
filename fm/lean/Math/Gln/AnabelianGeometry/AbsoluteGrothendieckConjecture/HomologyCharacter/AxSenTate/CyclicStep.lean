import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Contractions
import Mathlib.FieldTheory.Fixed
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
variable {K Γ : Type} [NormedField K] [IsUltrametricDist K] [Group Γ] [MulSemiringAction Γ K] {p : ℕ}

variable (K) in
abbrev adm_F (G : Subgroup Γ) : Subfield K := FixedPoints.subfield G K

theorem adm_mem {G : Subgroup Γ} {x : K} : x ∈ adm_F K G ↔ ∀ σ ∈ G, σ • x = x :=
  ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ.1 σ.2⟩

theorem adm_smul_mem {G : Subgroup Γ} (hG : G.Normal) (γ : Γ) {x : K} (hx : x ∈ adm_F K G) :
    γ • x ∈ adm_F K G := by
  refine adm_mem.2 fun σ hσ => ?_
  have h := adm_mem.1 hx _ (hG.conj_mem' σ hσ γ)
  calc σ • γ • x = γ • (γ⁻¹ * σ * γ) • x := by
        rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = γ • x := by rw [h]

def adm_Cos (δ : Γ) (G G' : Subgroup Γ) : Prop := ∀ σ ∈ G, ∃ k : ℕ, ∃ τ ∈ G', σ = δ ^ k * τ

theorem adm_pow_fix {δ : Γ} {w : K} (h : δ • w = w) (k : ℕ) : δ ^ k • w = w := by
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih => rw [pow_succ, mul_smul, h, ih]

theorem adm_up {δ : Γ} {G G' : Subgroup Γ} (hc : adm_Cos δ G G') {w : K} (hw : w ∈ adm_F K G')
    (h : δ • w = w) : w ∈ adm_F K G := by
  refine adm_mem.2 fun σ hσ => ?_
  obtain ⟨k, τ, hτ, rfl⟩ := hc σ hσ
  rw [mul_smul, adm_mem.1 hw τ hτ, adm_pow_fix h]

theorem adm_tr_mem {δ : Γ} {G G' : Subgroup Γ} (hn : G'.Normal) (hc : adm_Cos δ G G') {N : ℕ}
    (hN : δ ^ N ∈ G') {w : K} (hw : w ∈ adm_F K G') :
    ∑ i ∈ Finset.range N, δ ^ i • w ∈ adm_F K G := by
  refine adm_up hc (sum_mem fun i _ => adm_smul_mem hn _ hw) ?_
  have h1 := Finset.sum_range_succ (fun i => δ ^ i • w) N
  rw [Finset.sum_range_succ', adm_mem.1 hw _ hN, pow_zero, one_smul] at h1
  rw [Finset.smul_sum, ← add_right_cancel h1]
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', mul_smul]

theorem prod_pow_smul_mem_fixedField {δ : Γ} {G G' : Subgroup Γ} (hn : G'.Normal) (hc : adm_Cos δ G G') {N : ℕ}
    (hN : δ ^ N ∈ G') {w : K} (hw : w ∈ adm_F K G') (hw0 : w ≠ 0) :
    ∏ i ∈ Finset.range N, δ ^ i • w ∈ adm_F K G := by
  refine adm_up hc (prod_mem fun i _ => adm_smul_mem hn _ hw) ?_
  have h1 := Finset.prod_range_succ (fun i => δ ^ i • w) N
  rw [Finset.prod_range_succ', adm_mem.1 hw _ hN, pow_zero, one_smul] at h1
  rw [Finset.smul_prod', ← mul_right_cancel₀ hw0 h1]
  exact Finset.prod_congr rfl fun i _ => by rw [pow_succ', mul_smul]

theorem adm_move_lt (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖)
    (hres : ∀ (σ : Γ) (z : K), ‖z‖ = 1 → ‖σ • z - z‖ < 1) {γ : Γ} {x : K} (hx0 : x ≠ 0) {n : ℕ}
    (hx : γ ^ p ^ n • x = x) : ‖γ • x / x - 1‖ < 1 := by
  have hz : ‖γ • x / x‖ = 1 := by rw [norm_div, hiso, div_self (norm_ne_zero_iff.2 hx0)]
  have h0 : ∀ σ : Γ, σ • x ≠ 0 := fun σ => by
    rw [← norm_ne_zero_iff, hiso]; exact norm_ne_zero_iff.2 hx0
  have ht : ∀ N : ℕ, ∏ i ∈ Finset.range N, γ ^ i • (γ • x / x) = γ ^ N • x / x := by
    intro N
    induction N with
    | zero => rw [Finset.prod_range_zero, pow_zero, one_smul, div_self hx0]
    | succ N ih =>
      have h1 := h0 (γ ^ N)
      rw [Finset.prod_range_succ, ih, div_eq_mul_inv (γ • x), smul_mul', smul_inv'', ← mul_smul,
        ← pow_succ]
      field_simp
  have h2 := adm_prod_lt (f := fun i => γ ^ i • (γ • x / x)) hz (fun i => by rw [hiso, hz])
    (fun i => hres _ _ hz) (p ^ n)
  rw [ht, hx, div_self hx0, norm_sub_rev] at h2
  exact adm_root_lt hp hpK hz n h2

theorem adm_move_le (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hiso : ∀ (σ : Γ) (x : K), ‖σ • x‖ = ‖x‖)
    (hres : ∀ (σ : Γ) (z : K), ‖z‖ = 1 → ‖σ • z - z‖ < 1) {γ : Γ} {G G' : Subgroup Γ}
    (hn : G'.Normal) (hc : adm_Cos γ G G') {n : ℕ} (hN : γ ^ p ^ n ∈ G') {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ y ∈ adm_F K G, ‖y‖ < 1 → ‖y‖ ≤ a ^ p ^ n) {x : K} (hx : x ∈ adm_F K G') :
    ‖γ • x - x‖ ≤ a * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have h1 := adm_move_lt hp hpK hiso hres hx0 (adm_mem.1 hx _ hN)
  have hy : γ • x / x - 1 ∈ adm_F K G' := sub_mem (div_mem (adm_smul_mem hn γ hx) hx) (one_mem _)
  have e : γ • x - x = (γ • x / x - 1) * x := by field_simp
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  generalize γ • x / x - 1 = y at h1 hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa using ha
  have hne := pow_ne_zero n hp.ne_zero
  have h2 : ‖∏ i ∈ Finset.range (p ^ n), γ ^ i • y‖ = ‖y‖ ^ p ^ n := by
    rw [norm_prod]
    simp only [hiso, Finset.prod_const, Finset.card_range]
  have h3 := hd _ (prod_pow_smul_mem_fixedField hn hc hN hy hy0) (by rw [h2]; exact pow_lt_one₀ (norm_nonneg _) h1 hne)
  rw [h2] at h3
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ha hne).1 h3

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
