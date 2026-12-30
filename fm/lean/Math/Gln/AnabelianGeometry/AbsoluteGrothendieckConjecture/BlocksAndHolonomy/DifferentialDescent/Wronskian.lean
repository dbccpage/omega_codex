import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialDescent.Basic

namespace AbsoluteGrothendieck.HolonomyTower.Desc
open AbsoluteGrothendieck.HolonomyTower
noncomputable section
variable {k : Type} [Field k] {E : k → k} {R : ℕ}

def isHorizontalMatrix (E : k → k) (B M : Matrix (Fin R) (Fin R) k) : Prop :=
  ∀ v, M.mulVec (nb E B v) = nb E B (M.mulVec v)

theorem sum_smul_matrix_mulVec {ι : Type} (s : Finset ι) (a : ι → k) (M : ι → Matrix (Fin R) (Fin R) k) (v : Fin R → k) :
    (∑ l ∈ s, a l • M l).mulVec v = ∑ l ∈ s, a l • (M l).mulVec v := by
  rw [Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun l _ => Matrix.smul_mulVec _ _ _

theorem sum_deriv_smul_horizontal_eq_zero (hE : Der E) {B : Matrix (Fin R) (Fin R) k} {ι : Type} (s : Finset ι)
    (M : ι → Matrix (Fin R) (Fin R) k) (hM : ∀ l, isHorizontalMatrix E B (M l)) (a : ι → k) (ha : ∑ l ∈ s, a l • M l = 0) :
    ∑ l ∈ s, E (a l) • M l = 0 := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  have h0 : ∀ w, ∑ l ∈ s, a l • (M l).mulVec w = 0 := fun w => by
    rw [← sum_smul_matrix_mulVec, ha, Matrix.zero_mulVec]
  have h1 := congrArg (nb E B) (h0 v)
  rw [connection_zero hE, connection_sum hE] at h1
  have h2 : ∑ l ∈ s, nb E B (a l • (M l).mulVec v) =
      ∑ l ∈ s, E (a l) • (M l).mulVec v + ∑ l ∈ s, a l • (M l).mulVec (nb E B v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [connection_smul hE, hM l v]
  rw [h2, h0, add_zero] at h1
  rw [sum_smul_matrix_mulVec, h1, Matrix.zero_mulVec]

theorem sum_conj_smul_eq_zero_of_fixed_matrices (σ : k ≃+* k) {ι : Type} (s : Finset ι) (M : ι → Matrix (Fin R) (Fin R) k)
    (hM : ∀ l i j, σ (M l i j) = M l i j) (a : ι → k) (ha : ∑ l ∈ s, a l • M l = 0) :
    ∑ l ∈ s, σ (a l) • M l = 0 := by
  ext i j
  have h := congrArg σ (congrFun (congrFun ha i) j)
  simpa [Matrix.sum_apply, map_sum, hM] using h

theorem horizontal_one (B : Matrix (Fin R) (Fin R) k) : isHorizontalMatrix E B 1 := fun v => by simp

theorem horizontal_mul₂ {B M N : Matrix (Fin R) (Fin R) k} (hM : isHorizontalMatrix E B M) (hN : isHorizontalMatrix E B N) :
    isHorizontalMatrix E B (M * N) := fun v => by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, hM]

theorem horizontal_pow {B M : Matrix (Fin R) (Fin R) k} (hM : isHorizontalMatrix E B M) (n : ℕ) : isHorizontalMatrix E B (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact horizontal_one B
  | succ n ih => rw [pow_succ]; exact horizontal_mul₂ ih hM

theorem horizontal_zero₂ (hE : Der E) (B : Matrix (Fin R) (Fin R) k) : isHorizontalMatrix E B 0 := fun v => by
  simp [connection_zero hE]

theorem horizontal_add (hE : Der E) {B M N : Matrix (Fin R) (Fin R) k} (hM : isHorizontalMatrix E B M) (hN : isHorizontalMatrix E B N) :
    isHorizontalMatrix E B (M + N) := fun v => by
  rw [Matrix.add_mulVec, Matrix.add_mulVec, hM, hN, connection_add hE]

theorem horizontal_smul_of_deriv_eq_zero (hE : Der E) {B M : Matrix (Fin R) (Fin R) k} (hM : isHorizontalMatrix E B M) {a : k} (ha : E a = 0) :
    isHorizontalMatrix E B (a • M) := fun v => by
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, hM, connection_smul hE, ha, zero_smul, zero_add]

theorem horizontal_map {σ : k ≃+* k} (h : Comm E σ) {B M : Matrix (Fin R) (Fin R) k}
    (hB : ∀ i j, σ (B i j) = B i j) (hM : isHorizontalMatrix E B M) : isHorizontalMatrix E B (M.map σ) := fun v => by
  rw [← vectorMap_vectorMap_symm σ v, connection_vectorMap h hB, map_mulVec_vectorMap, map_mulVec_vectorMap, hM, connection_vectorMap h hB]

theorem card_le_sq_of_horizontal_independent (hE : Der E) {C : Type} [Field C] (cst : C →+* k) (hcs : ∀ a, E a = 0 ↔ ∃ c, a = cst c)
    {B : Matrix (Fin R) (Fin R) k} {m : ℕ} (M : Fin m → Matrix (Fin R) (Fin R) k) (hM : ∀ l, isHorizontalMatrix E B (M l))
    (hli : ∀ c : Fin m → C, ∑ l, cst (c l) • M l = 0 → c = 0) : m ≤ R * R := by
  classical
  have key : ∀ (n : ℕ) (a : Fin m → k), (Finset.univ.filter fun l => a l ≠ 0).card ≤ n →
      ∑ l, a l • M l = 0 → a = 0 := by
    intro n
    induction n with
    | zero =>
      intro a ha _
      funext l
      by_contra h
      have h1 : l ∈ Finset.univ.filter fun l => a l ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have h2 := Finset.card_pos.mpr ⟨l, h1⟩
      omega
    | succ n ih =>
      intro a ha hr
      by_contra h
      obtain ⟨l0, hl0⟩ := Function.ne_iff.mp h
      have hl1 : a l0 ≠ 0 := hl0
      have hr' : ∑ l, ((a l0)⁻¹ * a l) • M l = 0 := by
        have h1 := congrArg (fun X => (a l0)⁻¹ • X) hr
        simpa [Finset.smul_sum, smul_smul] using h1
      have hd := sum_deriv_smul_horizontal_eq_zero hE Finset.univ M hM _ hr'
      have hsub : (Finset.univ.filter fun l => E ((a l0)⁻¹ * a l) ≠ 0) ⊆
          (Finset.univ.filter fun l => a l ≠ 0).erase l0 := by
        intro l hl
        have hl' := (Finset.mem_filter.mp hl).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · rintro rfl
          exact hl' (by rw [inv_mul_cancel₀ hl1, der_apply_one hE])
        · intro h0
          exact hl' (by rw [h0, mul_zero, der_apply_zero hE])
      have hcard := Finset.card_le_card hsub
      have hmem : l0 ∈ Finset.univ.filter fun l => a l ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl1⟩
      rw [Finset.card_erase_of_mem hmem] at hcard
      have hz := ih (fun l => E ((a l0)⁻¹ * a l)) (by omega) hd
      choose c hc using fun l => (hcs _).mp (congrFun hz l)
      have h3 := hli c (by simpa only [← hc] using hr')
      have h4 := hc l0
      rw [inv_mul_cancel₀ hl1, h3] at h4
      simp at h4
  have hL : LinearIndependent k M :=
    Fintype.linearIndependent_iff.mpr fun a ha l => congrFun (key _ a le_rfl ha) l
  have h := hL.fintype_card_le_finrank
  simpa [Module.finrank_matrix] using h

end
end AbsoluteGrothendieck.HolonomyTower.Desc
