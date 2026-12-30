import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.LastEntryCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem norm_d (hb : St_bas) {d : u.adicCompletion k} {ε : ℝ} (hε : ε < 1) (h : ‖d - 1‖ ≤ ε) : ‖d‖ = 1 := by
  have um := fun x y : u.adicCompletion k => (((hb k).nrm u x).2.2 y).2
  apply le_antisymm
  · have := um (d - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h.trans hε.le) (by simp))
  · by_contra hlt
    rw [not_le] at hlt
    have := um d (-(d - 1))
    rw [show d + -(d - 1) = 1 by ring, norm_neg, norm_one] at this
    exact absurd this (not_le.2 (max_lt hlt (h.trans_lt hε)))

theorem one_le (a b : Fin (J + 1)) : ‖(1 : Matrix (Fin (J + 1)) (Fin (J + 1)) (u.adicCompletion k)) a b‖ ≤ 1 := by
  by_cases h : a = b
  · rw [h, Matrix.one_apply_eq, norm_one]
  · rw [Matrix.one_apply_ne h, norm_zero]; exact zero_le_one

theorem k1_dec (hb : St_bas) (hc : St_cmp) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1)
    {γ : GL (Fin (J + 1)) (u.adicCompletion k)} (hγ : K1 u M' γ) :
    ∃ p y : GL (Fin (J + 1)) (u.adicCompletion k), γ = p * y ∧ p ∈ KO u (J + 1) ∧ IsUnipotentFromRow J p ∧ y ∈ KO u (J + 1) ∧
      ∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖ := by
  have um := fun x y : u.adicCompletion k => (((hb k).nrm u x).2.2 y).2
  have hδ : 0 ≤ ‖pv u M'.val‖ := norm_nonneg _
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin (J + 1)) (Fin (J + 1)) (u.adicCompletion k),
      ∀ a b, E a b = if a = Fin.last J then (γ.val - 1) (Fin.last J) b else 0 := ⟨fun a b => _, fun a b => rfl⟩
  obtain ⟨wl, hwl⟩ : ∃ wl, wl = (γ.val - 1) (Fin.last J) (Fin.last J) := ⟨_, rfl⟩
  have hEb : ∀ a b, ‖E a b‖ ≤ ‖pv u M'.val‖ := fun a b => by
    rw [hE]; split_ifs
    · exact hγ.2 b
    · rw [norm_zero]; exact hδ
  have hd : ‖1 + wl‖ = 1 := norm_d hb hε (by rw [add_sub_cancel_left, hwl]; exact hγ.2 _)
  have hd0 : 1 + wl ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + wl)⁻¹ := ⟨_, rfl⟩
  have hsn : ‖s‖ = 1 := by rw [hs, norm_inv, hd, inv_one]
  have hs1 : 1 - s - s * wl = 0 := by
    have : s * (1 + wl) = 1 := by rw [hs]; exact inv_mul_cancel₀ hd0
    linear_combination -this
  have hEE : E * E = wl • E := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last J)]
    · rw [Matrix.smul_apply, hE a, hE (Fin.last J) b, hE a b, if_pos rfl, smul_eq_mul, ← hwl]
      split_ifs <;> simp
    · intro c _ hcl
      rw [hE c b, if_neg hcl, mul_zero]
    · simp
  have h1 : (1 + E) * (1 - s • E) = 1 := by
    have : (1 + E) * (1 - s • E) = 1 + (1 - s - s * wl) • E := by
      rw [add_mul, one_mul, mul_sub, mul_one, Matrix.mul_smul, hEE, smul_smul]; module
    rw [this, hs1, zero_smul, add_zero]
  have h2 : (1 - s • E) * (1 + E) = 1 := by
    have : (1 - s • E) * (1 + E) = 1 + (1 - s - s * wl) • E := by
      rw [mul_add, mul_one, sub_mul, one_mul, Matrix.smul_mul, hEE, smul_smul]; module
    rw [this, hs1, zero_smul, add_zero]
  have hy : (⟨1 + E, 1 - s • E, h1, h2⟩ : GL (Fin (J + 1)) (u.adicCompletion k)) ∈ KO u (J + 1) := by
    rw [(hc k (J + 1)).ko]
    intro a b
    refine ⟨?_, ?_⟩
    · show ‖(1 + E) a b‖ ≤ 1
      rw [Matrix.add_apply]
      exact (um _ _).trans (max_le (one_le a b) ((hEb a b).trans hε.le))
    · show ‖(1 - s • E) a b‖ ≤ 1
      rw [Matrix.sub_apply, sub_eq_add_neg]
      refine (um _ _).trans (max_le (one_le a b) ?_)
      rw [norm_neg, Matrix.smul_apply, smul_eq_mul, norm_mul, hsn, one_mul]
      exact (hEb a b).trans hε.le
  refine ⟨γ * (⟨1 + E, 1 - s • E, h1, h2⟩ : GL (Fin (J + 1)) (u.adicCompletion k))⁻¹, ⟨1 + E, 1 - s • E, h1, h2⟩,
    (inv_mul_cancel_right _ _).symm, mul_mem hγ.1 (inv_mem hy), ?_, hy, fun a b => ?_⟩
  · intro a b ha _
    have hal : a = Fin.last J := Fin.ext (by have := a.isLt; simp; omega)
    subst hal
    show (γ.val * (1 - s • E)) (Fin.last J) b = _
    have row : ∀ c, γ.val (Fin.last J) c = (1 + E) (Fin.last J) c := fun c => by
      rw [Matrix.add_apply, hE, if_pos rfl, Matrix.sub_apply]; ring
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun c _ => by rw [row c], ← Matrix.mul_apply, h1, Matrix.one_apply]
  · show ‖(1 + E - 1) a b‖ ≤ _
    rw [add_sub_cancel_left]; exact hEb a b

theorem fix_lev (hc : St_cmp) {n : ℕ} {S : Set (Pl k)} (hS : u ∈ S) {M' : (Ad k)ˣ} {F : G k n → ℂ} (hF : Lev S M' F) {x : GL (Fin n) (u.adicCompletion k)}
    (h1 : x ∈ KO u n) (h2 : ∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv u M'.val‖) (y : G k n) : F (y * finitePlaceEmbedding u x) = F y := by
  refine hF _ y ⟨?_, fun w hw => ((hc k _).jF u x).2.2 w (fun e => hw (e ▸ hS)), fun w => ?_⟩
  · rw [((hc k _).jF u x).1, Units.val_one, sub_self, norm_zero]
  · by_cases hw : w = u
    · subst hw; rw [((hc k _).jF w x).2.1]; exact ⟨h1, h2⟩
    · rw [((hc k _).jF u x).2.2 w hw]; exact ⟨one_mem _, fun a b => by simp⟩

theorem apply_mul_localEmbed_of_mirahoric (hb : St_bas) (hc : St_cmp) {M' : (Ad k)ˣ} (hε : ‖pv u M'.val‖ < 1) {F : G k (J + 1) → ℂ} (hF : K1F u M' F)
    {γ : GL (Fin (J + 1)) (u.adicCompletion k)} (hγ : K1 u M' γ) (g : G k (J + 1)) : F (g * finitePlaceEmbedding u γ) = F g := by
  obtain ⟨p, y, rfl, hp, hq, hy, hy2⟩ := k1_dec hb hc hε hγ
  rw [map_mul, ← mul_assoc, fix_lev hc (Set.mem_singleton u) hF.2 hy hy2, hF.1 p hp hq]

theorem ex_M (K : AdelicBasicFacts) (M : (Ad k)ˣ) (t : (u.adicCompletion k)ˣ) :
    ∃ M' : (Ad k)ˣ, pv u M'.val = pv u M.val * t.val := by
  obtain ⟨z, hz⟩ := GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.idele (K.bas k) (K.cmp k 1) u t
  have h : (gv u (finitePlaceEmbedding u (blockScalarDiagonal 1 t) : G k 1)).val 0 0 = (gv u (blockScalarDiagonal 1 z : G k 1)).val 0 0 := by rw [hz]
  rw [((K.cmp k 1).jF u _).2.1] at h
  have e1 : (blockScalarDiagonal 1 t : GL (Fin 1) (u.adicCompletion k)).val 0 0 = t.val := by simp [blockScalarDiagonal]
  have e2 : (gv u (blockScalarDiagonal 1 z : G k 1)).val 0 0 = pv u z.val := by
    show pv u ((blockScalarDiagonal 1 z : G k 1).val 0 0) = _
    simp [blockScalarDiagonal]
  refine ⟨M * z, ?_⟩
  rw [Units.val_mul, map_mul, ← e2, ← h, e1]

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound
