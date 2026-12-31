import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.FlatFamilies.IwasawaExponents

open NumberField IsDedekindDomain Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LocalIntertwining

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {ϖ : (v.adicCompletion k)ˣ}

theorem iwasawaExponent_eq_off_pair_and_add_eq (I : In k v n ϖ) {a b : Fin n} {g g' B B' x x' : GL (Fin n) (v.adicCompletion k)} {σ : Fin n → (v.adicCompletion k)ˣ} (hB : IsUpperTriangularWithDiag₂ B σ)
    (hx : x ∈ KO v n) (eg : g = B * x) (h0 : ∀ i j, j < i → B'.val i j = 0) (hx' : x' ∈ KO v n) (eg' : g' = B' * x')
    (hd : ∀ i, i ≠ a → i ≠ b → B'.val i i = B.val i i) (hp : B'.val a a * B'.val b b = B.val a a * B.val b b) :
    (∀ i, i ≠ a → i ≠ b → lw ϖ g' i = lw ϖ g i) ∧ lw ϖ g' a + lw ϖ g' b = lw ϖ g a + lw ϖ g b := by
  obtain ⟨τ, hτ⟩ := exists_isUpperTriangularWithDiag h0
  obtain ⟨y, hy, e1⟩ := exists_unipotent_of_isUpperTriangularWithDiag hB
  obtain ⟨y', hy', e2⟩ := exists_unipotent_of_isUpperTriangularWithDiag hτ
  have n1 := nrm I hy hx (eg.trans (by rw [e1]))
  have n2 := nrm I hy' hx' (eg'.trans (by rw [e2]))
  have d1 : ∀ i, B.val i i = (σ i).val := fun i => by rw [hB i i le_rfl, if_pos rfl]
  have d2 : ∀ i, B'.val i i = (τ i).val := fun i => by rw [hτ i i le_rfl, if_pos rfl]
  have q0 : (q v : ℝ) ≠ 0 := by linarith [I.q2]
  refine ⟨fun i h1 h2 => ?_, ?_⟩
  · have h := hd i h1 h2
    rw [d1, d2] at h
    have := q_inj I ((n2 i).symm.trans ((congrArg norm h).trans (n1 i)))
    omega
  · rw [d1, d1, d2, d2] at hp
    have h := congrArg norm hp
    rw [norm_mul, norm_mul, n1, n1, n2, n2, ← zpow_add₀ q0, ← zpow_add₀ q0] at h
    have := q_inj I h
    omega

theorem lw_lI_mul_eq_and_add_eq (I : In k v n ϖ) (a b : Fin n) (hab : a.val + 1 = b.val) (z : v.adicCompletion k) (g : GL (Fin n) (v.adicCompletion k)) :
    (∀ i, i ≠ a → i ≠ b → lw ϖ (lI a.val z * g) i = lw ϖ g i) ∧ lw ϖ (lI a.val z * g) a + lw ϖ (lI a.val z * g) b = lw ϖ g a + lw ϖ g b := by
  have h : b ≠ a := fun e => by rw [e] at hab; omega
  obtain ⟨y, x, hy, hx, eg⟩ := iwasawaExponent_spec₂ I g
  set σ : Fin n → (v.adicCompletion k)ˣ := fun j => ϖ ^ lw ϖ g j
  set B := y * dg σ with hBd
  have hB : IsUpperTriangularWithDiag₂ B σ := isUpperTriangularWithDiag_unipotent_mul_diagonal hy σ
  have h0 : ∀ i j, j < i → B.val i j = 0 := fun i j hj => by rw [hB i j hj.le, if_neg hj.ne']
  have da : B.val a a ≠ 0 := by rw [hB a a le_rfl, if_pos rfl]; exact (σ a).ne_zero
  have db : B.val b b ≠ 0 := by rw [hB b b le_rfl, if_pos rfl]; exact (σ b).ne_zero
  rw [lI_eq_tv a b hab h]
  by_cases hn : ‖z * B.val a a‖ ≤ ‖B.val b b + z * B.val a b‖
  · have hD : B.val b b + z * B.val a b ≠ 0 := fun e => by
      rw [e, norm_zero] at hn
      have h1 : z * B.val a a = 0 := norm_le_zero_iff.1 hn
      have h2 : z = 0 := (mul_eq_zero.1 h1).resolve_right da
      rw [h2, zero_mul, add_zero] at e
      exact db e
    set c := z * B.val a a / (B.val b b + z * B.val a b) with hc
    have c1 : ‖c‖ ≤ 1 := by rw [hc, norm_div]; exact div_le_one_of_le₀ hn (norm_nonneg _)
    obtain ⟨k1, k2, k3⟩ := case1 a b hab h B h0 z c (div_mul_cancel₀ _ hD)
    refine iwasawaExponent_eq_off_pair_and_add_eq I hB hx eg k1 ((KO v n).mul_mem (transvection_mem_integralGL₃ I b a h c1) hx) ?_ k2 k3
    rw [eg, ← transvection_inv_eq_neg]
    simp only [mul_assoc, inv_mul_cancel_left]
  · have hn' := not_le.1 hn
    have hA : z * B.val a a ≠ 0 := fun e => by
      rw [e, norm_zero] at hn'; exact absurd hn' (not_lt.2 (norm_nonneg _))
    set c := (B.val b b + z * B.val a b) / (z * B.val a a) with hc
    have c1 : ‖c‖ ≤ 1 := by rw [hc, norm_div]; exact div_le_one_of_le₀ hn'.le (norm_nonneg _)
    obtain ⟨k1, k2, k3⟩ := case2 a b hab h B h0 z c (div_mul_cancel₀ _ hA)
    have w1 : (BlockWeylElement a b h.symm : GL (Fin n) (v.adicCompletion k)) ∈ KO v n :=
      (KO v n).mul_mem ((KO v n).mul_mem (transvection_mem_integralGL₃ I _ _ _ (by simp)) (transvection_mem_integralGL₃ I _ _ _ (by simp))) (transvection_mem_integralGL₃ I _ _ _ (by simp))
    have w2 : tv a b h.symm (-c) * BlockWeylElement a b h.symm ∈ KO v n := (KO v n).mul_mem (transvection_mem_integralGL₃ I _ _ _ (by simpa using c1)) w1
    refine iwasawaExponent_eq_off_pair_and_add_eq I hB hx eg k1 ((KO v n).mul_mem ((KO v n).inv_mem w2) hx) ?_ k2 k3
    rw [eg]
    simp only [mul_assoc, mul_inv_cancel_left]

end GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
