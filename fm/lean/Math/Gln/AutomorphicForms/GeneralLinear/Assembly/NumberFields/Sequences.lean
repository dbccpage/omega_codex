import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem seq_add {A : Type} [AddCommGroup A] {n : ℕ} (X : Fin n → A) (j : Fin n → ℤ) (hj : Function.Injective j)
    (h : ∀ t, ∑ k : Fin n, (j t ^ (k : ℕ)) • X k = 0) : ∃ N : ℕ, 0 < N ∧ ∀ k, N • X k = 0 := by
  have d : (Matrix.vandermonde j).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hj
  refine ⟨_, Int.natAbs_pos.2 d, fun k => natAbs_nsmul_eq_zero.2 ?_⟩
  have e : ∑ t, (Matrix.vandermonde j).adjugate k t • ∑ l, Matrix.vandermonde j t l • X l = 0 :=
    Finset.sum_eq_zero fun t _ => by simp only [Matrix.vandermonde_apply, h t, smul_zero]
  simp only [Finset.smul_sum, smul_smul] at e
  rw [Finset.sum_comm] at e
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul] at e
  simpa [Matrix.one_apply] using e

theorem seq_mul {n : ℕ} (X : Fin n → ℂ) (hX : ∀ k, X k ≠ 0) (j : Fin n → ℕ) (hj : Function.Injective j)
    (h : ∀ t, ∏ k : Fin n, X k ^ (j t ^ (k : ℕ)) = 1) : ∃ N : ℕ, 0 < N ∧ ∀ k, X k ^ N = 1 := by
  obtain ⟨N, h0, hN⟩ := seq_add (fun k => Additive.ofMul (Units.mk0 (X k) (hX k))) (fun t => (j t : ℤ)) (Nat.cast_injective.comp hj) fun t => by
    simp only [← Nat.cast_pow, natCast_zsmul, ← ofMul_pow, ← ofMul_prod, ofMul_eq_zero]
    ext
    simpa using h t
  refine ⟨N, h0, fun k => ?_⟩
  have := hN k
  rw [← ofMul_pow, ofMul_eq_zero] at this
  simpa using congrArg Units.val this

theorem s_seq : St_seq := by
  intro cr fam K _ _
  obtain ⟨r, μ, hμ, sep⟩ := fam K
  have C := cr K
  have up := (Main.Top.numberFieldPlaces_aux_holds ℚ K).2.2
  have n0 : ∀ e : Pl K → ℂ, Chr e → ∀ v, e v ≠ 0 := fun e h v => norm_ne_zero_iff.1 (by rw [C.norm e h]; exact one_ne_zero)
  have hχ : ∀ j : ℕ, Chr (∏ i : Fin r, μ i ^ (j ^ ((i : ℕ) + 1))) := fun j =>
    Finset.prod_induction _ Chr C.mul C.one fun i _ => C.pow _ _ (hμ i)
  refine ⟨r, _, hχ, fun v w hv ne u y J hJ => ?_⟩
  by_contra lt
  have le : r + 1 ≤ J.card := by omega
  set j := J.orderEmbOfCardLe le
  have hj := fun t => hJ _ (J.orderEmbOfCardLe_mem le t)
  have y0 : y ≠ 0 := fun e => n0 _ (hχ _) w (by rw [hj 0, e, zero_mul])
  set f := w.asIdeal.inertiaDeg (𝓞 ℚ) with hf
  obtain ⟨N, h0, hN⟩ := seq_mul (Fin.cons y⁻¹ fun i : Fin r => μ i w / μ i v ^ f)
    (Fin.cases (inv_ne_zero y0) fun i => div_ne_zero (n0 _ (hμ i) w) (pow_ne_zero _ (n0 _ (hμ i) v))) j j.injective fun t => by
      have a := hj t
      have b := pow_ne_zero f (n0 _ (hχ (j t)) v)
      simp only [Finset.prod_apply, Pi.pow_apply] at a b
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, pow_one, Fin.val_succ, div_pow, pow_right_comm _ f,
        Finset.prod_div_distrib, Finset.prod_pow]
      rw [a, mul_div_cancel_right₀ _ b, inv_mul_cancel₀ y0]
  obtain ⟨i, hi⟩ := sep w v N (f * N) ne h0 (Nat.mul_pos (up w).1 h0) (by
    rw [(up w).2, (up v).2, show v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from hv, pow_one, u, pow_mul])
  have := hN i.succ
  rw [Fin.cons_succ, div_pow, ← pow_mul, div_eq_one_iff_eq (pow_ne_zero _ (n0 _ (hμ i) v))] at this
  exact hi this

end GeneralLinearForms.LanglandsGroupStatements
