import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.TensorMultisetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerTermsOfProducts
open GeneralLinearForms.SatakeSystemBackground

theorem expand {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (a b : Sys F) (m : Multiset (ℝ × Sys F))
    (hps : GeneralLinearForms.EulerProductPoles.PowerSumTensorRules) (hq : ∀ v : Pl F, 2 ≤ q v) (hT : Terms S a b m) (i : ℕ) (p : PlaceExponentPair F) (hp : p.1 ∉ S) :
    ps i a p * ps i b p = (m.map fun x => ((Qp p ^ ((i : ℝ) * x.1) : ℝ) : ℂ) * ps i x.2 p).sum := by
  have hq0 : 0 < q p.1 := by linarith [hq p.1]
  unfold ps
  rw [← hps.powerSumTensor, hT p.1 hp, Multiset.map_bind, Multiset.sum_bind]
  apply congrArg
  apply Multiset.map_congr rfl
  intro x _
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  apply congrArg
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp, mul_pow]
  rw [mul_comm]
  congr 1
  rw [← Complex.ofReal_pow]
  congr 1
  unfold Qp
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (q p.1) (p.2 : ℕ), ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le]
  congr 1
  push_cast
  ring

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.St_ps → GeneralLinearForms.EulerProductPoles.St_indep → GeneralLinearForms.EulerProductPoles.ClosedFamilyProductTerms := by
  intro hq1 hps hind Θ F _ _ S C hΘ c d m hT
  have hq := (hq1 F).1
  have h1 : ∀ n : Multiset (ℝ × C.B), C.Tm c d n → ∀ (i : ℕ) (p : PlaceExponentPair F), p.1 ∉ S →
      ps i (C.sys c) p * ps i (C.sys d) p =
        (n.map fun x => ((Qp p ^ ((i : ℝ) * x.1) : ℝ) : ℂ) * ps i (C.sys x.2) p).sum := by
    intro n hn i p hp
    rw [expand S _ _ _ hps hq hn i p hp, Multiset.map_map]
    rfl
  have huniq : ∀ n, C.Tm c d n → n = m := by
    intro n hn
    apply uniq_lin C.fn (hind Θ F S C hΘ)
    funext p
    rw [multiset_sum_map_apply, multiset_sum_map_apply]
    have e1 := h1 n hn 1 p.1 p.2
    have e2 := h1 m hT 1 p.1 p.2
    simp only [Nat.cast_one, one_mul] at e1 e2
    unfold ClosedCuspFamily.fn
    rw [← e1, ← e2]
  refine ⟨h1 m hT, huniq, ?_, ?_⟩
  · apply huniq
    intro v hv
    have hcu : ∀ e : C.B, (C.sys e v).map sg = C.sys e v :=
      fun e => map_complexInvolution_eq_self_of_inv_eq_conj _ ((hΘ.api F).uni S (C.sys e) (C.cusp e) v hv).1
    rw [← hcu c, ← hcu d, ← map_sg_tensor, hT v hv]
    simp only [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
    apply Multiset.bind_congr
    intro x _
    conv_rhs => rw [← hcu x.2, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp]
    rw [sg_mul_ofReal, Real.rpow_neg (by linarith [hq v])]
  · intro v hv
    rw [tensor_comm_terms]
    exact hT v hv

end GeneralLinearForms.Proofs₂.EulerTermsOfProducts
