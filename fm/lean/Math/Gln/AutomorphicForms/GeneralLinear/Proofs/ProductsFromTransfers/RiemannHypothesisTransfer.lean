import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.RiemannHypothesisAscent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

namespace GeneralLinearForms.Proofs₂.RiemannHypothesisTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.LargePlaceSets GeneralLinearForms.ProductsFromTransfers

theorem eul_diff (a : Multiset ℂ) : Differentiable ℂ (eulerFactorPolynomial a) := by
  induction a using Multiset.induction_on with
  | empty =>
    have : eulerFactorPolynomial (0 : Multiset ℂ) = fun _ => 1 := by funext X; simp [eulerFactorPolynomial]
    rw [this]; exact differentiable_const _
  | cons z a ih =>
    have : eulerFactorPolynomial (z ::ₘ a) = fun X => (1 - z * X) * eulerFactorPolynomial a X := by funext X; simp [eulerFactorPolynomial]
    rw [this]; exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).mul ih

theorem differentiable_normPower {k : Type} [Field k] [NumberField k] (v : Pl k) : Differentiable ℂ fun s : ℂ => qs v s := by
  have q0 : (q v : ℂ) ≠ 0 := by
    unfold q
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  unfold qs
  exact differentiable_id.neg.const_cpow (Or.inl q0)

theorem prod_diff {L : Type} [Field L] [NumberField L] (R : Finset (Pl L)) (c : Pl L → Multiset ℂ) :
    Differentiable ℂ fun s : ℂ => ∏ w ∈ R, eulerFactorPolynomial (c w) (qs w s) :=
  Differentiable.fun_finsetProd fun w _ => (eul_diff (c w)).comp (differentiable_normPower w)

theorem main : PartialLFunctionOverExtension → RiemannHypothesisUnshiftedSums → RiemannHypothesisPassesUp := by
  intro hE hA k L _ _ _ _ _ hF hk f S' c G hP hG hM s hs ha
  obtain ⟨S, m, R, hm, hEu⟩ := hE k L S' c G hF ⟨f, hP⟩ hG
  have hd := prod_diff R c
  have han : ∀ z, AnalyticAt ℂ (fun s : ℂ => ∏ w ∈ R, eulerFactorPolynomial (c w) (qs w s)) z := fun z =>
    hd.analyticAt z
  have := hA k S m _ hk hm hEu (fun z hz => (hM z hz).mul (han z).meromorphicAt) s hs (ha.mul (han s))
  exact left_ne_zero_of_mul this

end GeneralLinearForms.Proofs₂.RiemannHypothesisTransfer
