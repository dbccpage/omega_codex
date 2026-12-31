import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.Assembly.Eigenforms.WeakProducts

open Filter RamanujanSelberg NumberField Polynomial

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

theorem prod_nthRoots {f : ℕ} (hf : 0 < f) (z x : ℂ) : ((nthRoots f z).map fun y => 1 - y * x).prod = 1 - z * x ^ f := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hf.ne']
  have hm : (X ^ f - C z : ℂ[X]).Monic := monic_X_pow_sub_C z hf.ne'
  have hc : (nthRoots f z).card = f := by
    rw [nthRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  have h := (IsAlgClosed.splits (X ^ f - C z : ℂ[X])).eval_eq_prod_roots_of_monic hm x⁻¹
  have : ((nthRoots f z).map fun y => 1 - y * x) = (nthRoots f z).map fun y => x * (x⁻¹ - y) :=
    Multiset.map_congr rfl fun y _ => by field_simp
  rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc, nthRoots, ← h]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_comm]

theorem s_ring : St_ring := by
  intro dg chr im spl rq F K _ _ fl
  have d := dg K
  have tm := fun α h => (spl K _ (F.level K) α h).1
  have htn : ∀ α β, F.RepK K α → F.RepK K β → F.RepK K (ProductsFromTransfers.tn α β) := fun α β a b =>
    F.congrK K _ _ (F.tensorK K α β a b) (.of_forall fun v => multiset_tensor_eq_ten _ _)
  refine ⟨tm, F.congrK K, htn, fun α a => ?_, fun α e a he => ?_, fun α a => ?_, fun γ h => ?_, fun α h => (spl K _ (F.level K) α h).2⟩
  · obtain ⟨n, hn⟩ := tm α a
    exact F.congrK K _ _ (F.dualK K α a) (hn.mono fun v hv => Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hv.2 z hz))
  · obtain ⟨χ, hχ⟩ := (chr K).idele e he
    refine F.congrK K _ _ (htn _ _ a (F.character K χ)) (.of_forall fun v => ?_)
    simp [ProductsFromTransfers.tn, ten, tw, hχ, Multiset.bind_singleton]
  · refine (rq F _ fl).1 (F.induce K α _ a ((d.evP _ (im K α α (tm α a)).2.2).mono fun p hp w hw => ⟨fun h0 => by simpa using hp w hw 0 h0, fun T hT x => ?_⟩))
    have : {v : Pl K | v.under (𝓞 ℚ) = w} = T := Set.ext fun v => ((hT v).trans (d.mem p w hw v)).symm
    rw [inductionToRat, WhittakerExponentBound.ind, this, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, ← (d.deg v).1]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => prod_nthRoots ?_ z x)
    rw [primeDegreeK, ArithmeticFunction.cardFactors_pos_iff_one_lt]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  · refine F.restrict K _ γ ((rq F _ fl).2 h) (.of_forall fun p w hw v hv => ?_)
    rw [res, (d.mem p w hw v).1 hv, (d.deg v).1]

end GeneralLinearForms.LanglandsGroupStatements
