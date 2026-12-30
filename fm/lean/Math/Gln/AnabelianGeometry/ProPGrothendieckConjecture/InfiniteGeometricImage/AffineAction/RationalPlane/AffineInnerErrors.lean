import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalLineStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part06

noncomputable section
namespace ProPGrothendieck.SO.A
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P Filter Topology
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical Pointwise
theorem natDegree_coeff_linear_form_eq_zero {p : ℕ} [Fact p.Prime] (s : ℂ_[p] × Polynomial ℂ_[p]) (n j i : ℕ) : ((coeff (j + 1) (if n = 1 then lf s else 0 : PolynomialPowerSeries (Polynomial ℂ_[p]))).coeff i).natDegree = 0 := by
  split_ifs
  · have : coeff (j + 1) (lf s) = coeff (j + 1) (C (Polynomial.C (Polynomial.monomial 1 s.1)) + X * C (s.2.map Polynomial.C) : PolynomialPowerSeries (Polynomial ℂ_[p])) := rfl
    rw [this]
    rcases j with _ | j <;> simp [coeff_X, coeff_C, coeff_succ_X_mul]
  · simp
theorem innerErrorsAffine_of_nodalCurveReduction (hl : LogarithmsOnPolynomialFunctions) (ev : CocyclesFromFoxValues) : InnerErrorsAffine := by
  rintro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn le m w
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  have ub := ub_of_uv pp u
  replace ev := fun t ht => ev p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  have M (t) (ht : t ∈ FiniteOrderCharacters₂ p U) : ∃ F : U →* _, PlaneCharacter x A t = F ∧ Continuous F := (ev t ht).1.elim fun e o => ⟨e.toMonoidHom.comp χ, (funext o.1).symm, (continuous_iff_continuous_cf.2 o.2.1).comp u.2.2.1⟩
  choose! v hv using fun k (o : k ∈ U.map MulAut.conj) => show ∃ v : U, MulAut.conj v.1 = k from o.elim fun y q => ⟨⟨y, q.1⟩, q.2⟩
  obtain ⟨N, dN⟩ := pn.2.2.2.2.1
  have : FiniteDimensional ℂ_[p] (LinearMap.range (Finsupp.linearCombination ℂ_[p] fun k => (x (v k), A (v k)))) := Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.id.prodMap (Polynomial.degreeLT ℂ_[p] (N + 1)).subtype)) (by
    rw [Finsupp.range_linearCombination, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨(_, ⟨_, Polynomial.mem_degreeLT.2 ((Polynomial.degree_le_of_natDegree_le (dN (v k))).trans_lt (Nat.cast_lt.2 N.lt_succ_self))⟩), rfl⟩)
  obtain ⟨s, hs⟩ := in_z (Finsupp.linearCombination ℂ_[p] fun k => (x (v k), A (v k))) w
  refine ⟨fun n => if n = 1 then lf s else 0, fun n j i => natDegree_coeff_linear_form_eq_zero s n j i, fun t ht n _ q => ⟨fun i l j o => by rw [q]; beta_reduce; split_ifs; exacts [by rw [cf_linearForm, if_neg (by omega), if_neg (by omega)], by simp], fun c o c' ac => ?_⟩⟩
  obtain ⟨-, -, e4, e5⟩ := ev t ht
  obtain ⟨F, e, cF⟩ := M t ht
  have td := tendsto_planeCharacter_pow_linearForm (t := t) pn.1 fun n => (pn.2.2.2.2.2 n _ rfl).1
  have n1 : ⇑F - 1 ≠ 0 := fun o => pn.2.1 (funext fun y => (em (y ∈ U)).elim (fun w => by
    have := cf_planeCharacter x A t ⟨y, w⟩ 1 0 0
    rw [e, sub_eq_zero.1 o] at this
    simpa [cf, coeff_one, ((Group.isUnit _).map t).ne_zero] using this.symm) (pn.1.2.1 y))
  obtain ⟨j, oj⟩ := ub.2.2.1 t.ker (IsLocallyConstant.isOpen_fiber ht 1) inferInstance
  replace td := fun u => td u ((eventually_ge_atTop j).mono fun n l => by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, map_pow, ← oj, show t _ = 1 from t.ker.pow_index_mem _, one_pow])
  have cz : c ∈ PlaneCocycles (PlaneCharacter x A t) := (Submodule.span_le.2 fun c o => o.1 : WordKilledCocycles _ _ _ ≤ PlaneCocycles _) o
  have lo := (lo_lw_and_lo_ad (α := α) (β := β) H op su m).2
  have ax := lo.ax (e4 c cz).2 ac
  have ea : ∀ k ∈ κ.range, ∃ c', ActsOnCoefficients (lg k) c c' := fun k w => by
    choose R _ _ R3 using e5 k w
    exact ⟨_, fun i n j y => (R3 y c cz i n j).symm⟩
  rw [q]
  rw [e] at td cz o ⊢
  exact in_co H ((Subgroup.map_le_range ..).trans le) n1 td hv lo hs cz o ax ea
end ProPGrothendieck.SO.A
