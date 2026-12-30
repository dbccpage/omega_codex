import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.Link
namespace GeneralLinearForms.MainStatements₂
namespace Var
variable {K : Type} [Field K] [NumberField K]

theorem smooth (X : Variety K) : GaussianCohomology.Weil.SmoothEquations (MvPolynomial.map (algebraMap (𝓞 K) K) '' X.S) X.c :=
  ⟨by rintro _ ⟨f, h, rfl⟩; exact (X.homogeneous f h).imp fun _ e => e.map _, X.jacobian⟩

theorem sqrt_ne (v : Pl K) : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have : 0 < q v := by unfold q; positivity
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 this).ne'

theorem core (s : IsobaricSumProperties K) (l : Local.LocalRootRules K) (X : Variety K)
    (hodge : ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K X.d X.S v (α v)) → ∀ j ≤ 2 * X.d,
      let a : SatakeSystemBackground.Sys K := fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))
      (∃ Y : RealIsobaricSum K, Y.Unitary ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)) ∧ ∀ τ, Y.rank = GeneralLinearForms.DeRham.betti (coneAt X.S τ) j ∧ Y.HasIsobaricInfinitesimalCharacter τ (GeneralLinearForms.DeRham.exponents (coneAt X.S τ) j)) ∧
        ∀ l, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a l → ∀ τ, l τ = GeneralLinearForms.DeRham.exponents (coneAt X.S τ) j) : ∃ P, X.IsAutomorphic P := by
  obtain ⟨_, _, _, _, -, h⟩ := varietiesAreParameters
  obtain ⟨α, c⟩ := (h K _ _ _ (smooth X)).1
  let a (j : ℕ) : SatakeSystemBackground.Sys K := fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))
  have e (j) (hj : j ≤ 2 * X.d) : (ofRoots (a j)).roots =ᶠ[cofinite] a j :=
    let ⟨⟨Y, u, y, _⟩, _⟩ := hodge α c j hj; s.ex _ (l.sat Y _ ⟨u, y⟩).1
  refine ⟨fun j => ofRoots (a j), ?_, fun j hj => ?_, fun j hj τ => ?_, fun j hj τ => ?_⟩
  · filter_upwards [c, (eventually_all_finset (Finset.range (2 * X.d + 1))).2 fun j hj => e j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] with v c e F _ _ φ m k n
    refine (c.2 F φ m k n).trans (Finset.sum_congr rfl fun j hj => ?_)
    rw [e j hj, mul_assoc, powerSum, ← Multiset.sum_map_mul_left (a := _ ^ (j * m)), Multiset.map_map]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun z _ => ?_))
    have := sqrt_ne v
    simp only [Function.comp, q] at this ⊢
    push_cast
    rw [div_pow, ← pow_mul, mul_div_cancel₀ _ (pow_ne_zero _ this)]
  · filter_upwards [(varietiesAreAlgebraic K _ _ _ (smooth X) α c j hj).1, e j hj] with v ⟨f, hf⟩ e
    refine ⟨f, hf.trans ?_⟩
    rw [e]
    simp only [FiniteCoverTheory.Statement.polynomial, monic, a, Multiset.map_map]
    rfl
  · obtain ⟨⟨Y, u, y, r⟩, -⟩ := hodge α c j hj
    obtain ⟨⟨d, d', -⟩, -⟩ := varietiesBetti K _ _ _ (smooth X) α c j hj τ
    have := ((s.max _ Y _ ⟨u, y⟩ (e j hj)).2.1.symm.trans (r τ).1)
    cases j <;> exact ⟨d, d', this⟩
  · obtain ⟨Y, y, i⟩ := (s.has (ofRoots (a j))).2.2
    have := (hodge α c j hj).2 _ ⟨Y, (y.and (e j hj)).mono fun v h => show Y.HasIsobaricSatakeParameters v (a j v) from h.2 ▸ h.1, i⟩ τ
    cases j <;> exact this

end Var
theorem s_variety : St_variety := fun S F _ _ X =>
  Var.core (S.sum F) ((MainTheorems₃.analytic S.t).systems F) X (joinVarietiesHodge S.t F _ _ _ (Var.smooth X))
end GeneralLinearForms.MainStatements₂
