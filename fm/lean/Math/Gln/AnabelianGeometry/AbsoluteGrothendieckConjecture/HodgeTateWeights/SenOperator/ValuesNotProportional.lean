import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.HomomorphismExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator

open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : R.Ctx p} (M : CurveHodgeTateWeights.WeightOneQuotientModule X)

theorem additive_eq_zero_of_basis_classes (L : padicRationalSpace p (M.d + 1 + 0) →+ ℂ_[p]) (hL : Continuous L)
    (h0 : ∀ r, L (toV p (M.δ r)) = 0) (x : padicRationalSpace p (M.d + 1 + 0)) : L x = 0 := by
  have hab : Continuous fun v : M.V => M.ab v :=
    continuous_pi fun i => (M.pair.2.2.1 i).1.domRestrict
  have htoV : Continuous fun a : Fin (M.d + 1 + 0) → ℤ_[p] => toV p a :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hφ : isContinuousHomToCp p M.V fun v : M.V => L (toV p (M.ab v)) := by
    refine ⟨hL.comp (htoV.comp hab), fun u v => ?_⟩
    rw [← map_add]
    show L (toV p (M.ab ((u : X.F) * v))) = L (toV p (M.ab u) + toV p (M.ab v))
    congr 1
    funext i
    show ((M.ab ((u : X.F) * v) i : ℤ_[p]) : ℚ_[p]) = (M.ab u i : ℚ_[p]) + (M.ab v i : ℚ_[p])
    have e := (M.pair.2.2.1 i).2 u u.2 v v.2
    simp only at e
    rw [e, PadicInt.coe_add]
  have h1 : ∀ v : M.V, L (toV p (M.ab v)) = 0 := by
    intro v
    rw [CleanQuotientHodgeTate.cl_expand p X.proP M.V_open M.free _ hφ v]
    exact Finset.sum_eq_zero fun r _ => by rw [show L (toV p (M.ab (M.b r))) = 0 from h0 r, zero_mul]
  have h2 : ∀ a, L (toV p a) = 0 := fun a => by
    obtain ⟨v, hv, rfl⟩ := M.pair.2.2.2.1 a
    exact h1 ⟨v, hv⟩
  have ht : Tendsto (fun n : ℕ => ((p : ℚ_[p]) ^ n) • x) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul_const x
    rwa [zero_smul] at this
  obtain ⟨n, hn⟩ := (ht.eventually (Metric.closedBall_mem_nhds (0 : padicRationalSpace p (M.d + 1 + 0)) one_pos)).exists
  rw [dist_zero_right] at hn
  have hi : ∀ i, ‖((p : ℚ_[p]) ^ n • x) i‖ ≤ 1 := fun i => (norm_le_pi_norm _ i).trans hn
  have e : toV p (fun i => (⟨((p : ℚ_[p]) ^ n • x) i, hi i⟩ : ℤ_[p])) = (p : ℚ_[p]) ^ n • x := rfl
  have h3 := h2 (fun i => (⟨((p : ℚ_[p]) ^ n • x) i, hi i⟩ : ℤ_[p]))
  rw [e, show (p : ℚ_[p]) ^ n • x = (p ^ n : ℕ) • x by rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow],
    map_nsmul, nsmul_eq_mul] at h3
  have hp0 : ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (mul_eq_zero.1 h3).resolve_left hp0

theorem values_not_proportional (G : GaussField₂ p (M.d + 1)) (hd : 1 ≤ M.d) (i0 : Fin M.R) (μ : Fin M.R → ℂ_[p])
    (hb : M.β G (M.δ i0) ≠ 0) (hμ : ∀ i, M.β G (M.δ i) = G.io (μ i) * M.β G (M.δ i0)) : False := by
  have hHT := M.bare.1
  have hcs : ∀ i j, M.c j (toV p (M.δ i)) = μ i * M.c j (toV p (M.δ i0)) := by
    intro i j
    have h := hμ i
    simp only [WeightOneQuotientModule.β, beta] at h
    have h2 : ∑ l, G.θ l * G.io (M.c l (toV p (M.δ i)) - μ i * M.c l (toV p (M.δ i0))) = 0 := by
      simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [h, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun l _ => by ring
    have := AbsoluteGrothendieck.W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun l => M.c l (toV p (M.δ i)) - μ i * M.c l (toV p (M.δ i0))) j
    rw [h2, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hz : ∀ j, M.c j (toV p (M.δ i0)) = 0 := by
    intro j
    have : Nontrivial (Fin (M.d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    obtain ⟨j', hj'⟩ := exists_ne j
    set x := M.c j' (toV p (M.δ i0))
    set y := M.c j (toV p (M.δ i0))
    let L : padicRationalSpace p (M.d + 1 + 0) →+ ℂ_[p] :=
      AddMonoidHom.mk' (fun a => x * M.c j a - y * M.c j' a) (fun a b => by simp only [map_add]; ring)
    have hLc : Continuous L := (continuous_const.mul (hHT.2.2.1 j)).sub (continuous_const.mul (hHT.2.2.1 j'))
    have h0 : ∀ r, L (toV p (M.δ r)) = 0 := fun r => by
      show x * _ - y * _ = 0
      rw [hcs r j, hcs r j']
      ring
    have hv := additive_eq_zero_of_basis_classes M L hLc h0
    have hind := hHT.2.2.2.2.2.2.2 (Pi.single j x - Pi.single j' y) Fin.elim0 (fun a => by
      have := hv a
      simp only [L, AddMonoidHom.mk'_apply] at this
      simpa [Pi.single_apply, sub_mul, Finset.sum_sub_distrib] using this)
    have := congrFun hind.1 j'
    simpa [Pi.single_apply, hj'] using this
  apply hb
  simp only [WeightOneQuotientModule.β, beta, hz, map_zero, mul_zero, Finset.sum_const_zero]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveSenOperator
