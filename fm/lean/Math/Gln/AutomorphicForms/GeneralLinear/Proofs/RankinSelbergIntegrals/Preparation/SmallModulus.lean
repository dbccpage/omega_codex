import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPreparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem lev_mono {k : Type} [Field k] [NumberField k] {n : ℕ} {M M' : (Ad k)ˣ} {φ : G k n → ℂ}
    (h : Lev Set.univ M' φ) (hle : ∀ w, ‖pv w M.val‖ ≤ ‖pv w M'.val‖) : Lev Set.univ M φ := by
  intro y g hy
  exact h y g ⟨hy.1, hy.2.1, fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (hle v)⟩⟩

theorem pos_unit {k : Type} [Field k] [NumberField k] (w : Pl k) (M : (Ad k)ˣ) : 0 < ‖pv w M.val‖ := by
  apply norm_pos_iff.2
  intro h0
  have := congrArg (pv w) M.val_inv
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem small {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']
    (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hqk : ∀ v : Pl k, 2 ≤ q v) (hq : ∀ w : Pl k', 2 ≤ q w) (hu : ∀ v : Pl k, ∃ ϖ, Unif v ϖ)
    (X : Ext k k') (S : Finset (Pl k)) (S' : Finset (Pl k')) (hov : Over S S') (M' : (Ad k')ˣ)
    (hM' : IsModulus₂ (S' : Set (Pl k')) M') :
    ∃ M : (Ad k)ˣ, IsModulus₂ (S : Set (Pl k)) M ∧ ∀ w, ‖pv w (X.ι M.val)‖ ≤ ‖pv w M'.val‖ := by
  choose ϖ hϖ using hu
  have hN : ∀ w : Pl k', ∃ N : ℕ, ((2:ℝ) ^ N)⁻¹ ≤ ‖pv w M'.val‖ := by
    intro w
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_unit w M') (by norm_num : (1/2:ℝ) < 1)
    exact ⟨N, by rw [← inv_pow, ← one_div]; exact hN.le⟩
  choose Nw hNw using hN
  let N := ∑ w ∈ S', Nw w
  let f : ∀ v : Pl k, v.adicCompletion k := fun v => if v ∈ S then (ϖ v).val ^ N else 1
  let f' : ∀ v : Pl k, v.adicCompletion k := fun v => if v ∈ S then (ϖ v)⁻¹.val ^ N else 1
  have hcof : ∀ F : ∀ v : Pl k, v.adicCompletion k, (∀ v ∉ S, F v = 1) → ∀ᶠ v in cofinite, ‖F v‖ ≤ 1 := by
    intro F hF
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun v hv => ?_)
    by_contra h
    simp [hF v h] at hv
  obtain ⟨x, hx1, hx2⟩ := hb.ex 1 f (hcof f fun v hv => by simp [f, hv])
  obtain ⟨y, hy1, hy2⟩ := hb.ex 1 f' (hcof f' fun v hv => by simp [f', hv])
  have hxy : x * y = 1 := by
    refine hb.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun v => ?_
    rw [map_mul, hx2, hy2, map_one]
    by_cases hv : v ∈ S
    · simp only [f, f', hv, if_true]
      rw [← mul_pow, Units.mul_inv, one_pow]
    · simp [f, f', hv]
  let M : (Ad k)ˣ := ⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩
  have hϖn : ∀ v, ‖(ϖ v).val‖ = (q v)⁻¹ := by
    intro v
    have := ((hb.nrm v (ϖ v).val).2.1 1).1 (hϖ v)
    rw [this, _root_.zpow_neg_one]
  have hq1 : ∀ v : Pl k, 1 ≤ q v := fun v => by linarith [hqk v]
  refine ⟨M, ⟨hx1, fun v => ?_, fun v hv => ?_⟩, fun w => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [hx2]
    by_cases hv : v ∈ S
    · simp only [f, hv, if_true, norm_pow, hϖn]
      exact pow_le_one₀ (inv_nonneg.2 (by linarith [hq1 v])) (inv_le_one_of_one_le₀ (hq1 v))
    · simp [f, hv]
  · show ‖pv v x‖ = 1
    rw [hx2]
    simp [f, show v ∉ S from hv]
  · show ‖pv w (X.ι x)‖ ≤ ‖pv w M'.val‖
    rw [X.fin w (w.under (𝓞 k)) rfl, hx2]
    by_cases hv : w.under (𝓞 k) ∈ S
    · have hw : w ∈ S' := (hov w).2 hv
      obtain ⟨e, he⟩ : ∃ e, ∀ z, Valued.v (X.loc w (w.under (𝓞 k)) rfl z) = Valued.v z ^ e :=
        ⟨_, X.val w (w.under (𝓞 k)) rfl⟩
      have he0 : e ≠ 0 := by
        intro h0
        have := he 0
        rw [h0, pow_zero, map_zero, map_zero] at this
        exact zero_ne_one this
      have hv1 : Valued.v (X.loc w (w.under (𝓞 k)) rfl (f (w.under (𝓞 k)))) = WithZero.exp (-((N * e : ℕ) : ℤ)) := by
        simp only [f, hv, if_true]
        rw [he, map_pow, hϖ, ← pow_mul, ← WithZero.exp_nsmul]
        congr 1
        simp
      rw [((hb'.nrm w _).2.1 _).1 hv1, _root_.zpow_neg, zpow_natCast]
      refine le_trans ?_ (hNw w)
      have h2 := hq w
      apply inv_anti₀ (by positivity)
      calc (2:ℝ) ^ Nw w ≤ 2 ^ (N * e) :=
            pow_le_pow_right₀ (by norm_num) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw).trans
              (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero he0)))
        _ ≤ q w ^ (N * e) := pow_le_pow_left₀ (by norm_num) h2 _
    · have hw : w ∉ (S' : Set (Pl k')) := fun h => hv ((hov w).1 h)
      rw [hM'.2.2 w hw]
      simp [f, hv]
