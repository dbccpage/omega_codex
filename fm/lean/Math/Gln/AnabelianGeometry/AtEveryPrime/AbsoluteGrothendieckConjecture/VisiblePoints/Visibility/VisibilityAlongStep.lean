import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.VisibilityAlongStep
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.Congruences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.DiagonalEntry


namespace AbsoluteGrothendieck.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step AbsoluteGrothendieck.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {s : StepAtEveryPrime z z'}
  {XX : Finset z.G.CC} {μ C la : ℝ}

theorem visibility_along_step_one_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hK : CommutingEndomorphismKillsPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) (hX : z.Reps XX) (hμ : 0 < μ)
    (hN : s.Fine μ C) (hF' : M'.IsFull) (hLN : z'.Level) {Γ : Subgroup (X.F × RingAut z'.G.CC)}
    {mp : Γ →* Equiv.Perm z'.G.CC} {q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)} (hP : IsPairGroupAction₂AtEveryPrime s Γ mp q)
    (g1 : ∀ x ∈ XX, (∃ j, ‖z.c j‖ * μ < ‖z.E x j j‖ ∧ C * μ < la * ‖z.E x j j‖) ∧
      ∃ i j, ∀ w ∈ Finset.Icc 1 M'.R, 1 * μ < ‖(w : z.G.CC)‖ * ‖z.eta x i j‖)
    (hB' : ∀ (X : CtxAtEveryPrime p) (M M1 : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M1)
      (s : StepAtEveryPrime z z') (x' : z'.G.CC) (j0 : Fin (M.d + 1)), M1.R ≤ M'.R → M1.IsFull → z'.Level → z'.Cl x' →
      z'.E x' (s.ι j0) (s.ι j0) ≠ 0 →
      (∀ l, l ∉ Set.range s.ι → ‖z'.E x' l (s.ι j0)‖ ≤ la * ‖z'.E x' (s.ι j0) (s.ι j0)‖) →
      ∀ γ : RingAut z'.G.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (s.φ a) = s.φ a) →
      (∀ j, γ (z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) =
        z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) →
      ∀ i, γ (z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) = z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0))
    (hk0 : ∀ x1 ∈ XX, ∀ x2 ∈ XX, z.eta x1 ≠ z.eta x2 →
      ∃ δ δ1 δ2 : z.G.De, Eqv z.β x1 (δ.1 x1) ∧ Eqv z.β x2 (δ.1 x2) ∧ Eqv z.β x1 (δ1.1 x1) ∧ Eqv z.β x1 (δ2.1 x1) ∧
      ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V,
      Cong s.k (M.ab g1) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) →
      Cong s.k (M.ab g2) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2)) →
      Cong s.k (M.ab v) ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) →
      M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹)) :
    ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), z'.Cl x1' →
      z'.Cl x2' → z'.HasBlockPointAt x1' y → z'.HasBlockPointAt x2' y → s.Par x1' x1 → s.Par x2' x2 → z.eta x1 = z.eta x2 := by
  have hm := (hC X M z).2.2.2.2.2.2.1
  rintro y x1' x2' x1 x2 c1 c2 a1 a2 ⟨κ1, n1, e1⟩ ⟨κ2, n2, e2⟩
  obtain ⟨X1, m1, f1⟩ := hX.2.2 κ1 n1.1
  obtain ⟨X2, m2, f2⟩ := hX.2.2 κ2 n2.1
  rw [((hm κ1).2.2.2.1 x1 e1).2, ((hm κ2).2.2.2.1 x2 e2).2, ((hm X1).2.2.2.1 κ1 f1).2,
    ((hm X2).2.2.2.1 κ2 f2).2]
  by_contra hne
  obtain ⟨δ, δ1, δ2, d1, d2, d3, d4, d5⟩ := hk0 X1 m1 X2 m2 hne
  obtain ⟨⟨j, b1, b2⟩, -⟩ := g1 X1 m1
  obtain ⟨-, i', j', b3⟩ := g1 X2 m2
  obtain ⟨u1, -, u3⟩ := hN.2.2.2.2.2 x1' X1 c1 ⟨κ1, n1, et_symm_atEveryPrime z f1⟩
  obtain ⟨u4, -, -⟩ := hN.2.2.2.2.2 x2' X2 c2 ⟨κ2, n2, et_symm_atEveryPrime z f2⟩
  have e0 := vc_near_atEveryPrime s hμ.le j (fun i => u1 i j) b1
  have ho : z'.E x1' (s.ι j) (s.ι j) ≠ 0 := norm_pos_iff.mp
    (e0 ▸ lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hμ.le) b1)
  refine visibility_congruences_core_atEveryPrime hC hK hO hP c1 c2 a1 a2 n1.1 n2.1 ⟨κ1, 0, n1, by simp [et_zero_atEveryPrime]⟩ ⟨κ2, 0, n2, by simp [et_zero_atEveryPrime]⟩
    (j0 := j) ho ?_ (hB' X M M' z z' s x1' j le_rfl hF' hLN c1 ho fun l hl => ?_)
    (vc_P_atEveryPrime hC f1 d1).1 (vc_P_atEveryPrime hC f2 d2).1 (vc_P_atEveryPrime hC f1 d3).1 (vc_P_atEveryPrime hC f1 d4).1 ?_
  · by_contra hn
    push Not at hn
    have h2 := u4 i' j'
    have h3 := b3 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_trans one_le_two ((hEx.2.2.2 X).2.2 M').1⟩)
    simp only [StepAtEveryPrime.πC, hn, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg, s.φ_norm] at h2
    simp only [Nat.cast_one, norm_one, one_mul] at h3
    exact absurd h3 (not_lt.mpr h2)
  · refine le_trans (vc_frm_le z'.G _ _ hμ.le ((norm_nonneg _).trans (u3 ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)⟩ 0))
      (hN.2.2.1 l hl) fun i => u3 i _) ?_
    rw [e0, mul_comm]
    exact b2.le
  · rw [(vc_P_atEveryPrime hC f1 d1).2, (vc_P_atEveryPrime hC f2 d2).2, (vc_P_atEveryPrime hC f1 d3).2, (vc_P_atEveryPrime hC f1 d4).2]
    exact d5

theorem visible_along_step_of_eta_eq_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) (hX : z.Reps XX) (hμ : 0 < μ) (hN : s.Fine μ C)
    (g1 : ∀ x ∈ XX, (∃ j, ‖z.c j‖ * μ < ‖z.E x j j‖ ∧ C * μ < la * ‖z.E x j j‖) ∧
      ∃ i j, ∀ w ∈ Finset.Icc 1 M'.R, 1 * μ < ‖(w : z.G.CC)‖ * ‖z.eta x i j‖)
    (part1 : ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), z'.Cl x1' →
      z'.Cl x2' → z'.HasBlockPointAt x1' y → z'.HasBlockPointAt x2' y → s.Par x1' x1 → s.Par x2' x2 → z.eta x1 = z.eta x2) :
    ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC), z'.Cl x' → z'.HasBlockPointAt x' y → z'.IsVisible₂ y := by
  classical
  refine fun y x' c1 a1 => ⟨fun hy => a1.1 (funext fun i => funext fun k => ?_), ?_⟩
  · obtain ⟨l, e⟩ := a1.2 k
    exact congrFun ((hO X M' z').1 (fun i => z'.eta x' i k) (fun j => (e j).trans (by simp [hy]))
      fun c hc => ((hC X M' z').2.2.2.2.2.2.2.2 x' c1).2.2.1 c hc k) i
  obtain ⟨-, -, -, ⟨XX', hX'⟩, hs, -, hm', -⟩ := hC X M' z'
  refine ⟨XX', hX', fun h0 => ?_⟩
  obtain ⟨κ, n1, -⟩ := hN.2.2.2.1 x' c1
  obtain ⟨X1, m1, f1⟩ := hX.2.2 κ n1.1
  obtain ⟨-, i, j, b3⟩ := g1 X1 m1
  set S := XX'.filter fun x => z'.HasBlockPointAt x y with hSS
  have hw : ∑ x ∈ S, z'.m x ∈ Finset.Icc 1 M'.R := by
    obtain ⟨x0, hx0, e⟩ := hX'.2.2 x' c1
    have : z'.HasBlockPointAt x0 y := by
      have e' := ((hm' x0).2.2.2.1 x' e).2
      unfold PtAtEveryPrime.HasBlockPointAt PtAtEveryPrime.E at a1 ⊢
      rwa [← e']
    refine Finset.mem_Icc.mpr ⟨le_trans (hX'.1 x0 hx0) (Finset.single_le_sum (f := z'.m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hx0, this⟩)), ?_⟩
    rw [← hs XX' hX']
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  have h2 : ∑ x ∈ S, (z'.m x : z'.G.CC) * s.πC (fun i' => z'.eta x i' (s.ι j)) i = 0 := by
    simp only [StepAtEveryPrime.πC, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i' _ => ?_
    have := congrFun (congrFun h0 i') (s.ι j)
    simp only [PtAtEveryPrime.etaAt, Pi.zero_apply] at this
    simp only [mul_left_comm (z'.m _ : z'.G.CC), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ this
  have h3 : ‖((∑ x ∈ S, z'.m x : ℕ) : z'.G.CC) * s.φ (z.eta X1 i j)‖ ≤ μ := by
    rw [← norm_neg, ← zero_add (-_), ← h2, Nat.cast_sum, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ.le fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨κ', n2, -⟩ := hN.2.2.2.1 x (hX'.1 x hx1)
    rw [← mul_sub, norm_mul, ← part1 y x x' κ' X1 (hX'.1 x hx1) c1 hx2 a1 ⟨κ', n2, et_refl_atEveryPrime z _⟩
      ⟨κ, n1, et_symm_atEveryPrime z f1⟩]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      ((hN.2.2.2.2.2 x κ' (hX'.1 x hx1) ⟨κ', n2, et_refl_atEveryPrime z _⟩).1 i j)
  rw [← map_natCast s.φ, ← map_mul, s.φ_norm, norm_mul] at h3
  exact absurd (b3 _ hw) (by rw [one_mul]; exact not_lt.mpr h3)

end

end AbsoluteGrothendieck.W80.V
