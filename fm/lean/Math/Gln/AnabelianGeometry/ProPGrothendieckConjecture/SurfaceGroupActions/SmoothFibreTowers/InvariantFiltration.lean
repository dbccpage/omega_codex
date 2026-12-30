import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Pointwise
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.CompactGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
theorem fil_alg {K R : Type} [Field K] [CharZero K] [Ring R] [Algebra K R] {A N : R} {b : K} (h : A * N = N * A + N) (k : (A + b • N) * (A + b • N) = -(A + b • N)) :
    A * N = 0 ∧ N * A = -N ∧ N * (A + b • N) = -N ∧ -A * -A = -A := by
  obtain ⟨S, rfl⟩ : ∃ S, A = S - b • N := ⟨A + b • N, by simp⟩
  rw [sub_add_cancel] at k ⊢
  have h1 : S * N = N * S + N := by
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sub_add_eq_add_sub, sub_left_inj] at h; exact h
  have h2 : S * N = 0 := by
    have : (2 : K) • (S * N) = 0 := by
      have e : S * S * N = S * N * S + S * N := by rw [mul_assoc, h1, mul_add, ← h1, mul_assoc]
      rw [k, h1, add_mul, mul_assoc, k, ← h1] at e
      rw [two_smul, ← neg_eq_iff_add_eq_zero, ← neg_mul, e]; noncomm_ring
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h3 : N * S = -N := eq_neg_of_add_eq_zero_left (h1.symm.trans h2)
  have h4 : N * N = 0 := by rw [← neg_eq_zero, ← neg_mul, ← h3, mul_assoc, h2, mul_zero]
  refine ⟨?_, ?_, h3, ?_⟩ <;> simp only [neg_mul_neg, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h2, h3, h4, k, smul_zero, sub_zero, smul_neg]
  abel
theorem fil_exp (ex : SenTheoryCharts.PadicExponential) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {E E' : Type} [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [NormedRing E'] (o : ‖(1 : E)‖ ≤ 1)
    (ψ : E →+* E') (c : Continuous ψ) {Θ θ : E} {a : ℚ_[p]} (h : ψ (Θ * θ) = 0) (l : ‖a • θ‖ ≤ (p : ℝ)⁻¹) : ψ (Θ * NormedSpace.exp (a • θ)) = ψ Θ := by
  have := (((ex p E hp o).1 _ _ l l).1.mul_left Θ).map ψ c
  refine this.unique ?_
  convert hasSum_single 0 fun n z => ?_
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero z
    simp only [Function.comp]
    rw [pow_succ', smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← mul_assoc, map_mul, h, zero_mul]
theorem fil_inv {E : Type} [NormedRing E] [IsUltrametricDist E] (o : ‖(1 : E)‖ ≤ 1) (d : Eˣ) (h : ‖d.1 - 1‖ < 1) : ‖d⁻¹.1‖ ≤ 1 := by
  by_contra k
  have := IsUltrametricDist.norm_add_le_max 1 (-(d⁻¹.1 * (d.1 - 1)))
  rw [norm_neg, show 1 + -(d⁻¹.1 * (d.1 - 1)) = d⁻¹.1 by simp [mul_sub]] at this
  rcases le_max_iff.1 this with l | l
  · exact k (l.trans o)
  · have := norm_mul_le d⁻¹.1 (d.1 - 1)
    nlinarith [not_le.1 k]
theorem j_fil : SenTheoryCharts.PadicExponential → SenTheoryCharts.LA → SenTheoryCharts.PlaceValuesAndConjugacy → SenTheoryCharts.KummerTowerGroup → SenTheoryCharts.CompletedChartRingExists → SenTheoryCharts.KummerCocyclesCoboundary → SenTheoryCharts.ChartBasisAndOperators → FIL := by
  intro ex la ev ku mo be ch p _ X hp c n S ρ hρ hU sq
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, c', -, -, hY, hY0, -, h⟩ := ch p X hp c n S ρ ∅ (p : ℝ)⁻¹ hρ hU Set.finite_empty (Set.empty_subset _) (by positivity)
  obtain ⟨M⟩ := mo p X hp c'
  obtain ⟨k, T, sT, fT, -, ok, -, h⟩ := (h M).exists
  let i := c'.G.subtype.comp ((X.PointwiseFixingSubgroup T).subgroupOf c'.G).subtype
  have ts := ok.top M cp_holds₂ i fun _ => rfl
  obtain ⟨d, θ, Θ, ⟨f1, f2, -, f4⟩, hb⟩ := h _ i rfl fun _ => rfl
  have f2 := f2 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have o := SenTheoryCharts.Mx.one_le (n := Fin n) ts.one
  have ap : ∀ (a : M.A) (φ : X.ValuationRings → ℂ_[p]), (∀ V m, φ V = M.e ⟨V, m⟩ a) → ∀ η > 0, ∃ f, c.IsApproximatedBy₂ φ η f := fun a φ h η hη => by
    obtain ⟨f, hf, l⟩ := exists_mem_Rb_norm_sub_j_le M a hη
    refine ⟨f, hf.2.imp fun _ h V hV => h V (hY ▸ hV), fun V hV => ?_⟩
    have := (norm_e_le_norm M ⟨V, hY ▸ Y0_subset_Y hV⟩ _).trans l
    rwa [map_sub, M.ej f hf, ← h] at this
  have al : ∀ V (m : V ∈ c'.Y), V ∈ c.Y0 → ∃ b : ℂ_[p], ∀ A N, A = (M.e ⟨V, m⟩).mapMatrix (d.1 * Θ * d⁻¹.1) → N = (M.e ⟨V, m⟩).mapMatrix (d.1 * θ * d⁻¹.1) →
      X.IsSenOperatorAt ρ V (A + b • N) ∧ A * N = 0 ∧ N * A = -N ∧ N * (A + b • N) = -N ∧ -A * -A = -A := fun V m hV => by
    obtain ⟨β, hβ⟩ := be p X hp c' V (hY0 ▸ hV)
    refine ⟨-β, ?_⟩
    rintro _ _ rfl rfl
    have := senOperator_at_place ex la hp M fT ts m (M.e ⟨V, m⟩).mapMatrix (fun _ _ _ => rfl) d θ Θ _ (fun t => Matrix.ext fun a b => M.ek _ _) f1 f2 f4 (fun a b => (hb a b).2) hβ
    refine ⟨this, fil_alg ?_ (sq V hV _ this)⟩
    rw [← map_mul, ← map_mul, ← map_add]; congr 1
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc Θ, f2]; noncomm_ring
  refine ⟨insert (c'.τ 0) T, fun V => if h : V ∈ c'.Y then Units.map (M.e ⟨V, h⟩).mapMatrix.toMonoidHom d else 1,
    fun V => if h : V ∈ c'.Y then -(M.e ⟨V, h⟩).mapMatrix (d.1 * Θ * d⁻¹.1) else 0, fT.insert _, fun a b η h => ?_, fun V hV => ?_⟩
  · obtain ⟨f, hf⟩ := ap (d.1 a b) (fun V => (if h : V ∈ c'.Y then Units.map (M.e ⟨V, h⟩).mapMatrix.toMonoidHom d else 1).1 a b) (fun V m => by rw [dif_pos m]; rfl) η h
    obtain ⟨g, hg⟩ := ap (-(d.1 * Θ * d⁻¹.1) a b) (fun V => (if h : V ∈ c'.Y then -(M.e ⟨V, h⟩).mapMatrix (d.1 * Θ * d⁻¹.1) else 0) a b) (fun V m => by rw [dif_pos m, map_neg]; rfl) η h
    exact ⟨f, g, hf, hg⟩
  have m : V ∈ c'.Y := hY ▸ Y0_subset_Y hV
  obtain ⟨β, h⟩ := al V m hV
  obtain ⟨h0, -, h2, h3, h4⟩ := h _ _ rfl rfl
  simp only [dif_pos m]
  refine ⟨fun a b => (norm_e_le_norm M _ _).trans ((SenTheoryCharts.Mx.ent (A := M.A) d⁻¹.1 a b).trans (fil_inv o d (((SenTheoryCharts.Mx.le_iff _ (by positivity)).2 fun a b => (hb a b).1).trans_lt (inv_lt_one_of_one_lt₀ p1)))),
    h4, ⟨_, h0, fun v => ⟨fun e => ?_, fun e => ?_⟩⟩, fun s hs => ?_⟩
  · have := congrArg (· *ᵥ v) h3
    simp only [← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero, Matrix.neg_mulVec, zero_eq_neg] at this
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec, this, smul_zero, add_zero, ← neg_eq_zero, ← Matrix.neg_mulVec] at e
  · rw [Matrix.neg_mulVec, neg_eq_zero] at e
    have := congrArg (· *ᵥ v) h2
    simp only [← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero, Matrix.neg_mulVec, zero_eq_neg] at this
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, this, smul_zero, add_zero, e]
  let t : (X.PointwiseFixingSubgroup T).subgroupOf c'.G := ⟨⟨s, mem_chartGroup_iff_fixes_coord.2 (mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inl rfl)))⟩, Fx_le_Fx_of_subset ((Set.subset_insert _ _).trans Set.subset_union_left) hs⟩
  have cs : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := Fx_le_Fx_of_subset Set.subset_union_right hs
  have w : s • V ∈ c'.Y0 := smul_mem_Y0_of_mem_G t.1.2 (hY0 ▸ hV)
  have m' := Y0_subset_Y w
  obtain ⟨β, h⟩ := al _ m' (hY0 ▸ w)
  have z := (h _ _ rfl rfl).2.1
  simp only [dif_pos m']
  set ψ := (M.e ⟨_, m'⟩).mapMatrix (m := Fin n)
  have z' : ψ (d.1 * Θ * θ) = 0 := by
    have := congrArg (· * ψ d.1) z
    simpa only [← map_mul, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one, zero_mul] using this
  have q := congrArg ψ (f4 t 0 (by simp) (by rw [show (X.χ.comp i) t = 1 from chi_eq_one_of_mem_Fx_Cs cs]; simp))
  have ez := fil_exp ex hp (E' := SenTheoryCharts.Mx (Fin n) ℂ_[p]) o ψ (continuous_id.matrix_map (continuous_e₂ M _)) (a := c'.κ s) z' ((norm_smul_le _ _).trans
    ((mul_le_mul_of_nonneg_left ((SenTheoryCharts.Mx.le_iff _ (by positivity)).2 fun a b => (hb a b).2.1) (norm_nonneg _)).trans (by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) (ts.kn t))))
  rw [map_mul, show ψ (d.1.map (t • ·)) = (M.e ⟨V, m⟩).mapMatrix d.1 from Matrix.ext fun a b => e_smul_eq_of_mem_fx_Cs M (s := t.1) cs _ _ rfl _,
    show ψ ((ρ (i t)).map (M.k ∘ zC p)) = (ρ s).map (zC p) from Matrix.ext fun a b => M.ek _ _, PadicInt.coe_zero, zero_smul, NormedSpace.exp_zero, mul_one] at q
  show -ψ _ * (_ * (M.e ⟨V, m⟩).mapMatrix d.1 - ψ d.1) = 0
  rw [q, neg_mul, neg_eq_zero, mul_sub, ← map_mul, ← map_mul, sub_eq_zero, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul_cancel_right]
  exact ez
end ProPGrothendieck.SurfaceActionLimitTower.J
