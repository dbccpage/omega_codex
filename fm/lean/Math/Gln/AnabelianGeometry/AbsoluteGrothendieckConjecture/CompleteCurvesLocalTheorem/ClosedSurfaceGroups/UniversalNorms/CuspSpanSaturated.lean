import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.GeneratorDerivativeMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂ AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_unit_rho_eq_mul₂ {R : Type} [CommRing R] {g n : ℕ} (u : Gen g n → Rˣ) (i : Fin g) (s : Gen g n)
    (hs : s = ga i ∨ s = gb i) :
    ∃ v : Rˣ, rho u s = v * (if s = ga i then 1 - (u (gb i) : R) else (u (ga i) : R) - 1) := by
  have e : rho u s = (List.ofFn (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R)))).prod.a := by
    rw [← surfaceRelator₄_blk]
    rfl
  obtain ⟨v, hv⟩ := exists_unit_prod_a_eq_mul _ (relatorBlocks (heisenbergGenerators u (Pi.single s 1) (0 : Gen g n → R))) (Fin.castAdd n i) (by
    intro k hk
    induction k using Fin.addCases with
    | left j =>
      have hj : j ≠ i := fun e => hk (by rw [e])
      rw [relatorBlocks, Fin.append_left]
      rcases hs with rfl | rfl <;> simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, hj]
    | right c =>
      rw [relatorBlocks, Fin.append_right]
      rcases hs with rfl | rfl <;> simp [heisenbergGenerators])
  refine ⟨v, ?_⟩
  rw [e, hv, relatorBlocks, Fin.append_left]
  rcases hs with rfl | rfl
  · simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, sub_eq_add_neg, mul_comm, mul_left_comm]
  · simp [heisenbergGenerators, TwistedHeisenbergMatrix.mul_def, TwistedHeisenbergMatrix.inv_def, sub_eq_add_neg, mul_comm, mul_left_comm]

theorem dvd_of_dvd_mul_X_of_ne {h : ℕ} {i j : Fin h} (hij : i ≠ j) {f c : padicIntMvPowerSeries p h} (hf : f ≠ 0)
    (h1 : f ∣ c * MvPowerSeries.X i) (h2 : f ∣ c * MvPowerSeries.X j) : f ∣ c := by
  classical
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have e : a * MvPowerSeries.X j = MvPowerSeries.X i * b :=
    mul_left_cancel₀ hf (by linear_combination (-MvPowerSeries.X j) * ha + MvPowerSeries.X i * hb)
  have h3 : (MvPowerSeries.X i : padicIntMvPowerSeries p h) ∣ a := by
    have h4 := MvPowerSeries.X_dvd_iff.1 ⟨b, e⟩
    refine MvPowerSeries.X_dvd_iff.2 fun m hm => ?_
    have h5 := h4 (m + Finsupp.single j 1) (by simp [hm, hij])
    rwa [MvPowerSeries.X_def, MvPowerSeries.coeff_add_mul_monomial, mul_one] at h5
  obtain ⟨a', rfl⟩ := h3
  have hX : (MvPowerSeries.X i : padicIntMvPowerSeries p h) ≠ 0 := fun h0 => by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h0
    simp [MvPowerSeries.coeff_X] at this
  exact ⟨a', mul_right_cancel₀ hX (by linear_combination ha)⟩

theorem mem_span_cusp_vectors_of_smul_mem {X : ClosedSurfaceClasses.Up.L0.Ctx p} (M : ClosedSurfaceClasses.Up.L0.Mod X) (h2 : 2 ≤ M.h) {g n : ℕ} {α β : Fin g → M.V}
    {y : Fin n → M.V} (hM : MarkSys p α β y) (hy : ∀ f, (y f : X.F) ∈ ClosedSurfaceGroupGalois.Up.L0.Rad X.x)
    {f : padicIntMvPowerSeries p M.h} (hf : f ≠ 0) {m : Fin M.R → padicIntMvPowerSeries p M.h}
    (hm : f • m ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun i => M.D (y i))) :
    m ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun i => M.D (y i)) := by
  classical
  obtain ⟨ψ, hψ, -, hρ, -, N, e, Φ, hN, hΦ⟩ :=
    Up.W71.Du.exists_left_inverse_generator_derivatives (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hM
  set s : Gen g n → M.V := Sum.elim α (Sum.elim β y) with hs
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  let a : Gen g n → padicIntMvPowerSeries p M.h := fun t => ∑ r', m r' * N r' t
  have ha : ∀ r, ∑ t, a t * M.D (s t) r = m r := fun r => by
    simp only [a, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hN, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let c' : Gen g n → padicIntMvPowerSeries p M.h := Sum.elim 0 (Sum.elim 0 c)
  have hc' : ∀ r, ∑ t, c' t * M.D (s t) r = f * m r := fun r => by
    have := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp [c', hs, Fintype.sum_sum_type, this]
  have hk : ∀ r, ∑ t, (f * a t - c' t) * M.D (s t) r = 0 := fun r => by
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, ha, hc', sub_self]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ t, f * a t - c' t = rho (ψ ∘ s) t * κ := by
    refine ⟨∑ t', e t' * (f * a t' - c' t'), fun t => ?_⟩
    have h1 : ∑ t', (if t = t' then (1 : padicIntMvPowerSeries p M.h) else 0) * (f * a t' - c' t') = f * a t - c' t := by simp
    have h3 : ∑ t', (∑ r, Φ t r * M.D (s t') r) * (f * a t' - c' t') = 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← mul_zero (Φ t r), ← hk r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' _ => by ring
    rw [← h1]
    simp only [hΦ, add_mul, Finset.sum_add_distrib]
    rw [h3, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t' _ => by ring
  have d1 : ∀ t, f ∣ κ * (th p (M.ab (s t)) - 1) := by
    rintro (i | i | i)
    · obtain ⟨v, hv⟩ := exists_unit_rho_eq_mul₂ (ψ ∘ s) i (gb i) (Or.inr rfl)
      have h1 := hκ (gb i)
      rw [hv, if_neg (by simp), show c' (gb i) = 0 from rfl, Function.comp_apply, hψ] at h1
      exact v.isUnit.dvd_mul_left.1 ⟨a (gb i), by linear_combination -h1⟩
    · obtain ⟨v, hv⟩ := exists_unit_rho_eq_mul₂ (ψ ∘ s) i (ga i) (Or.inl rfl)
      have h1 := hκ (ga i)
      rw [hv, if_pos rfl, show c' (ga i) = 0 from rfl, Function.comp_apply, hψ] at h1
      exact v.isUnit.dvd_mul_left.1 ⟨-a (ga i), by linear_combination h1⟩
    · rw [show M.ab (s (Sum.inr (Sum.inr i))) = 0 from M.cap.2 _ (hy i), binomialMonomial_zero, sub_self, mul_zero]
      exact dvd_zero _
  have d2 : ∀ r, f ∣ κ * Up.W71.Du.basisAugmentation M r := fun r => by
    have h3 : Up.W71.Du.basisAugmentation M r = ∑ t, N r t * (th p (M.ab (s t)) - 1) := by
      have h0 := fun t => (Up.W71.Du.fox_fundamental_formula M (s t)).symm
      simp only [h0, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hN, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h3, Finset.mul_sum]
    exact Finset.dvd_sum fun t _ => by rw [mul_left_comm]; exact (d1 t).mul_left _
  have d3 : ∀ i, f ∣ κ * MvPowerSeries.X i := fun i => by
    obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
    obtain ⟨v, hv, hvi⟩ := hP.2.2.2.1 (Pi.single i 1)
    have h4 := Up.W71.Du.fox_fundamental_formula M ⟨v, hv⟩
    rw [hvi, (AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p M.h).2.2.1 i, add_sub_cancel_left] at h4
    rw [← h4, Finset.mul_sum]
    exact Finset.dvd_sum fun r _ => by rw [mul_left_comm]; exact (d2 r).mul_left _
  obtain ⟨κ', rfl⟩ := dvd_of_dvd_mul_X_of_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp) hf (d3 _) (d3 _)
  have h0 : ∀ t, c' t = 0 → a t - rho (ψ ∘ s) t * κ' = 0 := fun t ht =>
    mul_left_cancel₀ hf (by linear_combination hκ t + ht)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => a (gx i) - rho (ψ ∘ s) (gx i) * κ', ?_⟩
  funext r
  have h5 : ∑ t, (a t - rho (ψ ∘ s) t * κ') * M.D (s t) r = m r := by
    rw [← ha r, ← sub_zero (∑ t, a t * M.D (s t) r), ← mul_zero κ', ← hρ r, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [← h5, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fun i => h0 (.inl i) rfl, fun i => h0 (.inr (.inl i)) rfl, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

theorem mem_cuspSpan_of_smul_mem (hC : ClosedSurfaceClasses.L0.CuspStatement p) {X : ClosedSurfaceClasses.L0.Ctx p} (M : ClosedSurfaceClasses.L0.Mod X) (h2 : 2 ≤ M.h) {f : padicIntMvPowerSeries p M.h} (hf : f ≠ 0)
    {m : Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h} (hm : f • m ∈ M.C) : m ∈ M.C := by
  obtain ⟨⟨g, n, α, β, y, hM, hc⟩, h⟩ := hC X M
  obtain ⟨-, -, -, -, hy, e, -⟩ := h g n α β y hM hc
  rw [e] at hm ⊢
  exact mem_span_cusp_vectors_of_smul_mem M.up h2 hM hy hf hm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.UniversalNorms
