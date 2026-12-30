import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FoxMatrixSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FundamentalFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Inversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.TorsionCuspInfiniteOrder

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.W71.Du Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

structure markedGeneratorSystem (M : Mod X) where
  g : ℕ
  n : ℕ
  α : Fin g → M.V
  β : Fin g → M.V
  y : Fin n → M.V
  s : Gen g n → X.F
  u0 : Gen g n → (padicIntMvPowerSeries p M.h)ˣ
  N : Matrix (Fin M.R) (Gen g n) (padicIntMvPowerSeries p M.h)
  Dm : Matrix (Gen g n) (Fin M.R) (padicIntMvPowerSeries p M.h)
  mark : MarkSys p α β y
  cusp : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y
  hs : s = Sum.elim (fun i => (α i : X.F)) (Sum.elim (fun i => (β i : X.F)) fun c => (y c : X.F))
  hD : ∀ t r, Dm t r = M.D (s t) r
  hu : ∀ t, (u0 t : padicIntMvPowerSeries p M.h) = th p (M.ab (s t))
  rel : surfaceRelator₄ u0 = 1
  hN : N * Dm = 1
  hρ : rho u0 ᵥ* Dm = 0
  ker : ∀ (A : Type) [CommRing A] (θ : padicIntMvPowerSeries p M.h →+* A) (h : Gen g n → A), h ᵥ* Dm.map θ = 0 →
    ∃ f : A, h = f • (θ ∘ rho u0)
  hφ : Dm *ᵥ basisDifferentialValue M = bd u0
  inv : ∀ t, integralInversionRingHom (u0 t : padicIntMvPowerSeries p M.h) = u0⁻¹ t
  ne : ∀ c, M.ab (s (gx c)) ≠ 0

theorem nonempty_markedGeneratorSystem (M : Mod X) (hP : M.Perfect) : Nonempty (markedGeneratorSystem M) := by
  have hM := X.hyp.2.1
  obtain ⟨g, m, α, β, y, hm, hc, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p X.F X.g X.n X.α X.β X.x X.hyp.1.2.2.1 hM M.V M.ex.1
    ⟨0, hM.1⟩
  obtain ⟨ψ, h1, h2, h3, -, N, e, Φ, h4, h5⟩ := exists_foxMatrix_section (cuspGroupConditionsImply_holds p) openSubgroupFormulation_holds₃ (coefficientProperties_holds p) M α β y hm
  refine ⟨⟨g, m + 1, α, β, y, fun t => (Sum.elim α (Sum.elim β y) t : M.V), ψ ∘ Sum.elim α (Sum.elim β y),
    Matrix.of N, Matrix.of fun t r => M.D (Sum.elim α (Sum.elim β y) t : M.V) r, hm, hc, ?_, fun _ _ => rfl,
    fun t => h1 _, h2, ?_, ?_, fun A _ θ h hh => ?_, ?_, fun t => ?_, fun c h0 => ?_⟩⟩
  · funext t
    rcases t with t | t | t <;> rfl
  · ext1 r' r
    rw [mul_apply, one_apply]
    exact h4 r' r
  · funext r
    exact (dotProduct_comm _ _).trans (h3 r)
  · obtain ⟨f, hf⟩ := (baseChange_surjective_and_ker_eq_line θ _ _ N e Φ h4 h5).2 h fun r => congrFun hh r
    exact ⟨f, funext hf⟩
  · funext t
    have := sum_derivative_mul_basisDifferentialValue M (Sum.elim α (Sum.elim β y) t)
    rw [← h1] at this
    exact this
  · rw [Pi.inv_apply]
    refine Units.eq_inv_of_mul_eq_one_left ?_
    rw [Function.comp_apply, h1, integralInversion_th, ← AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_add, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]
  · obtain ⟨c', t, ht⟩ := hc.1 c
    have hy : (y c : X.F) ∈ Cyc (y c : X.F) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    rw [ht] at hy
    have h6 := hP (y c) (y c).2 ⟨c', t, hy.1⟩ h0
    have : CompactSpace M.V := isCompact_iff_compactSpace.mp (M.V.isClosed_of_isOpen M.ex.1).isCompact
    refine AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_pow_ne p hm c 0 ?_
    rw [pow_zero, pow_one]
    exact Subtype.ext h6

theorem groupLike_natCast_smul_eq_pow {h : ℕ} (a : Fin h → ℤ_[p]) (m : ℕ) : th p ((m : ℤ_[p]) • a) = th p a ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_smul, pow_zero, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1]
  | succ m ih => rw [Nat.cast_succ, add_smul, one_smul, AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_add, ih, pow_succ]

theorem groupLike_sub_one_dvd_prime_pow_smul_sub_one {h : ℕ} (a : Fin h → ℤ_[p]) (k : ℕ) : th p a - 1 ∣ th p ((p : ℤ_[p]) ^ k • a) - 1 := by
  rw [← Nat.cast_pow, groupLike_natCast_smul_eq_pow]
  exact sub_one_dvd_pow_sub_one _ _

end
end AbsoluteGrothendieck.ConstantClassPlane.Dual
