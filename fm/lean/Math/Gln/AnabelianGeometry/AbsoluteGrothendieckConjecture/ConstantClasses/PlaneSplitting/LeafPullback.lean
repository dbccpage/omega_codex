import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.PolydiscRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.RadiiAndCharacters

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.W71.Ti Filter Topology
noncomputable section

theorem planeMap_exM_eq_ex {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] [CharZero K] (b c : K) : twoVariableSeriesEquivPlane (exM b c) = ex b c := by
  refine co_ext fun i j => ?_
  rw [planeCoeff_twoVariableSeriesEquivPlane, co_ex]
  show exM b c _ = _
  simp [exM]

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z) {L : LeafData s.S}
  (Y : leafFunctionData s.S L) {n : ℕ} (hn : L.n0 ≤ n)

theorem onPlane_X_eq_planeExp_sub_one (i : Fin M.h) :
    s.onP (MvPowerSeries.X i) = ex (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1 := by
  have hs : MvPowerSeries.HasSubst (fun i : Fin M.h => exM (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [map_sub, map_one, sub_eq_zero]
      show exM _ _ 0 = 1
      simp [exM]
  rw [Src.onP, MvPowerSeries.map_X, MvPowerSeries.subst_X hs, ← twoVariableSeriesEquivPlane_spec.1, map_sub, map_one, planeMap_exM_eq_ex]

theorem single_one_mem_lattice_zero (k : Fin s.S.h) : (Pi.single k (1 : ℚ_[p]) : padicRationalSpace p s.S.h) ∈ s.S.lat 0 := by
  show ∀ i, ‖(Pi.single k (1 : ℚ_[p]) : padicRationalSpace p s.S.h) i‖ ≤ (p : ℝ) ^ 0
  intro i
  rw [pow_zero]
  by_cases hi : i = k
  · subst hi; simp
  · simp [Pi.single_apply, hi]

theorem levelVector_single_eq_inv_pow_smul (n : ℕ) (i : Fin M.h) : scaledLatticeVector₄ s n (Pi.single i 1) =
    ((p : ℚ_[p]) ^ n)⁻¹ • (Pi.single (Fin.cast s.O.hh.symm i) (1 : ℚ_[p]) : padicRationalSpace p s.S.h) := by
  rw [scaledLatticeVector₄, Nat.cast_pow]
  congr 1
  funext k
  by_cases hk : k = Fin.cast s.O.hh.symm i
  · subst hk; simp [toV]
  · have : Fin.cast s.O.hh k ≠ i := fun h => hk (by rw [← h]; rfl)
    simp [toV, Pi.single_apply, hk, this]

include hn
theorem planeRestriction_iwasawaPullbackCp (hO : s.OnP) {f : padicComplexPowerSeries p M.h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] M.h (Y.rho n)) :
    rho s n (Y.jt n (iwasawaPullbackCp s.O Y f)) = s.onP f := by
  obtain ⟨⟨j, hj, hjC⟩, -⟩ := hO
  obtain ⟨hr0, hr1⟩ := radii_pos' (Y.rho_mem n)
  have hb : MvPowerSeries.HasSubst
      (fun i : Fin (M.d + 1 + M.e) => Y.ua (Pi.single (Fin.cast s.O.hh.symm i) 1) - 1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [map_sub, Y.unit_constantCoeff _ (single_one_mem_lattice_zero s _), map_one, sub_self]
  let P : padicComplexPowerSeries p M.h →+* s.S.PS :=
    (MvPowerSeries.substAlgHom (R := s.G.CC) hb).toRingHom.comp (MvPowerSeries.map s.O.io)
  have hP : ∀ f, P f = iwasawaPullbackCp s.O Y f := fun f => by simp [P, iwasawaPullbackCp]
  have hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] M.h (Y.rho n), P f ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) :=
    fun f hf => hP f ▸ (AbsoluteGrothendieck.SenSplittingMarkedGroup.O.iwasawaPullbackCp_mem_and_gaussNorm_le s.O Y (Y.rho_mem n) hf).1
  have hPX : ∀ i, P (MvPowerSeries.X i) = Y.ua (Pi.single (Fin.cast s.O.hh.symm i) 1) - 1 := fun i => by
    rw [hP, iwasawaPullbackCp, MvPowerSeries.map_X, MvPowerSeries.subst_X hb]
  have hXm : ∀ i, P (MvPowerSeries.X i) ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := fun i =>
    hPX i ▸ sub_mem (ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) (single_one_mem_lattice_zero s _)) (one_mem _)
  have hX : ∀ i, rho s n (Y.jt n (P (MvPowerSeries.X i))) = j (MvPowerSeries.X i) := fun i => by
    rw [hPX, polydisc_jt_sub Y hn (ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) (single_one_mem_lattice_zero s _)) (one_mem _), polydisc_jt_one Y hn,
      Y.levelRestriction_unit n hn _ (single_one_mem_lattice_zero s _), ← levelVector_single_eq_inv_pow_smul, map_sub, map_one, rho_mono_scaledLatticeVector, map_one, mul_one, hj, onPlane_X_eq_planeExp_sub_one]
  have hM : ∀ f ∈ (tateAlgebraEqualRadius ℂ_[p] M.h (Y.rho n) : Set (padicComplexPowerSeries p M.h)), ∀ i,
      firstVariableQuotient f i ∈ (tateAlgebraEqualRadius ℂ_[p] M.h (Y.rho n) : Set (padicComplexPowerSeries p M.h)) := fun f hf i => part_restr hr0 hf i
  rw [← hP, ← hj]
  refine sub_eq_zero.1 (eq_zero_of_eq_sum_mul_partial _ firstVariableQuotient hM (fun f => rho s n (Y.jt n (P f)) - j f)
    (fun i => j (MvPowerSeries.X i)) (fun i => ?_) (fun f hf => ?_) f hf)
  · rw [hj, onPlane_X_eq_planeExp_sub_one]
    have h := co_ex (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) 0 0
    simp only [co, map_sub] at h ⊢
    rw [h]; simp
  · have hC : P (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) =
        MvPowerSeries.C (s.G.io (MvPowerSeries.constantCoeff f)) := by
      rw [hP, iwasawaPullbackCp, MvPowerSeries.map_C, MvPowerSeries.subst_C, s.io_eq]
    have hp : ∀ i, P (firstVariableQuotient f i) ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n) := fun i => hmem _ (hM f hf i)
    conv_lhs => rw [eq_C_add_sum_X_mul_firstVariableQuotient f]
    simp only [map_add, map_sum, map_mul]
    rw [hC, Y.jt_add n hn _ (MvPowerSeries.isRestricted_C _ _) _ (sum_mem fun i _ => mul_mem (hXm i) (hp i)),
      polydisc_jt_sum_mul Y hn _ _ hXm hp, map_add, planeRestriction_C₂ s Y hn, hjC, map_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hX, mul_sub]

omit hn in
theorem matrix_entry_mem_tateAlgebraEqualRadius (n : ℕ) (i j : Fin M.R) : M.T i j ∈ tateAlgebraEqualRadius ℂ_[p] M.h (Y.rho n) := by
  obtain ⟨hr0, hr1⟩ := radii_pos' (Y.rho_mem n)
  obtain ⟨m, hm⟩ := AbsoluteGrothendieck.MultivariableSenOperator.J.exists_le_rho_of_lt_one (p := p) hr1
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := ℂ_[p]) (g := M.h) _ _ (fun _ => hr0) (fun _ => hm)).1
    (s.sen.2.2.1 _ (AbsoluteGrothendieck.MultivariableSenOperator.J.rho_mem_admissibleNormRadii₂ m) i j)

end
end AbsoluteGrothendieck.ConstantClassPlane.Lg
