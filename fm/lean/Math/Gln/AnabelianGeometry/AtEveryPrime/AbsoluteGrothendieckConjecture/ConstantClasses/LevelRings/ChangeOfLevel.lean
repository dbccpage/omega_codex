import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ChangeOfLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem lp_S_ne {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : (D.lpS n f).Nonempty := by
  obtain ⟨T, g, hg⟩ := hf
  exact ⟨∑ b ∈ T, D.ga n (g b), Finset.sum_nonneg fun b _ => D.levelGaussNorm_nonneg n _, T, g, hg,
    fun b hb => Finset.single_le_sum (fun b _ => D.levelGaussNorm_nonneg n (g b)) hb⟩

theorem planeCoeff_planeConst (b : D.K) (i j : ℕ) : co (kC b) i j = if i = 0 ∧ j = 0 then b else 0 := by
  simp only [co, kC, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_C]
  split_ifs <;> simp_all [PowerSeries.coeff_C]

theorem lp_co_X (i j : ℕ) : co (PowerSeries.X : IteratedPowerSeries D.K) i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  simp only [co, PowerSeries.coeff_X]
  split_ifs <;> simp_all [PowerSeries.coeff_one]
variable {n : ℕ} {F' : Subfield D.K}

theorem levelComponent_planeConst {b : D.K} (hb : b ∈ F') : D.lpP n F' (kC b) := by
  refine ⟨(twoVarTate_planeConst_and_gaussNorm (D.r_pos n) (D.ρ_pos n) b).1, fun i j => ?_⟩
  rw [D.planeCoeff_planeConst]; split_ifs
  · exact hb
  · exact F'.zero_mem

theorem lp_P_X : D.lpP n F' (PowerSeries.X : IteratedPowerSeries D.K) := by
  refine ⟨(T2_X (K := D.K) (D.r_pos n) (D.ρ_pos n)).1, fun i j => ?_⟩
  rw [D.lp_co_X]; split_ifs
  · exact F'.one_mem
  · exact F'.zero_mem

theorem levelComponent_planeEulerOperator {g : IteratedPowerSeries D.K} (hg : D.lpP n F' g) : D.lpP n F' (PlaneEulerOperator g) := by
  refine ⟨(twoVarTate_planeEulerOperator_and_gaussNorm_le (D.r_pos n) (D.ρ_pos n) hg.1).1, fun i j => ?_⟩
  rw [planeCoeff_planeEulerOperator]; exact F'.mul_mem (natCast_mem F' i) (hg.2 i j)

theorem eulerDerivation_finset_sum_lattice (s : Finset (Fin h → ℤ_[p])) (u : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) :
    PlaneEulerOperator (∑ a ∈ s, u a) = ∑ a ∈ s, PlaneEulerOperator (u a) := by
  induction s using Finset.induction_on with
  | empty => simp [PlaneEulerOperator]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, planeEulerOperator_add, ih]

theorem planeEulerOperator_eq_sum_of_decomposition {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])} {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hg : D.IsLevelDecomposition₂ n F' f T g) :
    PlaneEulerOperator f = ∑ a ∈ T, D.br a * (kC (D.β a) * PowerSeries.X * g a + PlaneEulerOperator (g a)) := by
  rw [(D.lp_rn_iff.1 hg).1, D.eulerDerivation_finset_sum_lattice]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [planeEulerOperator_mul]; unfold PBAtEveryPrime.br; rw [eulerDerivation_ex]; ring

theorem levelRing_planeEulerOperator {n : ℕ} {F' : Subfield D.K} (hF : D.F ≤ F') {f : IteratedPowerSeries D.K} (hf : D.A n F' f) : D.A n F' (PlaneEulerOperator f) := by
  obtain ⟨T, g, hg⟩ := hf
  have hg' := D.lp_rn_iff.1 hg
  rw [D.planeEulerOperator_eq_sum_of_decomposition hg]
  refine D.lp_A_of hF T id _ fun a ha => ?_
  exact D.lp_P_add (D.lp_P_mul (D.lp_P_mul (D.levelComponent_planeConst (hF (D.β_F a))) D.lp_P_X) (hg'.2 a ha))
    (D.levelComponent_planeEulerOperator (hg'.2 a ha))

theorem lp_r_mono {n n' : ℕ} (hn : n ≤ n') : D.r n ≤ D.r n' := by
  unfold PBAtEveryPrime.r
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) hn) (norm_nonneg _)

theorem lp_ρ_mono {n n' : ℕ} (hn : n ≤ n') : D.ρ n ≤ D.ρ n' := by
  unfold PBAtEveryPrime.ρ; exact pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) hn

theorem lp_mono_P {n n' : ℕ} (hn : n ≤ n') {F' : Subfield D.K} {g : IteratedPowerSeries D.K} (hg : D.lpP n' F' g) :
    D.lpP n F' g ∧ D.ga n g ≤ D.ga n' g := by
  have := T2_mono (D.r_pos n) (D.ρ_pos n) (D.lp_r_mono hn) (D.lp_ρ_mono hn) hg.1
  exact ⟨⟨this.1, hg.2⟩, this.2⟩

theorem componentNorm_mono_level {n n' : ℕ} (hn : n ≤ n') {f : IteratedPowerSeries D.K} (hf : D.A n' ⊤ f) : D.gn n f ≤ D.gn n' f := by
  rw [componentNorm_eq_sInf, componentNorm_eq_sInf]
  refine csInf_le_csInf (D.lp_S_bdd n f) (D.lp_S_ne hf) ?_
  rintro c ⟨hc, T, g, hg, hb⟩
  have hg' := D.lp_rn_iff.1 hg
  refine ⟨hc, T, g, D.lp_rn_iff.2 ⟨hg'.1, fun a ha => (D.lp_mono_P hn (hg'.2 a ha)).1⟩, fun a ha => ?_⟩
  exact (D.lp_mono_P hn (hg'.2 a ha)).2.trans (hb a ha)

theorem A_mono {n n' : ℕ} (hn : n ≤ n') {F' : Subfield D.K} {f : IteratedPowerSeries D.K} (hf : D.A n' F' f) :
    D.A n F' f ∧ D.gn n f ≤ D.gn n' f ∧ D.sp n f ≤ D.sp n' f := by
  have hf' : D.A n' ⊤ f := D.levelRing_mono_subfield n' le_top hf
  refine ⟨?_, D.componentNorm_mono_level hn hf', ?_⟩
  · obtain ⟨T, g, hg⟩ := hf
    have hg' := D.lp_rn_iff.1 hg
    exact ⟨T, g, D.lp_rn_iff.2 ⟨hg'.1, fun a ha => (D.lp_mono_P hn (hg'.2 a ha)).1⟩⟩
  · unfold PBAtEveryPrime.sp ConstantClassPlane.sp
    refine ciInf_mono ⟨0, ?_⟩ fun k => ?_
    · rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (D.componentNorm_nonneg n _) _
    · exact Real.rpow_le_rpow (D.componentNorm_nonneg n _) (D.componentNorm_mono_level hn (D.lp_A_pow le_top hf' _)) (by positivity)

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
