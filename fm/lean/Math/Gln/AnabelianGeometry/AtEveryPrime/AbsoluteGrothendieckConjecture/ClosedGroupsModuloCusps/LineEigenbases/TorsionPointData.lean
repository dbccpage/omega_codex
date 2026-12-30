import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.TorsionPointData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Jet MvPowerSeries
open AbsoluteGrothendieck.L0 (shift dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ}
variable {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]} {ζ : Fin h → ℂ_[p]}

theorem boundaryAtTorsionPoint_dotProduct_cusp_atEveryPrime (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) (hζ : IsPrimePowerTorsionPoint p ζ) (k : Fin f) :
    boundaryAtTorsionPoint ζ δ ⬝ᵥ vectorAtPoint p ζ (ρ k) = 0 := by
  have h1 := congrArg (iwasawaShiftRingHom hζ) (H.d_ρ k)
  simp only [dZ, map_sum, map_mul, map_zero] at h1
  simp only [dotProduct, boundaryAtTorsionPoint_eq_shift hζ, jz_eq_shift_zA, mul_comm (shift p ζ (zA p (th p _ - 1)))]
  exact h1

theorem sum_mul_boundaryAtTorsionPoint_eq_euler_atEveryPrime (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) (hζ : IsPrimePowerTorsionPoint p ζ) (r : Fin R) :
    ∑ l, T.map (shift p ζ) l r * boundaryAtTorsionPoint ζ δ l = LogarithmicVectorField p N (boundaryAtTorsionPoint ζ δ r) := by
  have hT : ∀ i j, T i j ∈ openDiscConvergentSubring p h := fun i j r hr => H.T_hol r hr i j
  have h1 := congrArg (shift p ζ) (H.d_th r)
  rw [shift_sum_of_mem_openDisc hζ _ (fun l => mul_mem (hT l r) (zA_mem_H _)), shift_discEuler_comm N hζ (zA_mem_H _)] at h1
  rw [boundaryAtTorsionPoint_eq_shift hζ, ← h1]
  exact Finset.sum_congr rfl fun l _ => by rw [shift_mul_of_mem_openDisc hζ (hT l r) (zA_mem_H _), boundaryAtTorsionPoint_eq_shift hζ, map_apply]

theorem exists_correctedConnection_cusp_eq_smul_atEveryPrime (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) (hζ : IsPrimePowerTorsionPoint p ζ) (la : padicComplexPowerSeries p h) (y : Fin R → padicComplexPowerSeries p h)
    (k : Fin f) : ∃ μ : padicComplexPowerSeries p h,
      correctedConnection (LogarithmicVectorField p N) (T.map (shift p ζ)) la (boundaryAtTorsionPoint ζ δ) y (vectorAtPoint p ζ (ρ k)) = μ • vectorAtPoint p ζ (ρ k) := by
  have hT : ∀ i j, T i j ∈ openDiscConvergentSubring p h := fun i j r hr => H.T_hol r hr i j
  obtain ⟨a, ha⟩ := H.ρ_th k
  refine ⟨shift p ζ (1 + ∑ j, C (a j) * logOneAddX₂ p j) + la, funext fun r => ?_⟩
  have h1 := congrArg (shift p ζ) (ha r)
  simp only [mulVec, dotProduct] at h1
  rw [shift_add_of_mem_openDisc hζ (discEuler_mem_H N (zA_mem_H _)) (sum_mem fun l _ => mul_mem (hT r l) (zA_mem_H _)),
    shift_sum_of_mem_openDisc hζ _ (fun l => mul_mem (hT r l) (zA_mem_H _)), shift_discEuler_comm N hζ (zA_mem_H _),
    shift_mul_of_mem_openDisc hζ (add_mem (one_mem _) (sum_log_mem_H a)) (zA_mem_H _),
    Finset.sum_congr rfl fun l _ => shift_mul_of_mem_openDisc hζ (hT r l) (zA_mem_H _)] at h1
  rw [correctedConnection, boundaryAtTorsionPoint_dotProduct_cusp_atEveryPrime H hζ, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul, add_mul]
  simp only [mulVec, dotProduct, jz_eq_shift_zA, map_apply, h1]

theorem torsion_point_generation_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : Gen_Cut_atEveryPrime p := by
  intro h R f n act N U T δ ρ lam H ζ hζ
  obtain ⟨y, hy⟩ := H.jd ζ hζ
  simp only [JZ_range_iff_mem, theta_add_smul_sub_eq_correctedConnection] at hy ⊢
  refine ⟨y, fun k => ?_⟩
  have e : ∀ (c : ℂ_[p]) (x : Fin R → padicComplexPowerSeries p h), (C c : padicComplexPowerSeries p h) • x = c • x :=
    fun c x => funext fun r => (smul_eq_C_mul _ _).symm
  have e2 : ∀ (c : ℕ) (x : Fin R → padicComplexPowerSeries p h), (c : padicComplexPowerSeries p h) • x = ((c : ℤ) : ℂ_[p]) • x := fun c x => by
    rw [← e, map_intCast, Int.cast_natCast]
  let A := correctedConnectionEnd N (T.map (shift p ζ)) (OpenSubgroupModule.lg p lam) (boundaryAtTorsionPoint ζ δ) y
  let S : ℕ → Submodule ℂ_[p] (Fin R → padicComplexPowerSeries p h) := fun j =>
    (spanSupIdealColumns (fun l => vectorAtPoint p ζ (ρ l)) (seriesOrderGeIdeal₂ p h (j + 1))).restrictScalars ℂ_[p]
  have hA : ∀ j, ∀ x ∈ S j, A x ∈ S j := fun j x hx =>
    D_S (discEuler_add N) (discEuler_mul N) (exists_correctedConnection_cusp_eq_smul_atEveryPrime H hζ _ y) (fun g hg => euler_mem_seriesOrderGeIdeal N hg) hx
  obtain ⟨q0, v0, w0, hw0, hs0, he0⟩ := hy 0
  obtain ⟨q, v, w, -, hs, he⟩ := hy k
  simp only [e, e2] at hs he he0
  have hl : ∀ l, ∃ x, x - v0 l ∈ S 0 ∧ A x - ((w0 l : ℤ) : ℂ_[p]) • x ∈ S k := fun l => by
    obtain ⟨b, hb⟩ := hs (v0 l)
    obtain ⟨s, hs⟩ := mem_of_sub_sum_eigenvectors_mem A (S k) (hA k) v (fun l => (w l : ℤ)) he b _ hb
    exact OpenSubgroupModule.KoszulLine.k1_step A (S 0) (S k) (fun x hx => spanSupIdealColumns_mono _ (J := seriesOrderGeIdeal₂ p h (k + 1))
      (fun g hg => mem_jetIdeal_succ_iff.mpr fun I hI => mem_jetIdeal_succ_iff.mp hg I (by omega)) hx) (hA 0) s
      (he0 l) hs
  choose x hx0 hx using hl
  refine ⟨q0, x, w0, hw0 rfl, exists_sub_sum_mem_spanSupIdealColumns_succ (seriesOrderGeIdeal₂ p h) mul_mem_jetIdeal_succ_succ x (fun z => ?_) k, fun l => by rw [e2]; exact hx l⟩
  obtain ⟨b, hb⟩ := hs0 z
  refine ⟨fun l => C (b l), ?_⟩
  have := sub_mem hb (sum_mem (t := Finset.univ) fun l _ => Submodule.smul_mem _ (C (b l) : padicComplexPowerSeries p h) (hx0 l))
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_sub, add_sub_cancel] using this

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
