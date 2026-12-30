import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.PointwiseRanks
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.LocalComparison

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R n : ℕ} {io : ℂ_[p] →+* CC} {U : Type} {l : Filter U} {t0 : U}
  {β : U → (Fin h → ℤ_[p]) → CC} {r : ℝ} {ξ : Fin n → Fin h → ℤ_[p]}
  (hF : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : ∀ t, Lin io (β t))

def cmK (S : Subring (U → PowerSeries CC)) : Subring (U → PowerSeries CC) :=
  S ⊓ ⨅ t, (holSeriesSubring hF hio (hL t)).comap (Pi.evalRingHom _ t)

theorem mem_holomorphicFamilies_iff {S : Subring (U → PowerSeries CC)} {g : U → PowerSeries CC} :
    g ∈ cmK hF hio hL S ↔ g ∈ S ∧ ∀ t, Hol (β t) (g t) := by
  simp only [cmK, Subring.mem_inf, Subring.mem_iInf, Subring.mem_comap, mem_holSeriesSubring, Pi.evalRingHom_apply]

variable (hGen : W72.Gen_Cut p) (hr : 0 < r) (ha : ∃ a : CC, ‖a‖ = r) (hs : ∀ t, Sys (β t) r ξ)
include hF hio hL hGen ha hs

theorem mem_normalFormFamilies_of_holomorphic_of_X_mul {g : U → PowerSeries CC} (hg : ∀ t, Hol (β t) (g t))
    (hX : (fun t => PowerSeries.X * g t) ∈ cmT (fun t i => β t (ξ i)) (cmV l t0 hr)) :
    g ∈ cmT (fun t i => β t (ξ i)) (cmV l t0 hr) :=
  mem_normalFormFamilies_of_X_mul hr (fun t => exponentials_independent_of_sys hF hio (hL t) hr ha (hs t)) (fun t b =>
    (hGen CC io h (β t) hio (hL t)).2 r n ξ hr (hs t) _
      ((hF CC io h (β t) hio (hL t)).1 r hr _ _ (hg t r hr) (coordinateSum_holR_es (ξ b))).2.1) hX

theorem cm_const {T T' : U → Matrix (Fin R) (Fin R) (PowerSeries CC)}
    (hT : ∀ i j, (fun t => T t i j) ∈ cmK hF hio hL (cmT (fun t i => β t (ξ i)) (cmW l t0 hr)))
    (hT' : ∀ i j, (fun t => T' t i j) ∈ cmK hF hio hL (cmT (fun t i => β t (ξ i)) (cmV l t0 hr)))
    (hv : ∀ t ψ, Tors (β t) ψ → (T' t).map (val (β t) ψ) =
      (3 : CC) • (T t).map (val (β t) ψ) ^ 2 - (2 : CC) • (T t).map (val (β t) ψ) ^ 3) (i j : Fin R) :
    (fun t => T' t i j) ∈ cmT (fun t i => β t (ξ i)) (cmW l t0 hr) := by
  set K := cmK hF hio hL (cmT (fun t i => β t (ξ i)) (cmW l t0 hr)) with hK
  let A : Matrix (Fin R) (Fin R) K := Matrix.of fun i j => ⟨_, hT i j⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * A ^ 2 - 2 * A ^ 3 := ⟨_, rfl⟩
  have b1 := (mem_holomorphicFamilies_iff hF hio hL).1 (B i j).2
  have t1 := (mem_holomorphicFamilies_iff hF hio hL).1 (hT' i j)
  choose Z z1 z2 using fun t => cm_div hF hio (hL t) (t1.2 t) (b1.2 t) fun ψ hψ => by
    obtain ⟨v, hv'⟩ := cm_val hF hio (hL t) hψ
    let u : K →+* CC := v.comp (((Pi.evalRingHom _ t).comp K.subtype).codRestrict _ fun k =>
      ((mem_holomorphicFamilies_iff hF hio hL).1 k.2).2 t)
    have hu : ∀ k : K, u k = val (β t) ψ (k.1 t) := fun k => hv' _
    have e1 : u.mapMatrix A = (T t).map (val (β t) ψ) := Matrix.ext fun i j => hu _
    have e2 : u.mapMatrix B = (T' t).map (val (β t) ψ) := by
      rw [hv t ψ hψ, hB, map_sub, map_mul, map_mul, map_pow, map_pow, e1, map_ofNat, map_ofNat,
        ofNat_smul_eq_nsmul CC 3, ofNat_smul_eq_nsmul CC 2, nsmul_eq_mul, nsmul_eq_mul]
      rfl
    exact ((hu _).symm.trans (congrFun (congrFun e2 i) j)).symm
  have e : (fun t => T' t i j) = (B i j).1 + fun t => PowerSeries.X * Z t := funext z2
  have z3 : (fun t => PowerSeries.X * Z t) ∈ cmT (fun t i => β t (ξ i)) (cmV l t0 hr) := by
    rw [eq_sub_of_add_eq' e.symm]
    exact sub_mem t1.1 (normalFormFamilies_mono (S := cmW l t0 hr) (fun _ hg => hg.1) b1.1)
  rw [e]
  exact add_mem b1.1 (X_mul_mem_normalFormFamilies hr (mem_normalFormFamilies_of_holomorphic_of_X_mul hF hio hL hGen hr ha hs z1 z3))

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
