import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.HolomorphicSubring
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.FibreCountPermutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.SeparatedSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R f : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

def cmSat (C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) :
    Submodule (PowerSeries CC) (Fin R → PowerSeries CC) where
  carrier := Sat C
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro u v ⟨a, ha, hu⟩ ⟨b, hb, hv⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have := C.add_mem (C.smul_mem b hu) (C.smul_mem a hv)
    rwa [smul_smul, smul_smul, mul_comm b, ← smul_add] at this
  smul_mem' := by
    rintro c u ⟨a, ha, hu⟩
    exact ⟨a, ha, by rw [smul_comm]; exact C.smul_mem c hu⟩

theorem cm_sat {C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} {u : Fin R → PowerSeries CC} (hu : u ∈ C) :
    u ∈ Sat C := ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem dotProduct_eq_zero_of_mem_saturation_span {d : Fin R → PowerSeries CC} {w : Fin f → Fin R → PowerSeries CC} (hdw : ∀ k, d ⬝ᵥ w k = 0)
    {u : Fin R → PowerSeries CC} (hu : u ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w))) : d ⬝ᵥ u = 0 := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  have : a * (d ⬝ᵥ u) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hb, dotProduct_sum]
    simp [hdw]
  exact (mul_eq_zero.1 this).resolve_left ha

theorem smul_eq_C_smul_column (a : CC) (u : Fin R → PowerSeries CC) : a • u = (PowerSeries.C a : PowerSeries CC) • u := by
  funext i; simp [PowerSeries.smul_eq_C_mul]

def cmE (hβ : Lin io β) : Setoid CC where
  r := Eqv β
  iseqv := ⟨fun x => ⟨0, by simp [lin_zero_eq_zero hβ]⟩, fun ⟨a, ha⟩ => ⟨-a, by simp [lin_map_neg hβ, ha]⟩,
    fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [hb, ha, cs_add hβ, add_assoc]⟩⟩

variable (hF : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : Lin io β)
include hF hio hβ

theorem holomorphic_X_on_line : Hol β (PowerSeries.X : PowerSeries CC) := fun r _ =>
  ⟨{0}, fun _ => PowerSeries.X, by simp [lin_zero_eq_zero hβ, expSeries_zero₅], fun _ _ => conv_X⟩

theorem cm_div {a b : PowerSeries CC} (ha : Hol β a) (hb : Hol β b)
    (hv : ∀ ψ, Tors β ψ → val β ψ a = val β ψ b) : ∃ g, Hol β g ∧ a = b + PowerSeries.X * g := by
  have H := hF CC io h β hio hβ
  have h1 := (hol_add_mul_derivative hF hio hβ (hol_C hβ (-1 : CC)) hb).2.1
  obtain ⟨g, hg, e⟩ := H.2.2.2.2.2.1 _ (hol_add_mul_derivative hF hio hβ ha h1).1 fun ψ hψ => by
    have V := H.2.1 ψ hψ
    rw [(V.2.2.1 _ _ ha h1).1, (V.2.2.1 _ _ (hol_C hβ (-1 : CC)) hb).2, V.2.2.2.1, hv ψ hψ]
    ring
  exact ⟨g, hg, by rw [← e]; simp⟩

theorem holomorphic_mulVec_on_line {A : Matrix (Fin R) (Fin R) (PowerSeries CC)} {u : Fin R → PowerSeries CC} (hA : ∀ i j, Hol β (A i j))
    (hu : ∀ i, Hol β (u i)) (i : Fin R) : Hol β ((A *ᵥ u) i) :=
  (holSeriesSubring hF hio hβ).sum_mem (t := Finset.univ) (f := fun j => A i j * u j) fun j _ =>
    (holSeriesSubring hF hio hβ).mul_mem (hA i j) (hu j)

theorem cm_shift {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {y y' : CC} {u : Fin R → PowerSeries CC}
    (hy : Eqv β y y') (hu : IsEig β T y u) : IsEig β T y' (es (y' - y) • u) := by
  obtain ⟨a, rfl⟩ := hy
  rw [add_sub_cancel_left]
  exact isEig_exp_smul hF hio hβ hu a

theorem cm_gen {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {v : Fin R → Fin R → PowerSeries CC}
    (hS : Split p β T x v) {z z' : Fin R → PowerSeries CC} (hz : ∀ i, Hol β (z i)) (hz' : ∀ i, Hol β (z' i)) :
    ∃ a : Fin R → PowerSeries CC, (∀ i, Hol β (a i)) ∧
      T *ᵥ z + (PowerSeries.X : PowerSeries CC) • z' = ∑ i, a i • v i := by
  obtain ⟨-, -, -, A1, A2, hA, e1, e2⟩ := hS
  refine ⟨A1 *ᵥ z + A2 *ᵥ z', fun i => (holSeriesSubring hF hio hβ).add_mem (holomorphic_mulVec_on_line hF hio hβ (fun i j => (hA i j).1) hz i)
    (holomorphic_mulVec_on_line hF hio hβ (fun i j => (hA i j).2) hz' i), ?_⟩
  have e3 : (PowerSeries.X : PowerSeries CC) • z' = (Matrix.of v).transpose *ᵥ (A2 *ᵥ z') := by
    rw [Matrix.mulVec_mulVec, ← e2, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [e3, e1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
  rfl

open Classical in
theorem cm_two {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x x' : Fin R → CC}
    {v v' : Fin R → Fin R → PowerSeries CC} (hE : EigBasis p β T x v) (hE' : EigBasis p β T x' v') (P : CC → Prop)
    (hP : ∀ y y', Eqv β y y' → P y → P y') (L : Matrix (Fin R) (Fin R) CC) :
    (Finset.univ.filter fun i => P (x i)).card = (Finset.univ.filter fun i => P (x' i)).card ∧
    Module.finrank CC (Submodule.span CC {u : Fin R → CC | ∃ i, P (x i) ∧ u = L *ᵥ ev0 (v i)}) ≤
      Module.finrank CC (Submodule.span CC {u : Fin R → CC | ∃ i, P (x' i) ∧ u = L *ᵥ ev0 (v' i)}) := by
  constructor
  · have k : ∀ y, (Finset.univ.filter fun i => cmE hβ y (x i)).card =
        (Finset.univ.filter fun i => cmE hβ y (x' i)).card := fun y => by
      have a := (hE.2.2.2.2 y).2.2.2.symm.trans (hE'.2.2.2.2 y).2.2.2
      convert a using 2 <;> ext i <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;>
        exact ⟨fun h => (cmE hβ).symm h, fun h => (cmE hβ).symm h⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_fibre_card_eq (cmE hβ) x x' (fun j => by convert k (x j)) (fun j => by convert k (x' j))
    refine Finset.card_equiv σ fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP _ _ (hσ i), hP _ _ ((cmE hβ).symm (hσ i))⟩
  · refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    have h1 := ((hE'.2.2.2.2 (x i)).2.1 _).2 ((hE.2.2.2.2 (x i)).2.1 _ |>.1
      (((hE.2.2.2.2 (x i)).2.1 _).2 (hE.1.2.2.1 i)))
    rw [(hE'.2.2.2.2 (x i)).1] at h1
    have h2 := Submodule.mem_map_of_mem (f := L.mulVecLin ∘ₗ Step.st_ev) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨j, hP _ _ ((cmE hβ).symm hj) hi, ?_⟩
    have : Step.st_ev (es (x i - x' j) • v' j) = ev0 (v' j) := by
      ext r; simp [Step.st_ev, ev0, Step.constantCoeff_expSeries_scaled]
    simp only [LinearMap.comp_apply, this, Matrix.mulVecLin_apply]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
