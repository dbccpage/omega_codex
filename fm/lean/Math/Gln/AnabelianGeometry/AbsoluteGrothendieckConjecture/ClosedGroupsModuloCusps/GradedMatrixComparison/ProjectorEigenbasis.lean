import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.EigensectionLemmas

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R f : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
variable {T T0 T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)} {d : Fin R → PowerSeries CC}
  {w : Fin f → Fin R → PowerSeries CC} {F : Subfield CC} {x : Fin R → CC} {v : Fin R → Fin R → PowerSeries CC}
  {i0 : Fin R}

theorem eigensection_eq_mulVec_add_X_smul {A : Matrix (Fin R) (Fin R) (PowerSeries CC)} {y : CC} {u : Fin R → PowerSeries CC}
    (hu : IsEig β A y u) : u = A *ᵥ u + (PowerSeries.X : PowerSeries CC) •
      fun i => PowerSeries.derivative (R := CC) (u i) - PowerSeries.C y * u i := by
  funext i
  have := hu.2 i
  simp only [ThetaConnection] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem cm_col (A : Matrix (Fin R) (Fin R) (PowerSeries CC)) (z : Fin R → PowerSeries CC) :
    A *ᵥ z = ∑ j, z j • fun i => A i j := by
  funext i; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem mem_span_of_mem_saturation_of_fixed_value (hP : IsGradedKernelProjector F β T d w T' e) (hdw : ∀ k, d ⬝ᵥ w k = 0) {u z : Fin R → PowerSeries CC}
    (hu : u ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w)))
    (hz : u = T' *ᵥ u + (PowerSeries.X : PowerSeries CC) • z) :
    u ∈ Submodule.span (PowerSeries CC) (Set.range w) := by
  obtain ⟨xk, w0, -, -, dw0, -, hr⟩ := hP.rest
  have k : ∀ (a : Fin f → PowerSeries CC) (b : PowerSeries CC), ∑ k, a k • w k + b • w0 ∈
      Submodule.span (PowerSeries CC) (insert w0 (Set.range w)) := fun a b =>
    add_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
  have e1 : u = ((1 - e) * T') *ᵥ u + ((PowerSeries.X : PowerSeries CC) • (1 - e)) *ᵥ z := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← hz,
      Matrix.sub_mulVec, (hP.sat u hu).2, Matrix.one_mulVec, sub_zero]
  have h1 : u ∈ Submodule.span (PowerSeries CC) (insert w0 (Set.range w)) := by
    rw [e1, cm_col, cm_col]
    refine add_mem (sum_mem fun j _ => Submodule.smul_mem _ _ ?_) (sum_mem fun j _ => Submodule.smul_mem _ _ ?_)
    · obtain ⟨a, b, -, -, h⟩ := (hr j).1
      rw [h]; exact k a b
    · obtain ⟨a, b, -, -, h⟩ := (hr j).2
      exact (show (fun i => ((PowerSeries.X : PowerSeries CC) • (1 - e)) i j) = _ from h) ▸ k a b
  obtain ⟨b, z', hz', rfl⟩ := Submodule.mem_span_insert.1 h1
  have := dotProduct_eq_zero_of_mem_saturation_span hdw hu
  rw [dotProduct_add, dotProduct_eq_zero_of_mem_saturation_span hdw (cm_sat hz'), dotProduct_smul, dw0, add_zero, smul_eq_mul] at this
  rw [(mul_eq_zero.1 this).resolve_right PowerSeries.X_ne_zero, zero_smul, zero_add]
  exact hz'

variable (hF : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : Lin io β)
include hF hio hβ

theorem isEig_projector_mulVec (hP : IsGradedKernelProjector F β T d w T' e)
    (g3 : ∀ u, d ⬝ᵥ u = 0 → T0 *ᵥ u - T *ᵥ u ∈ Submodule.span (PowerSeries CC) (Set.range w)) {y : CC}
    {u : Fin R → PowerSeries CC} (hu : IsEig β T0 y u) (hd : d ⬝ᵥ u = 0) : IsEig β T' y (e *ᵥ u) := by
  refine ⟨holomorphic_mulVec_on_line hF hio hβ (fun i j => (hP.hol i j).2) hu.1, fun i => ?_⟩
  have e1 : ThetaConnection T' u = (1 + PowerSeries.C y * PowerSeries.X) • u +
      ((T' *ᵥ u - T *ᵥ u) - (T0 *ᵥ u - T *ᵥ u)) := by
    funext j
    have := hu.2 j
    simp only [ThetaConnection] at this
    simp only [ThetaConnection, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination this
  rw [← hP.comm, e1, Matrix.mulVec_add, (hP.sat _ (cm_sat (sub_mem (hP.ker u hd).1 (g3 u hd)))).2, add_zero,
    Matrix.mulVec_smul]
  rfl

theorem cm_fin (hP : IsGradedKernelProjector F β T d w T' e) (hE : Split p β T0 x v) (h0 : d ⬝ᵥ v i0 = PowerSeries.X)
    (h1 : ∀ i, i ≠ i0 → d ⬝ᵥ v i = 0) {M : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hM : ∀ i j, Hol β (M i j))
    (eM : T' = T0 + (PowerSeries.X : PowerSeries CC) • M) {w0 : Fin R → PowerSeries CC} (k0 : IsEig β T' 0 w0)
    (k1 : d ⬝ᵥ w0 = PowerSeries.X) (k2 : e *ᵥ w0 = 0) {v' : Fin R → Fin R → PowerSeries CC}
    (hv : ∀ i, IsEig β T' (x i) (v' i))
    (a1 : ∀ i, i ≠ i0 → e *ᵥ v i ∈ Submodule.span (holSeriesSubring hF hio hβ) (Set.range v'))
    (a2 : ∀ j, (fun i => ((1 - e) * T') i j) ∈ Submodule.span (holSeriesSubring hF hio hβ) (Set.range v') ∧
      (fun i => PowerSeries.X * (1 - e) i j) ∈ Submodule.span (holSeriesSubring hF hio hβ) (Set.range v')) :
    Split p β T' x v' := by
  set G := Submodule.span (holSeriesSubring hF hio hβ) (Set.range v') with hG
  have Gs : ∀ (a : PowerSeries CC) z, Hol β a → z ∈ G → a • z ∈ G := fun a z ha hz => G.smul_mem ⟨a, ha⟩ hz
  have gen : ∀ z z' : Fin R → PowerSeries CC, (∀ i, Hol β (z i)) → (∀ i, Hol β (z' i)) →
      ∃ a : Fin R → PowerSeries CC, (∀ i, Hol β (a i)) ∧
        T' *ᵥ z + (PowerSeries.X : PowerSeries CC) • z' = ∑ i, a i • v i := fun z z' hz hz' => by
    obtain ⟨a, ha, e1⟩ := cm_gen hF hio hβ hE hz (z' := M *ᵥ z + z') fun i =>
      (holSeriesSubring hF hio hβ).add_mem (holomorphic_mulVec_on_line hF hio hβ hM hz i) (hz' i)
    exact ⟨a, ha, by rw [← e1, eM, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, add_assoc]⟩
  have b1 : ∀ i, e *ᵥ v i ∈ G := fun i => by
    by_cases hi : i = i0
    swap
    · exact a1 i hi
    obtain ⟨a, ha, e1⟩ := gen w0 (fun i => PowerSeries.derivative (R := CC) (w0 i) - PowerSeries.C 0 * w0 i) k0.1 fun i => by
      simpa using (hol_add_mul_derivative hF hio hβ (k0.1 i) (k0.1 i)).2.2
    rw [← eigensection_eq_mulVec_add_X_smul k0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at e1
    have e2 := congrArg (d ⬝ᵥ ·) e1
    simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, k1, h0, smul_eq_mul] at e2
    rw [Finset.sum_eq_zero fun j hj => by rw [h1 j (Finset.ne_of_mem_erase hj), mul_zero], add_zero] at e2
    have e3 : a i0 = 1 := mul_right_cancel₀ PowerSeries.X_ne_zero (by rw [← e2, one_mul])
    have e4 := congrArg (e *ᵥ ·) e1
    simp only [k2, e3, one_smul, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul] at e4
    rw [hi, eq_neg_of_add_eq_zero_left e4.symm]
    exact neg_mem (sum_mem fun j hj => Gs _ _ (ha j) (a1 j (Finset.ne_of_mem_erase hj)))
  have b2 : ∀ z z' : Fin R → PowerSeries CC, (∀ i, Hol β (z i)) → (∀ i, Hol β (z' i)) →
      e *ᵥ (T' *ᵥ z + (PowerSeries.X : PowerSeries CC) • z') ∈ G := fun z z' hz hz' => by
    obtain ⟨a, ha, e1⟩ := gen z z' hz hz'
    rw [e1, Matrix.mulVec_sum]
    exact sum_mem fun j _ => by rw [Matrix.mulVec_smul]; exact Gs _ _ (ha j) (b1 j)
  have h00 : ∀ i, Hol β ((0 : Fin R → PowerSeries CC) i) := fun _ => (holSeriesSubring hF hio hβ).zero_mem
  have h11 : ∀ j i, Hol β ((Pi.single j 1 : Fin R → PowerSeries CC) i) := fun j i => by
    rw [Pi.single_apply]; split_ifs
    exacts [(holSeriesSubring hF hio hβ).one_mem, (holSeriesSubring hF hio hβ).zero_mem]
  have c1 : ∀ j, (fun i => T' i j) ∈ G := fun j => by
    convert add_mem (b2 _ _ (h11 j) h00) (a2 j).1 using 1
    funext i
    rw [smul_zero, add_zero, Matrix.mulVec_mulVec]
    simp [sub_mul]
  have c2 : ∀ j, (fun i => ((PowerSeries.X : PowerSeries CC) • (1 : Matrix (Fin R) (Fin R) (PowerSeries CC))) i j) ∈ G :=
    fun j => by
    convert add_mem (b2 _ _ h00 (h11 j)) (a2 j).2 using 1
    funext i
    simp [Matrix.mulVec_smul, mul_sub]
  choose A1 hA1 using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (c1 j)
  choose A2 hA2 using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (c2 j)
  refine ⟨fun i j => (hP.hol i j).1, hP.bq, hv, Matrix.of fun i j => A1 j i, Matrix.of fun i j => A2 j i,
    fun i j => ⟨(A1 j i).2, (A2 j i).2⟩, ?_, ?_⟩ <;> ext1 i j
  · rw [← congrFun (hA1 j) i]
    simp [Matrix.mul_apply, mul_comm, Subring.smul_def]
  · rw [← congrFun (hA2 j) i]
    simp [Matrix.mul_apply, mul_comm, Subring.smul_def]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
