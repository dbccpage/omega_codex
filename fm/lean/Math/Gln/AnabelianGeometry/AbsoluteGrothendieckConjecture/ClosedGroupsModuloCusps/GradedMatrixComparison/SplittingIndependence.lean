import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.GradedMatrixComparison.ProjectorEigenbasis

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.SplittingComparison Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W72.U
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {h R f : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
variable {T T0 T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)} {d : Fin R → PowerSeries CC}
  {w : Fin f → Fin R → PowerSeries CC} {F F0 : Subfield CC}
variable (hF : FunAuxiliaryStatement p) (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : Lin io β)
include hF hio hβ

theorem cm_split (hP : IsGradedKernelProjector F β T d w T' e) (hdw : ∀ k, d ⬝ᵥ w k = 0)
    (hG : Grd F0 β T d (Submodule.span (PowerSeries CC) (Set.range w)) T0) :
    ∃ (x : Fin R → CC) (v v' : Fin R → Fin R → PowerSeries CC) (i0 : Fin R), EigBasis p β T0 x v ∧
      Split p β T' x v' ∧ d ⬝ᵥ v i0 = PowerSeries.X ∧ d ⬝ᵥ v' i0 = PowerSeries.X ∧
      ∀ i, i ≠ i0 → d ⬝ᵥ v i = 0 ∧ v' i - v i ∈ Submodule.span (PowerSeries CC) (Set.range w) := by
  classical
  obtain ⟨-, g2, g3, -, g5, x, v, i0, hE, hx, h0, h1⟩ := hG
  obtain ⟨xk, w0, hw, k0, k1, k2, hr⟩ := hP.rest
  set C := Submodule.span (PowerSeries CC) (Set.range w) with hC
  choose M hM eM using fun i j => cm_div hF hio hβ (hP.hol i j).1 (hE.1.1 i j) fun ψ hψ =>
    congrFun (congrFun ((hP.val ψ hψ).trans (g5 ψ hψ).symm) i) j
  have eM' : T' = T0 + (PowerSeries.X : PowerSeries CC) • Matrix.of M := Matrix.ext eM
  have eS : ∀ y u, u ∈ Sat C → (IsEig β T0 y u ↔ IsEig β T' y u) := fun y u hu => by
    simp only [IsEig, ThetaConnection, g2 u hu, (hP.sat u hu).1]
  have hEig := fun y => (hE.2.2.2.2 y).2.1
  obtain ⟨c, c1, c2⟩ : ∃ c : CC → CC, (∀ y, Eqv β y (c y)) ∧ ∀ y y', Eqv β y y' → c y = c y' :=
    ⟨fun y => (Quotient.mk (cmE hβ) y).out, fun y => (cmE hβ).symm (Quotient.mk_out (s := cmE hβ) y),
      fun y y' h => congrArg Quotient.out (Quotient.sound (s := cmE hβ) h)⟩
  let S : CC → Submodule CC (Fin R → PowerSeries CC) := fun y => Eig β T0 y ⊓ (cmSat C).restrictScalars CC
  choose π hπ using fun y => (S y).subtype.exists_leftInverse_of_injective (S y).ker_subtype
  have π1 : ∀ y u, u ∈ S y → (π y u : Fin R → PowerSeries CC) = u := fun y u hu =>
    congrArg Subtype.val (LinearMap.congr_fun (hπ y) ⟨u, hu⟩)
  obtain ⟨s, hs⟩ : ∃ s : Fin R → Fin R → PowerSeries CC,
    ∀ i, s i = π (c (x i)) (es (c (x i) - x i) • v i) := ⟨_, fun _ => rfl⟩
  have s1 : ∀ i, s i ∈ S (c (x i)) := fun i => hs i ▸ (π _ _).2
  obtain ⟨v', hv0, hv1⟩ : ∃ v' : Fin R → Fin R → PowerSeries CC, v' i0 = w0 ∧
      ∀ i, i ≠ i0 → v' i = e *ᵥ v i + es (x i - c (x i)) • s i :=
    ⟨fun i => if i = i0 then w0 else _, if_pos rfl, fun i hi => if_neg hi⟩
  have s2 : ∀ i, es (x i - c (x i)) • s i ∈ Sat C := fun i => (cmSat C).smul_mem _ (s1 i).2
  have hv : ∀ i, IsEig β T' (x i) (v' i) := fun i => by
    by_cases hi : i = i0
    · rw [hi, hx, hv0]; exact k0
    have a := isEig_projector_mulVec hF hio hβ hP g3 (hE.1.2.2.1 i) (h1 i hi)
    have b := (eS _ _ (s2 i)).1 (cm_shift hF hio hβ ((cmE hβ).symm (c1 (x i))) ((hEig _ _).1 (s1 i).1))
    rw [hv1 i hi]
    refine ⟨fun j => (hol_add_mul_derivative hF hio hβ (a.1 j) (b.1 j)).1, fun j => ?_⟩
    have a' := a.2 j
    have b' := b.2 j
    simp only [ThetaConnection, Matrix.mulVec_add, Pi.add_apply, map_add] at a' b' ⊢
    linear_combination a' + b'
  set G := Submodule.span (holSeriesSubring hF hio hβ) (Set.range v') with hG
  have Gs : ∀ (a : PowerSeries CC) z, Hol β a → z ∈ G → a • z ∈ G := fun a z ha hz => G.smul_mem ⟨a, ha⟩ hz
  have hes : ∀ y y', Eqv β y y' → Hol β (es (y' - y)) := by
    rintro y _ ⟨a, rfl⟩
    rw [add_sub_cancel_left]; exact holomorphicSubring_hol_es a
  have ee : ∀ y y' : CC, es (y - y') * es (y' - y) = 1 := fun y y' => by
    rw [← expSeries_add₅, sub_add_sub_cancel, sub_self, expSeries_zero₅]
  have A : ∀ y u, u ∈ S (c y) → u ∈ G := fun y u hu => by
    have m1 := hu.1
    rw [SetLike.mem_coe, (hE.2.2.2.2 (c y)).1] at m1
    have m2 : u ∈ Submodule.span CC (insert (es (c y - x i0) • v i0)
        {z | ∃ i, i ≠ i0 ∧ Eqv β (x i) (c y) ∧ z = es (c y - x i) • v i}) := by
      refine Submodule.span_mono ?_ m1
      rintro _ ⟨i, hi, rfl⟩
      by_cases hi0 : i = i0
      · exact Or.inl (by rw [hi0])
      · exact Or.inr ⟨i, hi0, hi, rfl⟩
    obtain ⟨a, z, hz, ez⟩ := Submodule.mem_span_insert.1 m2
    have m3 : d ⬝ᵥ z = 0 ∧ e *ᵥ z + (π (c y) z : Fin R → PowerSeries CC) ∈ G := by
      clear ez
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, hi, hi', rfl⟩ := hz
        have ec : c (x i) = c y := (c2 _ _ hi').trans (c2 _ _ (c1 y)).symm
        refine ⟨by rw [dotProduct_smul, h1 i hi, smul_zero], ?_⟩
        have := Gs _ _ (hes _ _ hi') (Submodule.subset_span ⟨i, rfl⟩)
        rwa [hv1 i hi, hs, ec, smul_add, smul_smul, ee, one_smul, ← Matrix.mulVec_smul] at this
      | zero => simp
      | add a b _ _ ha hb =>
        refine ⟨by rw [dotProduct_add, ha.1, hb.1, add_zero], ?_⟩
        rw [Matrix.mulVec_add, map_add, Submodule.coe_add, add_add_add_comm]
        exact add_mem ha.2 hb.2
      | smul a b _ hb =>
        refine ⟨by rw [dotProduct_smul, hb.1, smul_zero], ?_⟩
        rw [Matrix.mulVec_smul, map_smul, Submodule.coe_smul, ← smul_add, smul_eq_C_smul_column]
        exact Gs _ _ (hol_C hβ a) hb.2
    have m4 := dotProduct_eq_zero_of_mem_saturation_span hdw hu.2
    rw [ez, dotProduct_add, m3.1, add_zero, dotProduct_smul, dotProduct_smul, h0, smul_eq_mul] at m4
    have m5 : a = 0 := (smul_eq_zero.1 m4).resolve_right (mul_ne_zero (Step.expSeries_scaled_ne_zero _) PowerSeries.X_ne_zero)
    rw [m5, zero_smul, zero_add] at ez
    have m6 := m3.2
    rwa [← ez, π1 _ u hu, (hP.sat u hu.2).2, zero_add] at m6
  have Gw : ∀ k, w k ∈ G := fun k => by
    have a : w k ∈ Sat C := cm_sat (Submodule.subset_span ⟨k, rfl⟩)
    have := Gs _ _ (hes _ _ ((cmE hβ).symm (c1 (xk k)))) (A (xk k) (es (c (xk k) - xk k) • w k)
      ⟨(hEig _ _).2 (cm_shift hF hio hβ (c1 _) ((eS _ _ a).2 (hw k))), (cmSat C).smul_mem _ a⟩)
    rwa [smul_smul, ee, one_smul] at this
  have Gc : ∀ z, (∃ (a : Fin f → PowerSeries CC) (b : PowerSeries CC), (∀ k, Hol β (a k)) ∧ Hol β b ∧
      z = ∑ k, a k • w k + b • w0) → z ∈ G := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact add_mem (sum_mem fun k _ => Gs _ _ (ha k) (Gw k)) (Gs _ _ hb (Submodule.subset_span ⟨i0, hv0⟩))
  refine ⟨x, v, v', i0, hE, cm_fin hF hio hβ hP hE.1 h0 h1 hM eM' k0 k1 k2 hv (fun i hi => ?_)
    fun j => ⟨Gc _ (hr j).1, Gc _ (hr j).2⟩, h0, by rw [hv0, k1], fun i hi => ⟨h1 i hi, ?_⟩⟩
  · rw [eq_sub_of_add_eq (hv1 i hi).symm]
    exact sub_mem (Submodule.subset_span ⟨i, rfl⟩) (Gs _ _ (hes _ _ ((cmE hβ).symm (c1 (x i)))) (A _ _ (s1 i)))
  · have a : v' i - v i ∈ Sat C := by
      have := (cmSat C).sub_mem (s2 i) (hP.ker _ (h1 i hi)).2
      rwa [show es (x i - c (x i)) • s i - (v i - e *ᵥ v i) = v' i - v i by rw [hv1 i hi]; abel] at this
    have b1 := eigensection_eq_mulVec_add_X_smul (hv i)
    have b2 := eigensection_eq_mulVec_add_X_smul (hE.1.2.2.1 i)
    generalize (fun j => PowerSeries.derivative (R := CC) (v' i j) - PowerSeries.C (x i) * v' i j) = z1 at b1
    generalize (fun j => PowerSeries.derivative (R := CC) (v i j) - PowerSeries.C (x i) * v i j) = z2 at b2
    refine mem_span_of_mem_saturation_of_fixed_value hP hdw a (z := z1 - z2 + Matrix.of M *ᵥ v i) ?_
    have b3 : T' *ᵥ v i = T0 *ᵥ v i + (PowerSeries.X : PowerSeries CC) • (Matrix.of M *ᵥ v i) := by
      rw [eM', Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [Matrix.mulVec_sub, b3, smul_add, smul_sub]
    linear_combination (exp := 1) b1 - b2

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.GradedMatrixComparison
