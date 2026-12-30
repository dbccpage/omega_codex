import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.GluingToSplitting

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R f : ℕ}
  {F : Subfield CC} {β : (Fin h → ℤ_[p]) → CC} {T T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)}
  {d : Fin R → PowerSeries CC} {w : Fin f → Fin R → PowerSeries CC}

theorem e1_Th_smul (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (v : Fin R → PowerSeries CC) :
    ThetaConnection T (g • v) = (X * derivative (R := CC) g) • v + g • ThetaConnection T v := funext fun i => thetaOperator_smul₂ T g v i

theorem e1_Th_sub (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (u v : Fin R → PowerSeries CC) :
    ThetaConnection T (u - v) = ThetaConnection T u - ThetaConnection T v := by rw [eq_sub_iff_add_eq, ← thetaOperator_add, sub_add_cancel]

theorem e1_Th_X (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC) :
    ThetaConnection T ((X : PowerSeries CC) • v) = (X : PowerSeries CC) • v + (X : PowerSeries CC) • ThetaConnection T v := by
  rw [e1_Th_smul, derivative_X, mul_one]

theorem e1_Th_eq (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (v : Fin R → PowerSeries CC) :
    ThetaConnection T v = (X : PowerSeries CC) • (fun i => derivative (R := CC) (v i)) + T *ᵥ v := rfl

theorem e1_kill {k : ℕ} (A : Matrix (Fin k) (Fin R) (PowerSeries CC)) (hA : ∀ j, A *ᵥ w j = 0)
    {v : Fin R → PowerSeries CC} (hv : v ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w))) : A *ᵥ v = 0 := by
  obtain ⟨c, c0, hc⟩ := hv
  have : Submodule.span (PowerSeries CC) (Set.range w) ≤ LinearMap.ker A.mulVecLin :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hA j)
  have h1 : A *ᵥ (c • v) = 0 := this hc
  rw [mulVec_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left c0

theorem e1_d_sat (hd : ∀ k, d ⬝ᵥ w k = 0) {v : Fin R → PowerSeries CC}
    (hv : v ∈ Sat (Submodule.span (PowerSeries CC) (Set.range w))) : d ⬝ᵥ v = 0 :=
  congrFun (e1_kill (k := 1) (Matrix.of fun _ => d) (fun j => funext fun _ => hd j) hv) 0

theorem e1_sat_of {C : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} {v : Fin R → PowerSeries CC}
    (hv : v ∈ C) : v ∈ Sat C := ⟨1, one_ne_zero, by rwa [one_smul]⟩

theorem e1_d_ker (hP : IsGradedKernelProjector F β T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0) {u : Fin R → PowerSeries CC}
    (hu : d ⬝ᵥ u = 0) : d ⬝ᵥ ThetaConnection T' u = 0 := by
  obtain ⟨x, w0, hw, -⟩ := hP.rest
  have st : ∀ v ∈ Submodule.span (PowerSeries CC) (Set.range w),
      ThetaConnection T' v ∈ Submodule.span (PowerSeries CC) (Set.range w) := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      rw [show ThetaConnection T' (w k) = (1 + C (x k) * X : PowerSeries CC) • w k from funext (hw k).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => rw [thetaOperator_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [thetaOperator_add]; exact Submodule.add_mem _ ha hb
    | smul c a ha' ha => rw [e1_Th_smul]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha') (Submodule.smul_mem _ _ ha)
  have h1 := (hP.ker u hu).2
  have h2 := e1_d_sat hd h1
  obtain ⟨c, c0, hc⟩ := h1
  have h3 := e1_d_sat hd (e1_sat_of (st _ hc))
  rw [e1_Th_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, h2, smul_zero, zero_add, e1_Th_sub,
    dotProduct_sub, ← hP.comm, (hP.quo _).2, sub_zero] at h3
  exact (smul_eq_zero.mp h3).resolve_left c0

theorem e1_d_Th (hP : IsGradedKernelProjector F β T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0) (v : Fin R → PowerSeries CC) :
    d ⬝ᵥ ThetaConnection T' v = X * derivative (R := CC) (d ⬝ᵥ v) := by
  obtain ⟨x, w0, -, hw, h0, -⟩ := hP.rest
  have h1 : ThetaConnection T' w0 = w0 := funext fun i => by simpa using hw.2 i
  have h2 := e1_d_ker hP hd (u := (X : PowerSeries CC) • v - (d ⬝ᵥ v) • w0) (by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, h0, smul_eq_mul, smul_eq_mul, mul_comm, sub_self])
  rw [e1_Th_sub, e1_Th_X, e1_Th_smul, h1] at h2
  simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, h0, smul_eq_mul] at h2
  refine mul_left_cancel₀ X_ne_zero ?_
  linear_combination h2

theorem e1_eT (hP : IsGradedKernelProjector F β T d w T' e) (hd : ∀ k, d ⬝ᵥ w k = 0) {u : Fin R → PowerSeries CC}
    (hu : d ⬝ᵥ u = 0) : e *ᵥ ThetaConnection T u = ThetaConnection T' (e *ᵥ u) ∧ d ⬝ᵥ ThetaConnection T u = 0 := by
  constructor
  · have h1 := (hP.sat _ (e1_sat_of (hP.ker u hu).1)).2
    rw [mulVec_sub, sub_eq_zero] at h1
    rw [← hP.comm, e1_Th_eq, e1_Th_eq, mulVec_add, mulVec_add, h1]
  · have h1 := e1_d_ker hP hd hu
    rwa [e1_Th_eq, dotProduct_add, (hP.quo u).1, ← dotProduct_add, ← e1_Th_eq] at h1

theorem e1_Th_hol (hc : holomorphicClosureProperties β) (hT : ∀ i j, Hol β (T i j)) {v : Fin R → PowerSeries CC} (hv : ∀ i, Hol β (v i))
    (i : Fin R) : Hol β (ThetaConnection T v i) :=
  (holomorphicSubring hc).add_mem ((holomorphicSubring hc).mul_mem (hol_X hc.zero) (hol_deriv hc (hv i))) (mulVec_apply_mem_of_mem (holomorphicSubring hc) hT hv i)

theorem e1_iter (hc : holomorphicClosureProperties β) (hP : IsGradedKernelProjector F β T d w T' e)
    (hS : ∀ v : Fin R → PowerSeries CC, (∀ i, Hol β (v i)) → e *ᵥ v = v → ∃ H : Fin R → PowerSeries CC,
      (∀ i, Hol β (H i)) ∧ ThetaConnection T' (ThetaConnection T' (ThetaConnection T' v)) - (3 : PowerSeries CC) • ThetaConnection T' (ThetaConnection T' v) +
        (2 : PowerSeries CC) • ThetaConnection T' v = (X ^ 2 : PowerSeries CC) • H)
    {c g : Fin R → PowerSeries CC} (h1 : ∀ i, Hol β (c i)) (h2 : ∀ i, Hol β (g i))
    (h3 : ThetaConnection T' c - c = (X : PowerSeries CC) • g) :
    ∃ v : ℕ → Fin R → PowerSeries CC, v 0 = e *ᵥ c ∧ ∀ j, (∀ i, Hol β (v j i)) ∧ e *ᵥ v j = v j ∧
      (X : PowerSeries CC) • v (j + 1) = ThetaConnection T' (v j) - v j := by
  have hT : ∀ i j, Hol β (T' i j) := fun i j => (hP.hol i j).1
  have he : ∀ i j, e i j ∈ holomorphicSubring hc := fun i j => (hP.hol i j).2
  obtain ⟨C0, hC0, hC⟩ := hP.bq
  let Q : (Fin R → PowerSeries CC) → Prop := fun v => (∀ i, Hol β (v i)) ∧ e *ᵥ v = v ∧
    ∃ g : Fin R → PowerSeries CC, (∀ i, Hol β (g i)) ∧ ThetaConnection T' v - v = (X : PowerSeries CC) • g
  have step : ∀ v : {v // Q v}, ∃ g : {v // Q v}, (X : PowerSeries CC) • g.1 = ThetaConnection T' v.1 - v.1 := by
    rintro ⟨v, hv, ev, g, hg, eg⟩
    obtain ⟨H, hH, eH⟩ := hS v hv ev
    refine ⟨⟨g, hg, smul_right_injective _ (X_ne_zero (R := CC)) ?_, fun i => H i - (derivative (R := CC) (ThetaConnection T' g i) +
      (T' *ᵥ fun l => derivative (R := CC) (g l)) i - derivative (R := CC) (g i) - (C0 *ᵥ g) i), fun i => ?_,
      smul_right_injective _ (X_ne_zero (R := CC)) ?_⟩, eg.symm⟩
    · simp only [← mulVec_smul, ← eg, mulVec_sub, hP.comm, ev]
    · exact (holomorphicSubring hc).sub_mem (hH i) ((holomorphicSubring hc).sub_mem ((holomorphicSubring hc).sub_mem ((holomorphicSubring hc).add_mem
        (hol_deriv hc (e1_Th_hol hc hT hg i)) (mulVec_apply_mem_of_mem (holomorphicSubring hc) hT (fun l => hol_deriv hc (hg l)) i))
        (hol_deriv hc (hg i))) (mulVec_apply_mem_of_mem (holomorphicSubring hc) hC0 hg i))
    · have a1 := congrArg (ThetaConnection T') eg
      rw [e1_Th_sub, e1_Th_X] at a1
      have a2 := congrArg (ThetaConnection T') a1
      rw [e1_Th_sub, thetaOperator_add, e1_Th_X, e1_Th_X] at a2
      have a3 := congrArg (fun A => A *ᵥ g) hC
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec] at a3
      have a4 := e1_Th_eq T' (ThetaConnection T' g)
      have a5 := e1_Th_eq T' g
      have a6 := congrArg (fun z => T' *ᵥ z) a5
      simp only [mulVec_add, mulVec_smul] at a6
      funext i
      have b0 := congrFun eg i
      have b1 := congrFun a1 i
      have b2 := congrFun a2 i
      have b3 := congrFun a3 i
      have b4 := congrFun a4 i
      have b5 := congrFun a5 i
      have b6 := congrFun a6 i
      have b7 := congrFun eH i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
      linear_combination b7 - b2 + 2 * b1 - X * b4 - X * b6 + X * b5 + X * b3
  choose nx hnx using step
  let v0 : {v // Q v} := ⟨e *ᵥ c, mulVec_apply_mem_of_mem (holomorphicSubring hc) he h1, by rw [mulVec_mulVec, hP.idem], e *ᵥ g,
    mulVec_apply_mem_of_mem (holomorphicSubring hc) he h2, by rw [← hP.comm, ← mulVec_sub, h3, mulVec_smul]⟩
  refine ⟨fun j => (nx^[j] v0).1, rfl, fun j => ⟨(nx^[j] v0).2.1, (nx^[j] v0).2.2.1, ?_⟩⟩
  simp only [Function.iterate_succ_apply', hnx]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
