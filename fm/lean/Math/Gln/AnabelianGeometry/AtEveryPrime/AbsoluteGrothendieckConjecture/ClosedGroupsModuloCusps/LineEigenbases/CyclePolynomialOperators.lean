import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.CyclePolynomialOperators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.TorsionPointData

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Matrix AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.W71.Sn
  AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine PowerSeries
open AbsoluteGrothendieck.L0 (shift dZ ThetaConnection onS es)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem cycle_stability_of_generation_atEveryPrime (p : ℕ) [Fact p.Prime] (hG : Gen_Cut_atEveryPrime p) : Stab_Cut_atEveryPrime p := by
  intro h R f n act N U T δ ρ lam H CC _ _ io β ζ hT hζ v0 v1 v2 v3 h0 e1 e2 e3
  obtain ⟨y, hy⟩ := hG h R f n act N U T δ ρ lam H ζ hζ
  simp only [JZ_range_iff_mem, theta_add_smul_sub_eq_correctedConnection] at hy
  let π := restrictionToSigmaHom io β
  have hla : π (OpenSubgroupModule.lg p lam) = 0 := by
    rw [OpenSubgroupModule.lg, lineMap_sum_C_mul_log, sum_mul_eq_zero_of_vecMul_eq_zero_of_fixed hT.2.2.2 H.lam_N, map_zero, zero_mul]
  have eT : (T.map (shift p ζ)).map π = T.map (res p io β ζ) := by
    ext1 i j; exact restrictionToSigmaHom_apply _ _ _
  have ed : (fun r => π (boundaryAtTorsionPoint ζ δ r)) = dL io β ζ δ := funext fun r => by
    rw [boundaryAtTorsionPoint, map_sub, map_one, restrictionToSigmaHom_apply]; rfl
  have eρ : (fun k r => π (vectorAtPoint p ζ (ρ k) r)) = cuspVectorOnLine io β ζ ρ := funext fun k => funext fun r => restrictionToSigmaHom_apply _ _ _
  have hD := fun v => map_correctedConnection (T := T.map (shift p ζ)) (la := OpenSubgroupModule.lg p lam) (d := boundaryAtTorsionPoint ζ δ) (y := y) π (j_E hT) v
  rw [eT, ed, hla] at hD
  have hd : ∀ r, ∑ l, T.map (res p io β ζ) l r * dL io β ζ δ l = powerSeriesEuler (dL io β ζ δ r) := fun r => by
    have := congrArg π (sum_mul_boundaryAtTorsionPoint_eq_euler_atEveryPrime H hζ r)
    rw [j_E hT, map_sum] at this
    rw [← ed, ← eT, ← this]
    simp only [map_mul, map_apply]
  generalize T.map (res p io β ζ) = T' at *
  generalize dL io β ζ δ = d at *
  let A : Module.End CC (Fin R → PowerSeries CC) :=
    { toFun := correctedConnection powerSeriesEuler T' 0 d fun r => π (y r)
      map_add' := correctedConnection_add powerSeriesEuler_add
      map_smul' := fun c v => by
        have e : ∀ x : Fin R → PowerSeries CC, c • x = (C c : PowerSeries CC) • x :=
          fun x => funext fun r => smul_eq_C_mul _ _
        rw [RingHom.id_apply, e, e, correctedConnection_smul powerSeriesEuler_mul, powerSeriesEuler, derivative_C, mul_zero, zero_smul, zero_add] }
  have hA0 : ∀ v, d ⬝ᵥ v = 0 → A v = ThetaConnection T' v ∧ d ⬝ᵥ A v = 0 := fun v hv =>
    ⟨funext fun r => by simp [A, correctedConnection, hv, ThetaConnection, powerSeriesEuler], dotProduct_correctedConnection_eq_zero powerSeriesEuler_add powerSeriesEuler_mul hd hv⟩
  rw [← (hA0 v0 h0).1] at e1
  have h1 : d ⬝ᵥ v1 = 0 := e1 ▸ (hA0 v0 h0).2
  rw [← (hA0 v1 h1).1] at e2
  have h2 : d ⬝ᵥ v2 = 0 := e2 ▸ (hA0 v1 h1).2
  rw [← (hA0 v2 h2).1] at e3
  let S : ℕ → Submodule CC (Fin R → PowerSeries CC) := fun k =>
    (spanSupIdealColumns (cuspVectorOnLine io β ζ ρ) (Ideal.span {(X : PowerSeries CC) ^ (k + 1)})).restrictScalars CC
  have hA : ∀ k, ∀ x ∈ S k, A x ∈ S k := fun k x hx => D_S powerSeriesEuler_add powerSeriesEuler_mul (fun l => by
    obtain ⟨μ, hμ⟩ := exists_correctedConnection_cusp_eq_smul_atEveryPrime H hζ (OpenSubgroupModule.lg p lam) y l
    refine ⟨π μ, ?_⟩
    rw [← eρ, ← hD, hμ]
    funext r
    simp) (powerSeriesEuler_mem_span_X_pow k) hx
  have hπ : ∀ k, ∀ x ∈ spanSupIdealColumns (fun l => vectorAtPoint p ζ (ρ l)) (seriesOrderGeIdeal₂ p h (k + 1)), (fun r => π (x r)) ∈ S k := fun k x hx => by
    have := map_mem_spanSupIdealColumns π (J' := Ideal.span {(X : PowerSeries CC) ^ (k + 1)}) (fun g hg => by
      rw [Ideal.mem_span_singleton, X_pow_dvd_iff, restrictionToSigmaHom_apply]
      exact fun i hi => AbsoluteGrothendieck.W71.Js.onS_Z io β (mem_jetIdeal_succ_iff.mp hg) i (by omega)) hx
    rwa [eρ] at this
  have hX : ∀ k x, x ∈ S k → (X : PowerSeries CC) • x ∈ S k := fun k x hx =>
    (spanSupIdealColumns (cuspVectorOnLine io β ζ ρ) _).smul_mem _ hx
  have key : ∀ (k : ℕ) (s : Finset ℤ), (∀ (w : ℤ) x, (w = 0 ∨ w = 1) → A x - (w : CC) • x ∈ S k →
      ∀ b : PowerSeries CC, Polynomial.aeval A (integerRootPolynomial CC s) (b • x) ∈ S k) →
      Polynomial.aeval A (integerRootPolynomial CC s) v0 ∈ S k := fun k s hs => by
    obtain ⟨q, v, w, hw, hg, he⟩ := hy k
    choose b hb using fun r => hg (Pi.single r 1)
    have e : v0 = ∑ r, v0 r • (fun i => π ((Pi.single r 1 - ∑ l, b r l • v l : Fin R → padicComplexPowerSeries p h) i)) +
        ∑ r, ∑ l, (v0 r * π (b r l)) • fun i => π (v l i) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, mul_sub, Finset.mul_sum, mul_assoc, apply_ite π]
    rw [e, map_add, map_sum, map_sum]
    refine add_mem (sum_mem fun r _ => k1_aeval_mem A _ (hA k) _ ((spanSupIdealColumns (cuspVectorOnLine io β ζ ρ) _).smul_mem _ (hπ k _ (hb r))))
      (sum_mem fun r _ => ?_)
    rw [map_sum]
    refine sum_mem fun l _ => hs (w l) _ (by have := hw l; omega) ?_ _
    convert hπ k _ (he l) using 1
    funext i
    simp [A, ← hD, smul_eq_C_mul]
  have eig : ∀ k (s : Finset ℤ) (w : ℤ) x, w ∈ s → A x - (w : CC) • x ∈ S k →
      x ∈ (S k).comap (Polynomial.aeval A (integerRootPolynomial CC s)) := fun k s w x hw hx =>
    aeval_integerRootPolynomial_mem_mono A _ (hA k) (Finset.singleton_subset_iff.mpr hw) (by
      rw [← Finset.insert_empty, aeval_integerRootPolynomial_insert A _ _ (Finset.notMem_empty _)]
      simpa only [integerRootPolynomial, Finset.prod_empty, map_one, Module.End.one_apply] using hx)
  have top : ∀ k (s : Finset ℤ) x (b : PowerSeries CC), b • (X ^ (k + 1) : PowerSeries CC) • x ∈
      (S k).comap (Polynomial.aeval A (integerRootPolynomial CC s)) := fun k s x b =>
    k1_aeval_mem A _ (hA k) _ ((spanSupIdealColumns (cuspVectorOnLine io β ζ ρ) _).smul_mem _ (S_J _ fun r =>
      Ideal.mem_span_singleton.mpr (Dvd.intro _ rfl)))
  have k0 := key 0 {1, 0} fun w x hw hx => smul_mem_of_mem_of_smul_X_smul_mem ((S 0).comap _) x (eig 0 _ w x (by simpa using hw.symm) hx)
    fun b => by simpa using top 0 {1, 0} x b
  have k1 := key 1 {2, 1, 0} fun w x hw hx => smul_mem_of_mem_of_smul_X_smul_mem ((S 1).comap _) x (eig 1 _ w x (by simp; omega) hx)
    (smul_mem_of_mem_of_smul_X_smul_mem _ _ (eig 1 _ (w + 1) _ (by simp; omega) (by
      convert hX 1 _ hx using 1
      have e : A ((X : PowerSeries CC) • x) = powerSeriesEuler X • x + (X : PowerSeries CC) • A x := correctedConnection_smul powerSeriesEuler_mul _ _
      rw [e, powerSeriesEuler, derivative_X, mul_one]
      funext r
      simp [smul_eq_C_mul]
      ring)) fun b => by simpa only [smul_smul, pow_succ, pow_zero, one_mul] using top 1 {2, 1, 0} x b)
  have p0 : Polynomial.aeval A (integerRootPolynomial CC {0}) v0 = v1 := by simp [integerRootPolynomial, e1]
  have p1 : Polynomial.aeval A (integerRootPolynomial CC {1, 0}) v0 = v2 - v1 := by
    rw [aeval_integerRootPolynomial_insert A _ _ (by simp), p0, ← e2]; simp
  rw [aeval_integerRootPolynomial_insert A _ _ (by simp), p1, map_sub, ← e2, ← e3] at k1
  rw [p1] at k0
  refine ⟨by simpa [cL] using S_X k0, ?_⟩
  obtain ⟨g, hg⟩ := S_X k1
  refine ⟨g, 1, one_ne_zero, ?_⟩
  rw [cL]
  convert hg using 1
  funext r
  simp [smul_eq_C_mul, map_ofNat]
  ring

theorem cycle_stability_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : Stab_Cut_atEveryPrime p := cycle_stability_of_generation_atEveryPrime p (torsion_point_generation_holds_atEveryPrime p)

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
