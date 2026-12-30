import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LineEigenbases.TorsionPointData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.VanishingOrder

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Matrix AbsoluteGrothendieck.OpenSubgroupModule.Jet AbsoluteGrothendieck.W71.Sn
  AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine PowerSeries
open AbsoluteGrothendieck.L0 (shift dZ ThetaConnection onS es)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res)
noncomputable section

theorem dotProduct_correctedConnection_eq_zero {O : Type} [CommRing O] {R : ℕ} {E : O → O} {T : Matrix (Fin R) (Fin R) O} {d y : Fin R → O}
    (ha : ∀ a b, E (a + b) = E a + E b) (hm : ∀ a b, E (a * b) = E a * b + a * E b)
    (hd : ∀ r, ∑ l, T l r * d l = E (d r)) {v : Fin R → O} (hv : d ⬝ᵥ v = 0) : d ⬝ᵥ correctedConnection E T 0 d y v = 0 := by
  have h1 := map_sum (AddMonoidHom.mk' E ha) (fun r => d r * v r) Finset.univ
  rw [show ∑ r, d r * v r = 0 from hv, map_zero] at h1
  simp only [AddMonoidHom.mk'_apply, hm, ← hd, Finset.sum_mul, Finset.sum_add_distrib] at h1
  rw [show correctedConnection E T 0 d y v = fun r => E (v r) + (T *ᵥ v) r from funext fun r => by simp [correctedConnection, hv]]
  simp only [dotProduct, mulVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h1, add_comm, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

def powerSeriesEuler (g : PowerSeries CC) : PowerSeries CC := X * derivative (R := CC) g

theorem powerSeriesEuler_add (a b : PowerSeries CC) : powerSeriesEuler (a + b) = powerSeriesEuler a + powerSeriesEuler b := by rw [powerSeriesEuler, map_add, mul_add]; rfl

theorem powerSeriesEuler_mul (a b : PowerSeries CC) : powerSeriesEuler (a * b) = powerSeriesEuler a * b + a * powerSeriesEuler b := by
  simp only [powerSeriesEuler, Derivation.leibniz, smul_eq_mul]
  ring

theorem powerSeriesEuler_mem_span_X_pow (k : ℕ) : ∀ g ∈ Ideal.span {(X : PowerSeries CC) ^ (k + 1)},
    powerSeriesEuler g ∈ Ideal.span {(X : PowerSeries CC) ^ (k + 1)} := fun g hg => by
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at hg ⊢
  exact fun i hi => AbsoluteGrothendieck.W71.Js.vanishingCoeffs_X_mul_derivative (k := k) (fun j hj => hg j (by omega)) i (by omega)

theorem lineMap_sum_C_mul_log (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (a : Fin h → ℂ_[p]) :
    restrictionToSigmaHom io β (∑ j, MvPowerSeries.C (a j) * logOneAddX₂ p j) = C (∑ j, io (a j) * β (Pi.single j 1)) * X := by
  simp only [map_sum, map_mul, restrictionToSigmaHom_apply, onS_C, onS_log, Finset.sum_mul, mul_assoc]

theorem j_E {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    (hT : IsNonzeroWeightOneForm io N β) (g : padicComplexPowerSeries p h) : restrictionToSigmaHom io β (LogarithmicVectorField p N g) = powerSeriesEuler (restrictionToSigmaHom io β g) := by
  rw [LogarithmicVectorField, map_sum, powerSeriesEuler, restrictionToSigmaHom_apply io β g, onS_deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, lineMap_sum_C_mul_log, hT.2.2.2, map_add, map_one, restrictionToSigmaHom_apply, restrictionToSigmaHom_apply, onS_X]
  ring

theorem sum_mul_eq_zero_of_vecMul_eq_zero_of_fixed {io : ℂ_[p] →+* CC} {lam : Fin h → ℂ_[p]} {c : Fin h → CC} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    (hc : ∀ l, ∑ j, io (N l j) * c j = c l) (hl : vecMul lam N = 0) : ∑ j, io (lam j) * c j = 0 := by
  have h1 : ∀ j, ∑ l, io (lam l) * io (N l j) = 0 := fun j => by
    simpa [vecMul, dotProduct] using congrArg io (congrFun hl j)
  calc ∑ l, io (lam l) * c l = ∑ l, ∑ j, io (lam l) * io (N l j) * c j :=
        Finset.sum_congr rfl fun l _ => by rw [← hc l, Finset.mul_sum]; simp only [mul_assoc]
    _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.sum_mul, h1, zero_mul, Finset.sum_const_zero]

theorem smul_mem_of_mem_of_smul_X_smul_mem (W : Submodule CC (Fin R → PowerSeries CC)) (v : Fin R → PowerSeries CC) (hv : v ∈ W)
    (hX : ∀ b : PowerSeries CC, b • (X : PowerSeries CC) • v ∈ W) (b : PowerSeries CC) : b • v ∈ W := by
  rw [eq_shift_mul_X_add_const b, add_smul, mul_smul]
  refine add_mem (hX _) ?_
  rw [show (C (constantCoeff b) : PowerSeries CC) • v = constantCoeff b • v from
    funext fun r => (smul_eq_C_mul _ _).symm]
  exact W.smul_mem _ hv

theorem S_X {ρ : Fin f → Fin R → PowerSeries CC} {k : ℕ} {v : Fin R → PowerSeries CC}
    (hv : v ∈ spanSupIdealColumns ρ (Ideal.span {(X : PowerSeries CC) ^ k})) : ∃ g : Fin R → PowerSeries CC,
    v - (X ^ k : PowerSeries CC) • g ∈ Submodule.span (PowerSeries CC) (Set.range ρ) := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  choose g hg using fun r => Ideal.mem_span_singleton.mp (hz r trivial)
  exact ⟨g, by rwa [show (X ^ k : PowerSeries CC) • g = z from funext fun r => (hg r).symm, add_sub_cancel_right]⟩

theorem cycle_stability_of_generation (p : ℕ) [Fact p.Prime] (hG : Gen_Cut p) : Stab_Cut p := by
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
    have := congrArg π (sum_mul_boundaryAtTorsionPoint_eq_euler H hζ r)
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
    obtain ⟨μ, hμ⟩ := exists_correctedConnection_cusp_eq_smul H hζ (OpenSubgroupModule.lg p lam) y l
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

theorem cycle_stability_holds (p : ℕ) [Fact p.Prime] : Stab_Cut p := cycle_stability_of_generation p (torsion_point_generation_holds p)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.LineEigenbases
