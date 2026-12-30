import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.DifferentialRingGradedMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {p : ℕ} [Fact p.Prime] {h R f : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem mem_span_columns_iff_exists_mulVec {A : Type} [CommRing A] (W : Matrix (Fin R) (Fin f) A) (u : Fin R → A) :
    u ∈ Submodule.span A (Set.range fun k r => W r k) ↔ ∃ a, u = W *ᵥ a := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun a => ?_
  rw [eq_comm]
  refine iff_of_eq (congrArg _ (funext fun r => ?_))
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem graded_matrix_on_line_of_gradedMatrixProjector {K : Type} [CommRing K] {s : K} {D : K →+ K} {T : Matrix (Fin R) (Fin R) K}
    {d : Matrix Unit (Fin R) K} {W : Matrix (Fin R) (Fin f) K} {x : Fin f → K} {T' e : Matrix (Fin R) (Fin R) K}
    (hI : lineProjectorData s D T d W x) (hO : gradedMatrixProjector s D T d W T' e) (β : (Fin h → ℤ_[p]) → CC) (φ : K →+* PowerSeries CC)
    (hH : ∀ k, Hol β (φ k)) (hD : ∀ k, φ (D k) = PowerSeries.derivative (R := CC) (φ k)) (hs : φ s = PowerSeries.X)
    (x' : Fin f → CC) (hx : ∀ k, φ (x k) = PowerSeries.C (x' k))
    (hv : ∀ ψ, Tors β ψ → ∃ v : K →+* CC, v s = 0 ∧ ∀ k, L0.val β ψ (φ k) = v k) :
    IsGradedKernelProjector ⊤ β (T.map φ) (fun r => φ (d () r)) (fun k r => φ (W r k)) (T'.map φ) (e.map φ) := by
  obtain ⟨⟨Z, hZ⟩, TW, eW, ⟨Q, z, A, A', sQ, k1, k2⟩, dT, de, ee, eT, ⟨Cq, bq⟩, w0, A1, A2, b1, b2, t0, d0, e0, r1, r2⟩ :=
    hO
  have thW := hI.thW
  have X0 : (PowerSeries.X : PowerSeries CC) ≠ 0 := PowerSeries.X_ne_zero
  have ms : ∀ {α γ : Type} (M : Matrix α γ K), (s • M).map φ = (PowerSeries.X : PowerSeries CC) • M.map φ :=
    fun M => Matrix.ext fun i j => by simp [hs]
  have mD : ∀ {α γ : Type} (M : Matrix α γ K), (M.map D).map φ = (M.map φ).map (PowerSeries.derivative (R := CC)) :=
    fun M => Matrix.ext fun i j => hD _
  have dv : ∀ v : Fin R → PowerSeries CC, (fun r => φ (d () r)) ⬝ᵥ v = (d.map φ *ᵥ v) () := fun _ => rfl
  have sp := mem_span_columns_iff_exists_mulVec (W.map φ)
  simp only [Matrix.map_apply] at sp
  replace TW := congrArg (·.map φ) TW; replace eW := congrArg (·.map φ) eW; replace sQ := congrArg (·.map φ) sQ
  replace k1 := congrArg (·.map φ) k1; replace k2 := congrArg (·.map φ) k2; replace dT := congrArg (·.map φ) dT
  replace de := congrArg (·.map φ) de; replace ee := congrArg (·.map φ) ee; replace eT := congrArg (·.map φ) eT
  replace bq := congrArg (·.map φ) bq; replace t0 := congrArg (·.map φ) t0; replace d0 := congrArg (·.map φ) d0
  replace e0 := congrArg (·.map φ) e0; replace r1 := congrArg (·.map φ) r1; replace r2 := congrArg (·.map φ) r2
  replace thW := congrArg (·.map φ) thW
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add φ), Matrix.map_sub _ (map_sub φ), ms, mD,
    Matrix.map_zero _ (map_zero φ), Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.diagonal_map (map_zero φ), hx]
    at TW eW sQ k1 k2 dT de ee eT bq t0 d0 e0 r1 r2 thW
  have can : ∀ (c : PowerSeries CC) (u u' : Fin R → PowerSeries CC), c ≠ 0 → c • u = c • u' → u = u' :=
    fun c u u' hc h => smul_right_injective _ hc h
  have cl : ∀ (M : Matrix (Fin R) (Fin R) (PowerSeries CC)) (B : Matrix (Fin f) (Fin R) K) (b : Matrix Unit (Fin R) K),
      M = W.map φ * B.map φ + w0.map φ * b.map φ → ∀ j, ∃ (a : Fin f → PowerSeries CC) (c : PowerSeries CC),
        (∀ k, Hol β (a k)) ∧ Hol β c ∧ (fun i => M i j) = ∑ k, a k • (fun r => φ (W r k)) + c • fun r => φ (w0 r ()) :=
    fun M B b hM j => ⟨fun k => φ (B k j), φ (b () j), fun _ => hH _, hH _, funext fun i => by
      simp [hM, Matrix.mul_apply, mul_comm]⟩
  refine ⟨fun _ _ _ => trivial, ?_, fun v hv => ?_, fun v => ?_, fun ψ hψ => ?_, fun i j => ⟨hH _, hH _⟩, ee,
    fun v => ?_, ⟨Cq.map φ, fun _ _ => hH _, bq⟩, x', fun r => φ (w0 r ()), fun k => ⟨fun _ => hH _, fun i => ?_⟩,
    ⟨fun _ => hH _, fun i => ?_⟩, ?_, ?_, fun j => ⟨cl _ _ _ r1 j, cl _ _ _ r2 j⟩⟩
  · rintro v ⟨c, hc, hv⟩
    obtain ⟨a, ha⟩ := (sp _).1 hv
    refine ⟨can c _ _ hc ?_, can c _ _ hc ?_⟩
    · rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ha, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, TW]
    · rw [← Matrix.mulVec_smul, ha, Matrix.mulVec_mulVec, eW, Matrix.zero_mulVec, smul_zero]
  · have h1 : d.map φ *ᵥ v = 0 := funext fun _ => hv
    have h2 : (1 - Q.map φ) *ᵥ v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self]
      refine can _ _ _ X0 ?_
      rw [← Matrix.smul_mulVec, sQ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, smul_zero]
    refine ⟨(sp _).2 ⟨A.map φ *ᵥ v, ?_⟩, _, X0, (sp _).2 ⟨A'.map φ *ᵥ v, ?_⟩⟩
    · rw [Matrix.mulVec_mulVec, ← k1, ← Matrix.mulVec_mulVec, h2, Matrix.sub_mulVec]
    · rw [Matrix.mulVec_mulVec, ← k2, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.sub_mulVec,
        Matrix.one_mulVec]
  · rw [dv, dv, dv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dT, de, Matrix.zero_mulVec]
    exact ⟨rfl, rfl⟩
  · obtain ⟨v, v0, hv⟩ := hv ψ hψ
    have e1 : ∀ M : Matrix (Fin R) (Fin R) K, (M.map φ).map (L0.val β ψ) = v.mapMatrix M := fun M =>
      Matrix.ext fun _ _ => hv _
    have e2 : v.mapMatrix (s • Z) = 0 := Matrix.ext fun i j => by simp [v0]
    rw [e1, e1, eq_add_of_sub_eq hZ, map_add, e2, zero_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat,
      map_ofNat, Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat]
  · funext i
    have := congrFun (congrArg (· *ᵥ v) eT) i
    simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at this
    have e1 : ThetaConnection (T'.map φ) v = (PowerSeries.X : PowerSeries CC) • (fun r => PowerSeries.derivative (R := CC) (v r)) +
      T'.map φ *ᵥ v := rfl
    rw [e1, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, this, ThetaConnection, ← add_assoc]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, Matrix.map_apply,
      ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  · rw [← TW] at thW
    have := congrFun (congrFun thW i) k
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_diagonal] at this
    exact this.trans (by simp only [Matrix.map_apply, smul_eq_mul]; ring)
  · exact (congrFun (congrFun t0 i) ()).trans (by simp)
  · exact (congrFun (congrFun d0 ()) ()).trans (by simp)
  · exact funext fun i => congrFun (congrFun e0 i) ()

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
