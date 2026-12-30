import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.LineFamilies
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.TorsionPointFibres

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}
  {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem graded_matrix_family_of_lines_atEveryPrime (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) {io : ℂ_[p] →+* CC} {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) {I : Type}
    (β : I → (Fin h → ℤ_[p]) → CC) (hβ : ∀ t, IsNonzeroWeightOneForm io N (β t)) (i0 : Fin h) (h0 : ∀ t, β t (Pi.single i0 1) ≠ 0)
    (K : Subring (I → PowerSeries CC)) (kH : ∀ g ∈ K, ∀ t, Hol (β t) (g t))
    (kS : ∀ g, ConvergesOnOpenPolydisc₂ p g → (fun t => onS io (β t) g) ∈ K) (kX : (fun _ => PowerSeries.X) ∈ K)
    (kC : ∀ a, (fun t => PowerSeries.C (β t a)) ∈ K)
    (kI : ∀ a, (∀ t, β t a ≠ 0) → (fun t => PowerSeries.C (β t a)⁻¹) ∈ K)
    (kD : ∀ g ∈ K, (fun t => PowerSeries.derivative (R := CC) (g t)) ∈ K)
    (kV : ∀ g : I → PowerSeries CC, (∀ t, Hol (β t) (g t)) → (fun t => PowerSeries.X * g t) ∈ K → g ∈ K) :
    ∃ T' e : I → Matrix (Fin R) (Fin R) (PowerSeries CC), (∀ i j, (fun t => T' t i j) ∈ K) ∧
      ∀ t, IsGradedKernelProjector ⊤ (β t) (T.map (res p io (β t) ζ)) (dL io (β t) ζ δ) (cuspVectorOnLine io (β t) ζ ρ) (T' t) (e t) := by
  have F := fun t => W71.Fn.fn_fun CC io h (β t) (hβ t).1 (hβ t).2.1
  let φ : I → K →+* PowerSeries CC := fun t => (Pi.evalRingHom _ t).comp K.subtype
  have ext : ∀ a b : K, (∀ t, φ t a = φ t b) → a = b := fun a b hab => Subtype.ext (funext hab)
  let r : openDiscConvergentSubring p h →+* K := (Pi.ringHom fun t => pjR io (β t) hζ).codRestrict K fun g => by
    have := kS _ (shift_H hζ g.2)
    have e : (Pi.ringHom fun t => pjR io (β t) hζ) g = fun t => onS io (β t) (shift p ζ g) :=
      funext fun t => lineRestriction_apply io (β t) hζ g
    rwa [e]
  have hr : ∀ t g, φ t (r g) = pjR io (β t) hζ g := fun _ _ => rfl
  let s : K := ⟨_, kX⟩
  have hs : ∀ t, φ t s = PowerSeries.X := fun _ => rfl
  let D : K →+ K := AddMonoidHom.mk' (fun g => ⟨_, kD g.1 g.2⟩) fun a b => ext _ _ fun t =>
    map_add (PowerSeries.derivative (R := CC)) (φ t a) (φ t b)
  have hD : ∀ t g, φ t (D g) = PowerSeries.derivative (R := CC) (φ t g) := fun _ _ => rfl
  have hH : ∀ t g, Hol (β t) (φ t g) := fun t g => kH g.1 g.2 t
  have hv : ∀ t ψ, Tors (β t) ψ → ∃ v : K →+* CC, v s = 0 ∧ ∀ k, L0.val (β t) ψ (φ t k) = v k := fun t ψ hψ => by
    obtain ⟨-, -, v1, v2, v3, -⟩ := (F t).2.1 ψ hψ
    exact ⟨⟨⟨⟨fun k => L0.val (β t) ψ (φ t k), by simpa using v2 1⟩, fun a b => by
      simpa only [map_mul] using (v1 _ _ (hH t a) (hH t b)).2⟩, by simpa using v2 0, fun a b => by
      simpa only [map_add] using (v1 _ _ (hH t a) (hH t b)).1⟩, v3, fun _ => rfl⟩
  have hv' : ∀ t ψ, Tors (β t) ψ → ∃ (v : K →+* CC) (η : Fin h → ℂ_[p]) (hη : IsPrimePowerTorsionPoint p η), v s = 0 ∧
      (∀ k, L0.val (β t) ψ (φ t k) = v k) ∧ ∀ {α γ : Type} (M : Matrix α γ (openDiscConvergentSubring p h)),
        (M.map r).map v = (M.map (pjE hη)).map io := fun t ψ hψ => by
    obtain ⟨v, v0, v1⟩ := hv t ψ hψ
    obtain ⟨η, hη, e⟩ := exists_value_lineRestriction_eq_torsionEval io (β t) hζ (hβ t).1 (hβ t).2.1 hψ
    exact ⟨v, η, hη, v0, v1, fun M => Matrix.ext fun i j => (v1 _).symm.trans (e _)⟩
  have dv : ∀ {α γ : Type} (M : Matrix α γ K), (∀ t ψ, Tors (β t) ψ → ∀ i j, L0.val (β t) ψ (φ t (M i j)) = 0) →
      matrixDivisibleBy s M := fun M hM => by
    choose g hg hg' using fun i j t => (F t).2.2.2.2.2.1 _ (hH t (M i j)) fun ψ hψ => hM t ψ hψ i j
    refine ⟨Matrix.of fun i j => ⟨g i j, kV _ (hg i j) ?_⟩, Matrix.ext fun i j => ext _ _ fun t => hg' i j t⟩
    exact (funext fun t => hg' i j t : (M i j).1 = _) ▸ (M i j).2
  have dv' : ∀ {α γ : Type} (M : Matrix α γ (openDiscConvergentSubring p h)), (∀ (η : Fin h → ℂ_[p]) (hη : IsPrimePowerTorsionPoint p η),
      M.map (pjE hη) = 0) → matrixDivisibleBy s (M.map r) := fun M hM => dv _ fun t ψ hψ i j => by
    obtain ⟨v, η, hη, -, v1, v2⟩ := hv' t ψ hψ
    have := congrFun (congrFun (v2 M) i) j
    rw [hM] at this
    rw [v1]; simpa using this
  have rE : ∀ {α γ : Type} (M : Matrix α γ (openDiscConvergentSubring p h)), (M.map (eulerOnConvergentSeries N)).map r = s • (M.map r).map D :=
    fun M => Matrix.ext fun i j => ext _ _ fun t => lineRestriction_eulerOnConvergentSeries io (β t) hζ (hβ t) _
  have ms : ∀ {α γ : Type} (u : openDiscConvergentSubring p h) (M : Matrix α γ (openDiscConvergentSubring p h)), (u • M).map r = r u • M.map r :=
    fun u M => Matrix.ext fun i j => map_mul r u (M i j)
  obtain ⟨u, y, y0, Λ, Λ2, e1, e2, e3, e4⟩ := exists_cusp_generalized_inverse_at_torsion H.δ_span H.ρ_uni i0
  obtain ⟨a, ha⟩ := theta_cuspVectorMatrix_eq_atEveryPrime H
  let c : K := ⟨_, kI _ h0⟩
  have hc : c * r (convergentLogOneAddVariable i0) = s := ext _ _ fun t => by
    rw [map_mul, hr, lineRestriction_convergentLogOneAddVariable, hs, ← mul_assoc]
    show PowerSeries.C _ * _ * _ = _
    rw [← map_mul, inv_mul_cancel₀ (h0 t), map_one, one_mul]
  let x : Fin f → K := fun k => ∑ j, r (convergentConstantHom (a k j)) * ⟨_, kC (Pi.single j 1)⟩
  have hx : ∀ t k, φ t (x k) = PowerSeries.C (∑ j, io (a k j) * β t (Pi.single j 1)) := fun t k => by
    simp only [x, map_sum, map_mul, hr, lineRestriction_convergentConstantHom]; rfl
  have m1 : ∀ {α : Type} [DecidableEq α], (1 : Matrix α α (openDiscConvergentSubring p h)).map r = 1 :=
    Matrix.map_one _ (map_zero r) (map_one r)
  have hI : lineProjectorData s D ((convergentConnectionMatrixAtEveryPrime H).map r) ((boundaryRowMatrix δ).map r) ((cuspVectorMatrix ρ).map r) x := by
    refine ⟨fun a ha => ext _ _ fun t => ?_, fun a b => ext _ _ fun t => ?_, ext _ _ fun t => ?_, ?_, ?_, ?_,
      r u, y.map r, c • y0.map r, Λ.map r, c • Λ2.map r, ?_, ?_, ?_, ?_, ?_, fun M hM => dv _ fun t ψ hψ i j => ?_⟩
    · have := congrArg (φ t) ha
      rw [map_mul, hs, map_zero] at this
      rw [map_zero]; exact (mul_eq_zero.1 this).resolve_left PowerSeries.X_ne_zero
    · simp only [hD, map_mul, map_add, Derivation.leibniz, smul_eq_mul]; ring
    · rw [hD, hs, map_one, PowerSeries.derivative_X]
    · rw [← Matrix.map_mul, boundaryRowMatrix_mul_cuspVectorMatrix_atEveryPrime H, Matrix.map_zero _ (map_zero r)]
    · rw [← Matrix.map_mul, boundaryRowMatrix_mul_convergentConnectionMatrix_atEveryPrime H, rE]
    · rw [← rE, ← Matrix.map_mul, ← Matrix.map_add _ (map_add r), ha, Matrix.map_add _ (map_add r), Matrix.map_mul,
        Matrix.diagonal_map (map_zero r), ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 3
      funext k
      refine ext _ _ fun t => ?_
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, hx, hs, map_sum, hr, lineRestriction_convergentConstantHom, lineRestriction_convergentLogOneAddVariable, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [← Matrix.map_mul, e1, ms, m1, map_sub, map_one]
    · rw [Matrix.mul_smul, ← Matrix.map_mul, e2, ms, m1, smul_smul, hc]
    · rw [← ms]; exact dv' _ fun η hη => (e4 η hη).1
    · rw [Matrix.smul_mul, ← Matrix.map_mul, e3, ms, m1, smul_smul, hc]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub r)]
      exact dv' _ fun η hη => (e4 η hη).2
    · obtain ⟨v, η, hη, v0, v1, v2⟩ := hv' t ψ hψ
      obtain ⟨z, hz⟩ := hM
      have h1 := (e4 η hη).2
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, sub_eq_zero] at h1
      obtain ⟨c, hc⟩ := torsion_fibre_sq_sub_eq_mul_boundaryRowMatrix_atEveryPrime H hη _ h1.symm
      replace hc := congrArg (·.map io) hc
      replace hz := congrArg (·.map v) hz
      have z0 : (s • z).map v = 0 := Matrix.ext fun i j => by simp [v0]
      simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero io) (map_one io), ← v2,
        z0] at hc hz
      have : ((1 - (cuspVectorMatrix ρ).map r * Λ.map r) * (((convergentConnectionMatrixAtEveryPrime H).map r * (convergentConnectionMatrixAtEveryPrime H).map r - (convergentConnectionMatrixAtEveryPrime H).map r) * M)).map v = 0 := by
        simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero v) (map_one v)]
        rw [← mul_assoc, hc, Matrix.mul_assoc, hz, Matrix.mul_zero]
      rw [v1]; exact congrFun (congrFun this i) j
  obtain ⟨T', e, hO⟩ := exists_gradedMatrixProjector hI
  refine ⟨fun t => T'.map (φ t), fun t => e.map (φ t), fun i j => (T' i j).2, fun t => ?_⟩
  have := graded_matrix_on_line_of_gradedMatrixProjector hI hO (β t) (φ t) (hH t) (hD t) (hs t) _ (hx t) (hv t)
  convert this using 1
  · exact Matrix.ext fun i j => (lineRestriction_apply io (β t) hζ (convergentConnectionMatrixAtEveryPrime H i j)).symm
  · exact funext fun r => (lineRestriction_boundaryRowMatrix io (β t) hζ δ r).symm
  · exact funext fun k => funext fun r => (lineRestriction_cuspVectorMatrix io (β t) hζ ρ k r).symm

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
