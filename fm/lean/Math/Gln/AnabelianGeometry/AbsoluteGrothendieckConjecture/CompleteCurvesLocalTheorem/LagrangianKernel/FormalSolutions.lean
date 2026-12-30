import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.WedgeVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.JetCocycleTriviality.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality AbsoluteGrothendieck.ConstantClassPlane.InvariantFrame
open Matrix PowerSeries
noncomputable section
attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries

theorem formalSolutions_of_cube_eq_self {K : Type} [NontriviallyNormedField K] [CharZero K] {k R m : ℕ}
    (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) {P : Matrix (Fin R) (Fin R) K} (hP : P * P * P = P)
    (hT : (T.map restrictYZero).map ((RingHom.id K).comp (constantCoeff (R := K))) = P)
    (e : Fin m → Fin R → IteratedPowerSeries K) (he : ∀ i, ThP T (e i) = e i)
    (hli : LinearIndependent K (fun i => fun r => restrictYZero (e i r))) (f : Fin m → K⟦X⟧)
    (hf : ∀ r, Deg (k + 1) ((∑ i, f i • e i) r)) (j : ℕ) : j < k → ∀ i, coeff j (f i) = 0 := by
  have he0 : ∀ i r, X * derivative (R := K) (restrictYZero (e i r)) + ∑ r', (T.map restrictYZero) r r' * restrictYZero (e i r') = restrictYZero (e i r) := by
    intro i r
    have := congrArg restrictYZero (congrFun (he i) r)
    rw [ThP, map_add, restrictYZero_planeEulerOperator] at this
    refine Eq.trans ?_ this
    simp [mulVec, dotProduct, map_sum]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine Fintype.linearIndependent_iff.mp hli (fun i => coeff j (f i)) ?_
    funext r
    rw [Finset.sum_apply]
    refine congrFun (eigensection_eq_zero_of_vanish_mod_cube _ (T.map restrictYZero) hT hP 0 (fun r => ∑ i, coeff j (f i) • restrictYZero (e i r)) (fun r => ?_)
      (fun t ht r => ?_)) r
    · simp only [mulVec, dotProduct, map_sum, Derivation.map_smul, Finset.mul_sum, mul_smul_comm, map_zero, zero_mul,
        add_zero, one_mul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← smul_add, he0]
    · have := hf r t j (by omega)
      rw [co, Finset.sum_apply, map_sum, map_sum] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (f i),
        coeff_mul_eq_constantCoeff_mul_of_coeff_eq_zero _ _ _ fun s hs => ih s hs (by omega) i, restrictYZero, coeff_map, mul_comm]

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : ConstantClassModuloVectorData p h R) {k : ℕ}

theorem powerSeries_smul_eq_C_smul {K : Type} [NontriviallyNormedField K] {R : ℕ} (a : K⟦X⟧) (v : Fin R → IteratedPowerSeries K) :
    a • v = (C a : IteratedPowerSeries K) • v := funext fun r => by simp only [Pi.smul_apply, smul_eq_C_mul, smul_eq_mul]

def wedgeVanishingUpToDegree (k : ℕ) : Submodule D.K⟦X⟧ (Fin R → IteratedPowerSeries D.K) where
  carrier := {u | ∀ q, Deg k (wg D.cu u q)}
  zero_mem' := fun q => by rw [wedge_zero_right]; exact degreeVanishing_zero
  add_mem' := fun hu hv q => by rw [wedge_add_right]; exact degreeVanishing_add (hu q) (hv q)
  smul_mem' := fun a u hu q => by rw [powerSeries_smul_eq_C_smul, wedge_smul_right]; exact degreeVanishing_mul_left _ (hu q)

theorem d_smul_mem_Z {u : Fin R → IteratedPowerSeries D.K} (hu : u ∈ wedgeVanishingUpToDegree D k) (y : Fin R → IteratedPowerSeries D.K) : D.d u • y ∈ wedgeVanishingUpToDegree D k := by
  have h1 : ∀ j, Deg k (D.d u * D.cu j) := fun j => by
    rw [← wedge_cu_contraction_eq_d_mul]
    exact Finset.sum_induction _ (Deg k) (fun _ _ => degreeVanishing_add) degreeVanishing_zero fun _ _ => by
      rw [mul_comm]; exact degreeVanishing_mul_left _ (hu _)
  intro q
  have h2 := degreeVanishing_add (degreeVanishing_mul_left (y q.divNat) (h1 q.modNat)) (degreeVanishing_mul_left (-y q.modNat) (h1 q.divNat))
  convert h2 using 1
  simp only [wg, Pi.smul_apply, smul_eq_mul]; ring

theorem smul_U_mulVec_a2_mem_Z {u : Fin R → IteratedPowerSeries D.K} (hu : u ∈ wedgeVanishingUpToDegree D k) (σ : D.Γ) (t : IteratedPowerSeries D.K) :
    t • (D.U σ *ᵥ fun r => D.a2 σ (u r)) ∈ wedgeVanishingUpToDegree D k := fun q => by
  rw [wedge_smul_right, wedge_cu_action]
  exact degreeVanishing_mul_left _ (degreeVanishing_mul_left _ (Deg_mulVec _ (fun q' => degreeVanishing_coeffMapRescale _ _ (hu q')) q))

def differentialSmulLinearMap (y : Fin R → IteratedPowerSeries D.K) : (Fin R → IteratedPowerSeries D.K) →ₗ[D.K⟦X⟧] (Fin R → IteratedPowerSeries D.K) where
  toFun v := D.d v • y
  map_add' u v := by simp only [ConstantClassModuloVectorData.d, dP, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_smul]
  map_smul' a u := by rw [powerSeries_smul_eq_C_smul, powerSeries_smul_eq_C_smul, ConstantClassModuloVectorData.d, planeDifferential_smul, mul_smul]; rfl

theorem twistedCocycleJetTrivial_holds (p : ℕ) [Fact p.Prime] : twistedCocycleJetTrivial p := by
  intro h R D m e c he hli hS k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⊤, 1, inferInstance, fun _ => rfl, ?_, fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), det_one]
    exact one_ne_zero
  obtain ⟨H, hH, hH1, N, v, w, y0, Y, hv1, hv2, hv3⟩ := D.jets (k + 1)
  obtain ⟨P, hP, -, hT⟩ := exists_cube_eq_self_wedgeOperator_origin D
  have hind := formalSolutions_of_cube_eq_self (k := k) _ hP hT (fun i => wg D.cu (e i))
    (fun i => funext fun q => by simpa using (eigQ_iff_eigP_wedge_cu D 0 _).mp (he i).1 q) hli
  have hck := ck_ne_zero D
  set Z := wedgeVanishingUpToDegree D (k + 1)
  have hq : ∀ f : Fin m → D.K⟦X⟧, ∑ i, f i • Z.mkQ (e i) = 0 →
      ∀ q, Deg (k + 1) ((∑ i, f i • wg D.cu (e i)) q) := by
    intro f hf
    have h1 : ∑ i, f i • e i ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hf
    intro q
    have := h1 q
    simpa only [powerSeries_smul_eq_C_smul, wedge_sum_right, wedge_smul_right] using this
  have hz : ∀ u, wg D.cu u = 0 → u ∈ Z := fun u hu q => by rw [hu]; exact degreeVanishing_zero
  obtain ⟨S, hSd⟩ : ∃ S : ∀ σ : H, (Fin R → IteratedPowerSeries D.K) →ₛₗ[PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ)]
      (Fin R → IteratedPowerSeries D.K), ∀ σ u, S σ u = (kC (D.ck σ)⁻¹ * ex 0 (D.lg1 σ) : IteratedPowerSeries D.K) • (D.U σ *ᵥ fun r => D.a2 σ (u r)) -
        D.d ((kC (D.ck σ)⁻¹ : IteratedPowerSeries D.K) • (D.U σ *ᵥ fun r => D.a2 σ (u r))) • Y σ :=
    ⟨fun σ => twistedSemilinearMap _ (D.ck σ) (kC (D.ck σ)⁻¹ * ex 0 (D.lg1 σ)) (D.U σ) -
      (differentialSmulLinearMap D (Y σ)).comp (twistedSemilinearMap _ (D.ck σ) (kC (D.ck σ)⁻¹) (D.U σ)), fun _ _ => rfl⟩
  have hZT : Z ≤ Z.comap (thetaLinearMap D.T - differentialSmulLinearMap D y0) := fun u hu =>
    Z.sub_mem (fun q => by
      rw [show thetaLinearMap D.T u = ThP D.T u from rfl, wedge_cu_ThP]; exact degreeVanishingSubmodule_le_comap_theta _ (show _ ∈ degreeVanishingSubmodule D.K (k + 1) _ from hu) q)
      (d_smul_mem_Z D hu y0)
  have hZS : ∀ σ, Z ≤ Z.comap (S σ) := fun σ u hu => by
    rw [Submodule.mem_comap, hSd]
    exact Z.sub_mem (smul_U_mulVec_a2_mem_Z D hu _ _) (d_smul_mem_Z D (smul_U_mulVec_a2_mem_Z D hu _ _) _)
  obtain ⟨g, hg, hfix⟩ := exists_trivialising_matrix_of_eigenvector_span (Z.mapQ _ _ hZT) (G := H)
    (fun σ => MulSemiringAction.toRingHom D.Γ D.K σ) (fun σ => Z.mapQ _ (S σ) (hZS σ))
    (fun i => Z.mkQ (e i)) (fun σ => c σ) (fun l => Z.mkQ (v l)) w
    (fun i => by
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
      refine hz _ ?_
      have h1 := (he i).1
      rw [IsPlaneEigenvectorModulo, map_zero, zero_mul, add_zero, one_smul] at h1
      rw [show (thetaLinearMap D.T - differentialSmulLinearMap D y0) (e i) = ThP D.T (e i) - D.d (e i) • y0 from rfl, (he i).2, zero_smul, sub_zero]
      exact h1)
    (fun σ i => by
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine hz _ ?_
      rw [hSd, ConstantClassModuloVectorData.d, planeDifferential_smul, D.U_d, show dP _ _ _ (e i) = 0 from (he i).2, map_zero, mul_zero, zero_smul, sub_zero]
      simp only [powerSeries_smul_eq_C_smul]
      exact hS σ i)
    (fun σ l hl => by
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
      intro q
      have h1 := degreeVanishing_mul_left (kC (D.ck σ)⁻¹) (hv1 σ σ.2 l q)
      rw [← smul_eq_mul, ← Pi.smul_apply, ← wedge_smul_right, hl, pow_one, smul_sub, smul_sub, smul_smul, smul_smul,
        smul_smul, ← map_mul, inv_mul_cancel₀ (hck σ), map_one, one_smul] at h1
      rw [hSd, ConstantClassModuloVectorData.d, planeDifferential_smul, D.U_d]
      exact h1)
    (fun l => by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro q
      rw [powerSeries_smul_eq_C_smul, map_natCast]
      exact hv2 l q)
    (fun u => by
      obtain ⟨u, rfl⟩ := Z.mkQ_surjective u
      obtain ⟨x, hx⟩ := hv3 u
      refine ⟨x, ?_⟩
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      intro q
      simp only [powerSeries_smul_eq_C_smul]
      exact hx q)
    (fun f hf i => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hind f (hq f hf) 0 hk i)
  exact ⟨H, g, hH, fun h1 => hH1 (by omega), hg, fun σ hσ i l j hj => hind _ (hq _ (hfix ⟨σ, hσ⟩ l)) j hj i⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
