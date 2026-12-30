import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ChangeOfSection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistedJetStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.GaloisSpanningFamily

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.W71.Js
  Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twistedActionsDiscIdentity_of_jets_atEveryPrime (hJ : ThetaEigenvalueOnJetsAtEveryPrime p) (hT : ThetaOnTwistedJetsAtEveryPrime p) : TwistedActionsDiscIdentityAtEveryPrime p := by
  intro hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 h3 t u hL
  classical
  obtain ⟨a0, hT'⟩ := hT hp d e act c up hB.1 H y a hH h3 t u hL
  refine ⟨a0, fun v hv hδ i => ?_⟩
  let m := MvPowerSeries.map (σ := Fin (d + 1 + e)) (GaussFieldAbelConverse.zc p)
  let dz : Fin R → padicIntMvPowerSeries p (d + 1 + e) := fun r => th p (δ r) - 1
  let D : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun r => m (dz r)
  set α := ∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l with hα
  let Z : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) := T' - T - α • 1
  have hV : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) σ x,
      semilinearVectorAction₂ p act W σ x = (W σ).map m *ᵥ fun r => jetInertiaActionRingHom act σ (x r) := fun W σ x => by
    simp only [semilinearVectorAction₂, cocycleOverPadicComplex, rankOneBaseCp_iota_eq_zc, jetInertiaActionRingHom_apply, m]
  have hVm : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) σ x,
      semilinearVectorAction₂ p act W σ (fun r => m (x r)) = fun r => m (auxiliaryActionDatum p act W σ x r) := fun W σ x => by
    rw [hV]
    funext r
    simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, m, actH_map]
  have e1 : ∀ σ ∈ H, ∀ x, jetInertiaActionRingHom act σ (x ⬝ᵥ D) = semilinearVectorAction₂ p act U σ x ⬝ᵥ D := fun σ hσ x => by
    have h4 : ∀ r, jetInertiaActionRingHom act σ (D r) = ∑ l, m (U σ l r) * D l := fun r => by
      have h5 := congrArg m (h1 σ hσ (Pi.single r 1))
      rw [OpenGroupFoxCalculus.omv_single_eq_column, show dZ p δ (Pi.single r 1) = dz r by simp [dZ, dz, Pi.single_apply]] at h5
      rw [actH_map, ← h5, dZ, map_sum]
      exact Finset.sum_congr rfl fun l _ => map_mul _ _ _
    rw [hV]
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, h4, Finset.mul_sum, Finset.sum_mul, Matrix.map_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsm : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) σ
      (f : padicComplexPowerSeries p (d + 1 + e)) x, semilinearVectorAction₂ p act W σ (f • x) =
      jetInertiaActionRingHom act σ f • semilinearVectorAction₂ p act W σ x := fun W σ f x => by
    rw [hV, hV, ← mulVec_smul]
    exact congrArg _ (funext fun r => map_mul _ _ _)
  have hsum : ∀ (W : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) σ
      (x : Fin R → Fin R → padicComplexPowerSeries p (d + 1 + e)), semilinearVectorAction₂ p act W σ (∑ r, x r) =
      ∑ r, semilinearVectorAction₂ p act W σ (x r) := fun W σ x => by
    simp only [hV, ← mulVec_sum]
    exact congrArg _ (funext fun r => by simp)
  have e2 : ∀ σ ∈ H, ∀ x x', semilinearVectorAction₂ p act U' σ (koszulContraction D x x') =
      m (th p (y σ)) • semilinearVectorAction₂ p act U σ (koszulContraction D x x') := fun σ hσ x x' => by
    rw [kos_exp]
    simp only [hsum, hsm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    have h4 : koszulContraction D (Pi.single r 1) (Pi.single l 1) = fun q => m (koszulContraction dz (Pi.single r 1) (Pi.single l 1) q) :=
      funext fun q => by simp [koszulContraction, D, Pi.single_apply, apply_ite m]
    rw [h4, hVm, hVm, h2 σ hσ _ (show koszulContraction dz _ _ ⬝ᵥ dz = 0 by simp [koszulContraction, mul_comm]), smul_comm]
    exact congrArg _ (funext fun q => map_mul _ _ _)
  have e3 : ∀ σ ∈ H, ∀ x x', semilinearVectorAction₂ p act U σ (koszulContraction D x x') =
      koszulContraction D (semilinearVectorAction₂ p act U σ x) (semilinearVectorAction₂ p act U σ x') := fun σ hσ x x' => by
    rw [koszulContraction, koszulContraction, ← e1 σ hσ, ← e1 σ hσ, ← hsm, ← hsm, hV, hV, hV, ← mulVec_sub]
    exact congrArg _ (funext fun r => map_sub _ _ _)
  have hZ : ∀ r l, Z *ᵥ koszulContraction D (Pi.single r 1) (Pi.single l 1) = 0 := fun r l => funext fun i =>
    MvPowerSeries.ext fun I => by
    obtain ⟨Hz, N, M, w, hHz, -, g1, -, g3⟩ := galois_exists_pure_weight_family_spanning_jets_atEveryPrime hp hB (multiIndexTotalDegree I)
    set k := multiIndexTotalDegree I
    obtain ⟨μ, hμ⟩ := g3 (Pi.single r 1)
    obtain ⟨ν, hν⟩ := g3 (Pi.single l 1)
    refine (kos_span (orderGtIdeal _ k) D Z M (fun l l' i => ?_) hμ hν i I le_rfl).trans (map_zero _).symm
    have h4 : ∀ σ ∈ H ⊓ Hz, ∀ r, semilinearVectorAction₂ p act U σ (koszulContraction D (M l) (M l')) r -
        MvPowerSeries.C (chi p (σ : padicAbsGaloisGroup p) ^ ((w l + w l' : ℕ) : ℤ)) * koszulContraction D (M l) (M l') r ∈ orderGtIdeal _ k :=
      fun σ hσ r => by
      have h5 := fun l r => (Ideal.Quotient.eq (I := orderGtIdeal _ k)).mpr (g1 σ hσ.2 l r)
      rw [← Ideal.Quotient.eq, e3 σ hσ.1, zpow_natCast, pow_add]
      simp only [koszulContraction, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, h5,
        mul_assoc, ← Finset.mul_sum]
      ring
    intro J hJ'
    have h6 := hJ hp d e R act c up U T hB (H ⊓ Hz) (koszulContraction D (M l) (M l')) ((w l + w l' : ℕ) : ℤ) k (hH.inter hHz)
      (fun σ hσ r I hI => by
        have := h4 σ hσ r I hI
        rwa [map_sub, MvPowerSeries.coeff_C_mul, sub_eq_zero] at this) t u hL i J hJ'
    have h7 := hT' R U' T' hB' (H ⊓ Hz) (koszulContraction D (M l) (M l')) ((w l + w l' : ℕ) : ℤ) k (hH.inter hHz)
      (fun σ hσ r I hI => by
        have := (orderGtIdeal _ k).mul_mem_left (m (th p (y σ))) (h4 σ hσ r) I hI
        rw [mul_sub, map_sub, mul_left_comm, MvPowerSeries.coeff_C_mul, sub_eq_zero] at this
        rw [e2 σ hσ.1]
        exact this) i J hJ'
    rw [add_assoc (MvPowerSeries.C _), ← hα, add_mul, map_add, map_add, MvPowerSeries.coeff_C_mul] at h7
    rw [map_add] at h6
    simp only [Z, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
    linear_combination h7 - h6
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hδ
  have hD : D r ≠ 0 := fun h0 => hr (funext fun q => by
    let β : (Fin (d + 1 + e) → ℤ_[p]) → ℂ_[p] := fun b => GaussFieldAbelConverse.zc p (b q)
    have hβ : ∀ b, β b = ∑ i, RingHom.id _ (GaussFieldAbelConverse.zc p (b i)) * β (Pi.single i 1) := fun b => by
      simp [β, Pi.single_apply, apply_ite]
    have h4 := onZ_th_eq_es₂ hβ (δ r)
    have h5 : m (th p (δ r)) = 1 := sub_eq_zero.mp (by rw [← map_one m, ← map_sub]; exact h0)
    rw [onZ, h5, onS_one] at h4
    have h6 := eigensection_derivative_es (β (δ r))
    rw [← h4] at h6
    have h7 : GaussFieldAbelConverse.zc p (δ r q) = 0 := by simpa using h6.symm
    exact norm_eq_zero.mp (by rw [← GaussFieldAbelConverse.GaloisRestriction.norm_zc₂, h7, norm_zero]))
  have h8 := congrFun (kos_kill hZ hD (v := v) (by simpa [dotProduct, D, dz, m] using hv)) i
  simp only [Z, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h8
  linear_combination h8

theorem twistedActionsComparison_of_discIdentity_atEveryPrime (hO : RestrictionToSigmaRingHom p) (hS : TwistedActionsDiscIdentityAtEveryPrime p) : SenOperatorChangeOfSectionAtEveryPrime p := by
  intro hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 h3 CC _ _ io t ⟨r0, hr0⟩ w hw i
  obtain ⟨_, _, _, _, -, hSen⟩ := hB.2
  obtain ⟨th0, u, hL⟩ := hSen.2.2.2.2.1
  obtain ⟨a0, h4⟩ := hS hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 h3 th0 u hL
  obtain ⟨⟨j, hj, hjC⟩, -, hlin, hE⟩ := hO d e c up CC io t
  obtain ⟨j1, j2, -⟩ := hE act th0 u hB.1 hL
  have hl := hlin hB.1.2.2.1
  let D : Fin R → padicComplexPowerSeries p (d + 1 + e) := fun r => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)) - 1
  have hD : ∀ r, j (D r) = es (beta p io t c (δ r)) - 1 := fun r => by
    rw [map_sub, map_one, hj]
    exact congrArg (· - 1) (onZ_th_eq_es₂ hl _)
  have hδ : δ ≠ 0 := fun h0 => hr0 (by rw [h0]; exact (pointMap_padicInt_linear hl).1)
  let Z : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)) := T' - T -
    (∑ j, MvPowerSeries.C (a j) * th0 j + ∑ l, MvPowerSeries.C (a0 l) * u l) • 1
  have hZ : ∀ r l, Z.map j *ᵥ koszulContraction (fun r => j (D r)) (Pi.single r 1) (Pi.single l 1) = 0 := fun r l => by
    funext q
    have h5 : (Z *ᵥ koszulContraction D (Pi.single r 1) (Pi.single l 1)) q = 0 := by
      have := h4 (koszulContraction D (Pi.single r 1) (Pi.single l 1))
        (show koszulContraction D _ _ ⬝ᵥ D = 0 by simp [koszulContraction, mul_comm]) hδ q
      simp only [Z, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination this
    have h6 := congrArg j h5
    rw [map_zero, RingHom.map_mulVec] at h6
    refine Eq.trans (congrFun (congrArg _ (funext fun s => ?_)) q) h6
    simp [koszulContraction, Pi.single_apply, apply_ite j]
  have h7 : j (D r0) ≠ 0 := fun h0 => by
    rw [hD] at h0
    have h8 := eigensection_derivative_es (beta p io t c (δ r0))
    rw [sub_eq_zero.mp h0] at h8
    exact hr0 (by simpa using h8.symm)
  have h9 := congrFun (kos_kill hZ h7 (v := w) (by simp only [dotProduct, hD]; exact hw)) i
  have e1 : Z.map j = T'.map (onS io (beta p io t c)) - T.map (onS io (beta p io t c)) -
      (PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X : PowerSeries CC) • 1 := Matrix.ext fun r l => by
    simp only [Z, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, map_add,
      map_sum, hjC, Matrix.one_apply, apply_ite j, map_one, map_zero]
    simp only [hj, j1, j2, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1] at h9
  simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h9
  simp only [ThetaConnection]
  linear_combination h9

end

end AbsoluteGrothendieck.W71.Ch
