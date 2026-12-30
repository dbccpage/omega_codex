import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.CocycleMinors

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}
  {μ : ℝ} {Γ : Finset CC} {ψ φ : Fin R → LeafSeriesFractionField m CC} {i : ℕ} {a : ℤ}
variable {P : ℕ → Polynomial CC} {ψ' φ' : Fin R → LeafSeriesFractionField m CC}

def connectionPolynomialTendsto (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (P : ℕ → Polynomial CC) (i : ℕ)
    (ψ φ : Fin R → LeafSeriesFractionField m CC) : Prop :=
  IsCocycleWithLocalizedMinors L r ψ ∧ IsCocycleWithLocalizedMinors L r φ ∧ ∀ j l, isNullModIdeal L.β r i fun N => mn L (L.pol (P N) ψ - φ) j l

theorem convergesModIdeal_add (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (h1 : connectionPolynomialTendsto L r P i ψ φ) (h2 : connectionPolynomialTendsto L r P i ψ' φ') :
    connectionPolynomialTendsto L r P i (ψ + ψ') (φ + φ') := by
  refine ⟨localizedMinors_add H h1.1 h2.1, localizedMinors_add H h1.2.1 h2.2.1, fun j l => ?_⟩
  simp only [pol_add_right, add_sub_add_comm, cocycleMinor_add]
  exact isNullModIdeal_add H.S.rg (h1.2.2 j l) (h2.2.2 j l)

theorem convergesModIdeal_smul_of_euler_eq_zero (H : leafPolynomialLimitHypotheses L r hh U μ Γ) {u : LeafSeriesFractionField m CC} (hu : MemLocalizationAwayS L.β r u) (hE : EulerDerivationFractionField L.w u = 0)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) : connectionPolynomialTendsto L r P i (u • ψ) (u • φ) := by
  refine ⟨localizedMinors_smul H hu h1.1, localizedMinors_smul H hu h1.2.1, fun j l => ?_⟩
  simp only [pol_smul0 L hE, ← smul_sub, cocycleMinor_smul]
  exact isNullModIdeal_const_mul H.S.rg hu (h1.2.2 j l)

theorem convergesModIdeal_C_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (c : CC) (h1 : connectionPolynomialTendsto L r P i ψ φ) :
    connectionPolynomialTendsto L r P i ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • φ) :=
  convergesModIdeal_smul_of_euler_eq_zero H (memLocalization_ik_of_holomorphic (C_mem_holomorphic H.S.rg c)) (by rw [fractionEuler_toFraction, seriesEuler_C, map_zero]) h1

theorem Nul_der (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε)
    (hψ : IsCocycleWithLocalizedMinors L r ψ) (j l : Fin R) : isNullModIdeal L.β r i fun N => mn L (L.pol (Polynomial.derivative (P N)) ψ) j l := by
  obtain ⟨D, hD0, hd⟩ := exists_bound_connectionPolynomial_apply H hψ
  exact Sm_of_scaled_bound hD0 hD fun δ N hδ h => NLeT_of_NLe (hd _ δ hδ h j l) i

theorem convergesModIdeal_s_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) : connectionPolynomialTendsto L r P i (sK m CC • ψ) (sK m CC • φ) := by
  have hs : MemLocalizationAwayS L.β r (sK m CC) := memLocalization_ik_of_holomorphic (X_mem_holomorphic H.S.rg 0)
  refine ⟨localizedMinors_smul H hs h1.1, localizedMinors_smul H hs h1.2.1, fun j l => ?_⟩
  simp only [pol_s L H.S.w0, add_sub_right_comm, ← smul_sub, cocycleMinor_add, cocycleMinor_smul]
  exact isNullModIdeal_add H.S.rg (isNullModIdeal_const_mul H.S.rg hs (h1.2.2 j l)) (Nul_der H hD h1.1 j l)

theorem convergesModIdeal_inv_s_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) : connectionPolynomialTendsto L r P i ((sK m CC)⁻¹ • ψ) ((sK m CC)⁻¹ • φ) := by
  have hs := inv_s_memLocalization H.S.rg
  have h0 := fractionCoord_ne_zero (m := m) (CC := CC)
  refine ⟨localizedMinors_smul H hs h1.1, localizedMinors_smul H hs h1.2.1, fun j l => ?_⟩
  have e : ∀ Q, L.pol Q ((sK m CC)⁻¹ • ψ) - (sK m CC)⁻¹ • φ =
      (sK m CC)⁻¹ • (L.pol Q ψ - φ - L.pol (Polynomial.derivative Q) ((sK m CC)⁻¹ • ψ)) := fun Q => by
    have := pol_s L H.S.w0 Q ((sK m CC)⁻¹ • ψ)
    rw [smul_inv_smul₀ h0] at this
    rw [this, smul_sub, smul_sub, smul_add, inv_smul_smul₀ h0]; abel
  simp only [e, cocycleMinor_smul, cocycleMinor_sub (_ - φ)]
  exact isNullModIdeal_const_mul H.S.rg hs (isNullModIdeal_sub H.S.rg (h1.2.2 j l) (Nul_der H hD (localizedMinors_smul H hs h1.1) j l))

theorem convergesModIdeal_inv_s_pow_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) (k : ℕ) : connectionPolynomialTendsto L r P i ((sK m CC)⁻¹ ^ k • ψ) ((sK m CC)⁻¹ ^ k • φ) := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ', mul_smul, mul_smul]; exact convergesModIdeal_inv_s_smul H hD ih

theorem convergesModIdeal_X_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) (j : Fin (m + 1)) :
    connectionPolynomialTendsto L r P i ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • ψ) ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • φ) := by
  refine Fin.cases (convergesModIdeal_s_smul H hD h1) (fun j => ?_) j
  obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (H.neg j)
  have h0 := fractionCoord_ne_zero (m := m) (CC := CC)
  have := convergesModIdeal_inv_s_pow_smul H hD (convergesModIdeal_smul_of_euler_eq_zero H (mul_memLocalization H.S.rg (memLocalization_ik_of_holomorphic (X_mem_holomorphic H.S.rg j.succ))
    (by simpa using s_zpow_memLocalization H.S.rg k)) (euler_X_mul_s_pow_eq_zero H.S.w0 j.succ k hk) h1) k
  rwa [smul_smul, smul_smul, show (sK m CC)⁻¹ ^ k * (ik (MvPowerSeries.X j.succ) * sK m CC ^ k) =
    ik (MvPowerSeries.X j.succ) by rw [inv_pow]; field_simp] at this

theorem convergesModIdeal_nabla (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (h1 : connectionPolynomialTendsto L r P i ψ φ) : connectionPolynomialTendsto L r P i (L.na ψ) (L.na φ) := by
  refine ⟨localizedMinors_nabla H h1.1, localizedMinors_nabla H h1.2.1, fun j l => ?_⟩
  have e : ∀ Q, L.pol Q (L.na ψ) - L.na φ = L.na (L.pol Q ψ - φ) := fun Q => by
    rw [polynomial_nabla_comm]; simp only [LeafModule₂.na, rowTheta_sub, smul_sub]
  simp only [e]
  exact nullSequence_minor_nabla H h1.2.2 j l

theorem convergesModIdeal_unique (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (h1 : connectionPolynomialTendsto L r P i ψ φ) (h2 : connectionPolynomialTendsto L r P i ψ φ') (j l : Fin R) :
    MemLocalizedIdealPower L.β r (mn L φ j l - mn L φ' j l) i := by
  refine H.n3 i _ fun ε hε => ?_
  obtain ⟨N, hN⟩ := isNullModIdeal_sub H.S.rg (h2.2.2 j l) (h1.2.2 j l) ε hε
  have := hN N le_rfl
  simp only [cocycleMinor_sub] at this
  rwa [sub_sub_sub_cancel_left] at this

theorem exists_convergesModIdeal_of_bounded_poles (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε) (hψ : IsCocycleWithLocalizedMinors L r ψ)
    (hb : ∀ N j l, MemPowerMulHolomorphicModIdeal L.β r (mn L (L.pol (P N) ψ) j l) a i) : ∃ φ, connectionPolynomialTendsto L r P i ψ φ ∧ MinorsMemPowerMulHolomorphic L r φ (a - 1 - 1) := by
  choose y hy hl using fun j => H.n4 i (a - 1) (fun N => nr L hh (L.pol (P N) ψ) j)
    (fun N => memPowerMulHolomorphicModIdeal_normalRepresentative H (hb N) j) (cauchy_nr_polynomial H hψ hP j)
  have hM := MO_pj_of_HO H hy
  refine ⟨pj L U y, ⟨hψ, ⟨(H.np y).2.1, (H.mo _).2 ⟨_, hM⟩⟩, fun j l => ?_⟩, hM⟩
  have e : ∀ N, mn L (L.pol (P N) ψ - pj L U y) j l = mn L (pj L U (nr L hh (L.pol (P N) ψ) - y)) j l :=
    fun N => by rw [← sub_eq_zero, ← cocycleMinor_sub]; exact (H.w0 _).1 (sub_proj_sub_proj_normalRepresentative_mem_W0 H (localizedMinors_polynomial H _ hψ).1 y) j l
  simp only [e]
  exact nullSequence_minor_pj H (χ := fun N => nr L hh (L.pol (P N) ψ) - y) hl j l

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
