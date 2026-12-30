import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.BoundedPoles.LimitsModuloIdeals

set_option autoImplicit false

namespace AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}
  {μ : ℝ} {Γ : Finset CC} {ψ φ : Fin R → LeafSeriesFractionField m CC} {i : ℕ} {a : ℤ}
variable {P : ℕ → Polynomial CC} {q a0 : ℕ} {Φ : (Fin R → LeafSeriesFractionField m CC) → Fin q → LeafSeriesFractionField m CC}

structure leafHorizontalCoordinateMap (L : LeafModule₂ p CC m h R f) (r : Fin (m + 1) → ℝ) (Φ : (Fin R → LeafSeriesFractionField m CC) → Fin q → LeafSeriesFractionField m CC) (a0 : ℕ) :
    Prop where
  add : ∀ ψ φ, IsCocycleWithLocalizedMinors L r ψ → IsCocycleWithLocalizedMinors L r φ → Φ (ψ + φ) = Φ ψ + Φ φ
  lin : ∀ ψ, IsCocycleWithLocalizedMinors L r ψ →
    (∀ c : CC, Φ ((ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.C c) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ j, Φ ((ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • ψ) = (ik (MvPowerSeries.X j) : LeafSeriesFractionField m CC) • Φ ψ) ∧
    (∀ k, Φ (L.na ψ) k = (sK m CC)⁻¹ * EulerDerivationFractionField L.w (Φ ψ k)) ∧
    ∀ (a : ℤ) (i : ℕ), ((∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) a i) → ∀ k, Ord (Φ ψ k) (a - a0) i) ∧
      ((∀ k, Ord (Φ ψ k) a i) → ∀ j l, MemPowerMulHolomorphicModIdeal L.β r (mn L ψ j l) (a - a0) i)
  den : ∀ (n : ℤ) (i : ℕ) (k : Fin q), ∃ y, IsCocycleWithLocalizedMinors L r y ∧ ∀ l, Ord (Φ y l - if l = k then 1 else 0) n i

theorem horizontalCoordinates_inv_s_smul (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hψ : IsCocycleWithLocalizedMinors L r ψ) :
    Φ ((sK m CC)⁻¹ • ψ) = (sK m CC)⁻¹ • Φ ψ := by
  have h0 := fractionCoord_ne_zero (m := m) (CC := CC)
  have := (F.lin _ (localizedMinors_smul H (inv_s_memLocalization H.S.rg) hψ)).2.1 0
  rw [← fractionCoord_eq_algebraMap_X, smul_inv_smul₀ h0] at this
  rw [this, inv_smul_smul₀ h0]

theorem exists_ord_horizontalCoordinates (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hψ : IsCocycleWithLocalizedMinors L r ψ) (i : ℕ) :
    ∃ a, ∀ k, Ord (Φ ψ k) a i := by
  obtain ⟨a, ha⟩ := (H.mo ψ).1 hψ.2
  exact ⟨_, ((F.lin ψ hψ).2.2.2 a i).1 fun j l => memPowerMulHolomorphicModIdeal_of_memPowerMulHolomorphic (ha j l) i⟩

theorem Mr_and_Van_nabla (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hψ : IsCocycleWithLocalizedMinors L r ψ ∧ ∀ k, Van L.w (Φ ψ k) 0 i) :
    IsCocycleWithLocalizedMinors L r (L.na ψ) ∧ ∀ k, Van L.w (Φ (L.na ψ) k) 0 i :=
  ⟨localizedMinors_nabla H hψ.1, fun k => by rw [(F.lin ψ hψ.1).2.2.1]; exact Van_der H.S.w0 (hψ.2 k)⟩

theorem exists_polynomialLimit_minorsMemPowerMulHolomorphic (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε)
    (hψ : IsCocycleWithLocalizedMinors L r ψ ∧ ∀ k, Van L.w (Φ ψ k) 0 i) : ∃ φ, connectionPolynomialTendsto L r P i ψ φ ∧ MinorsMemPowerMulHolomorphic L r φ (0 - a0 - 1 - 1) := by
  refine exists_convergesModIdeal_of_bounded_poles H hP hψ.1 fun N => ?_
  have := boundedPoles_pol_closed L (fun ψ => IsCocycleWithLocalizedMinors L r ψ ∧ ∀ k, Van L.w (Φ ψ k) 0 i)
    (fun ψ φ h1 h2 => ⟨localizedMinors_add H h1.1 h2.1, fun k => by
      rw [F.add _ _ h1.1 h2.1]; exact weightVanishing_add H.S.w0 (h1.2 k) (h2.2 k)⟩)
    (fun c ψ h1 => ⟨localizedMinors_smul H (memLocalization_ik_of_holomorphic (C_mem_holomorphic H.S.rg c)) h1.1, fun k => by
      rw [(F.lin _ h1.1).1]; exact weightVanishing_C_mul c (h1.2 k)⟩) (fun _ => Mr_and_Van_nabla H F) (P N) ψ hψ
  exact ((F.lin _ this.1).2.2.2 0 i).2 fun k => Ord_of_Van H.S.w0 H.neg (this.2 k)

theorem exists_connectionPolynomialTendsto (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε)
    (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε) (hψ : IsCocycleWithLocalizedMinors L r ψ) (i : ℕ) :
    ∃ φ, connectionPolynomialTendsto L r P i ψ φ := by
  obtain ⟨a, ha⟩ := exists_ord_horizontalCoordinates H F hψ i
  obtain ⟨b, hb⟩ := exists_nat_neg_le_weight_succ L.w
  have h0 := fractionCoord_ne_zero (m := m) (CC := CC)
  have h1 : ∀ c : ℕ, IsCocycleWithLocalizedMinors L r (sK m CC ^ c • ψ) ∧ ∀ k, Van L.w (Φ (sK m CC ^ c • ψ) k) (a - b * i + c) i := by
    intro c
    induction c with
    | zero => simpa using ⟨hψ, fun k => Van_of_Ord H.S.w0 hb (ha k)⟩
    | succ c ih =>
      rw [pow_succ', mul_smul]
      refine ⟨localizedMinors_smul H (memLocalization_ik_of_holomorphic (X_mem_holomorphic H.S.rg 0)) ih.1, fun k => ?_⟩
      have h2 := Van_zpow_mul H.S.w0 1 (ih.2 k)
      rw [zpow_one, add_assoc] at h2
      have h3 : Φ (sK m CC • sK m CC ^ c • ψ) = sK m CC • Φ (sK m CC ^ c • ψ) := (F.lin _ ih.1).2.1 0
      rw [h3]; push_cast; exact h2
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 0 ≤ a - b * i + c := ⟨(a - b * i).natAbs, by omega⟩
  obtain ⟨φ, hφ, -⟩ := exists_polynomialLimit_minorsMemPowerMulHolomorphic H F hP ⟨(h1 c).1, fun k => weightVanishing_of_le ((h1 c).2 k) hc⟩
  have := convergesModIdeal_inv_s_pow_smul H hD hφ c
  rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ h0)] at this
  exact ⟨_, this⟩

theorem Van_of_convergesModIdeal (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0) (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε)
    (h1 : connectionPolynomialTendsto L r P i ψ φ) (hψ : ∀ k, Van L.w (Φ ψ k) 0 i) (k : Fin q) : Van L.w (Φ φ k) 0 i := by
  have h2 : ∀ n : ℕ, connectionPolynomialTendsto L r P i (L.na^[n] ψ) (L.na^[n] φ) ∧ ∀ k, Van L.w (Φ (L.na^[n] ψ) k) 0 i := by
    intro n
    induction n with
    | zero => exact ⟨h1, hψ⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨convergesModIdeal_nabla H ih.1, (Mr_and_Van_nabla H F ⟨ih.1.1, ih.2⟩).2⟩
  refine Van_of_der H.S.w0 (fun n => Φ (L.na^[n] φ) k) (0 - a0 - 1 - 1 - a0) (fun n => ?_) fun n => ?_
  · rw [Function.iterate_succ_apply']; exact (F.lin _ (h2 n).1.2.1).2.2.1 k
  · obtain ⟨φ', h3, h4⟩ := exists_polynomialLimit_minorsMemPowerMulHolomorphic H F hP ⟨(h2 n).1.1, (h2 n).2⟩
    refine ((F.lin _ (h2 n).1.2.1).2.2.2 _ i).1 (fun j l => ⟨_, convergesModIdeal_unique H (h2 n).1 h3 j l, ?_⟩) k
    rw [sub_sub_cancel]; exact h4 j l

theorem Ord_of_convergesModIdeal (hA : Alg_Cut) (H : leafPolynomialLimitHypotheses L r hh U μ Γ) (F : leafHorizontalCoordinateMap L r Φ a0)
    (hP : CauchyCondition fun ε N N' => PLe Γ μ (P N - P N') ε)
    (hD : EventuallyForAllEpsilon fun ε N => PLe Γ μ (Polynomial.derivative (P N)) ε) (h1 : connectionPolynomialTendsto L r P i ψ φ)
    (hψ : ∀ k, Ord (Φ ψ k) a i) (k : Fin q) : Ord (Φ φ k) a i := by
  refine hA CC m q i L.w (fun x y => ∃ ψ φ, connectionPolynomialTendsto L r P i ψ φ ∧ x = Φ ψ ∧ y = Φ φ) H.S.w0 H.neg ?_ ?_ ?_
    _ _ a ⟨ψ, φ, h1, rfl, rfl⟩ hψ k
  · rintro _ _ _ _ ⟨ψ, φ, h1, rfl, rfl⟩ ⟨ψ', φ', h2, rfl, rfl⟩
    exact ⟨_, _, convergesModIdeal_add H h1 h2, (F.add _ _ h1.1 h2.1).symm, (F.add _ _ h1.2.1 h2.2.1).symm⟩
  · rintro _ _ ⟨ψ, φ, h1, rfl, rfl⟩
    have l1 := F.lin _ h1.1
    have l2 := F.lin _ h1.2.1
    refine ⟨fun k => ?_, fun c => ⟨_, _, convergesModIdeal_C_smul H c h1, (l1.1 c).symm, (l2.1 c).symm⟩,
      fun j => ⟨_, _, convergesModIdeal_X_smul H hD h1 j, (l1.2.1 j).symm, (l2.2.1 j).symm⟩,
      ⟨_, _, convergesModIdeal_inv_s_smul H hD h1, (horizontalCoordinates_inv_s_smul H F h1.1).symm, (horizontalCoordinates_inv_s_smul H F h1.2.1).symm⟩,
      ⟨_, _, convergesModIdeal_nabla H h1, (funext l1.2.2.1).symm, (funext l2.2.2.1).symm⟩, Van_of_convergesModIdeal H F hP h1⟩
    obtain ⟨a, ha⟩ := exists_ord_horizontalCoordinates H F h1.1 i
    obtain ⟨b, hb⟩ := exists_ord_horizontalCoordinates H F h1.2.1 i
    exact ⟨min a b, ord_of_le₂ (ha k) (min_le_left _ _), ord_of_le₂ (hb k) (min_le_right _ _)⟩
  · intro n k
    obtain ⟨y, hy, hk⟩ := F.den n i k
    obtain ⟨φ, hφ⟩ := exists_connectionPolynomialTendsto H F hP hD hy i
    exact ⟨_, _, ⟨y, φ, hφ, rfl, rfl⟩, hk⟩

end
end AbsoluteGrothendieck.DiscClassDeformation.BoundedPoles
