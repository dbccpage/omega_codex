import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem flat_connection_on_subspace {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e R m q : ℕ}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {T t u E W La La' g C C' B'}
    (hF : IsFlatModWeightOne₂ p (d := d) (e := e) (R := R) (m := m) (q := q) c T t u E W La La' g C C' B')
    (β : (Fin (d + 1 + e) → ℤ_[p]) → CC) (θ : Fin (d + 1) → CC) (j : padicComplexPowerSeries p (d + 1 + e) →+* PowerSeries CC)
    (ht : ∀ l, j (t l) = PowerSeries.C (θ l) * PowerSeries.X) (hu : ∀ l, j (u l) = 0)
    (hE : ∀ f, j (senDerivation₂ p d e c t f) = PowerSeries.X * PowerSeries.derivative (R := CC) (j f))
    (hg : j (iA p g) ≠ 0) (hZ : ∀ f, Hol β (j (iA p f)))
    (hC : ∀ r r', Hol β ((∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j) r r'))
    (hW : ∀ i, ∃ a : CC, IsEig β (T.map j) a fun r => j (iA p (W r i))) :
    IsSubconnectionModEigensections p β (T.map j) ((E.map (iA p)).map j) ((W.map (iA p)).map j) ((La.map (iA p)).map j)
      ((La'.map (iA p)).map j) (j (iA p g)) (∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j) := by
  obtain ⟨-, h3, -, h5, -⟩ := hF
  obtain ⟨h6, h7⟩ := h5 _ rfl
  refine ⟨inv2_map_of_ne_zero (j.comp (padicIntSeriesInclusion p _)) h3 hg, hZ g, fun _ _ => hZ _, fun _ _ => hZ _, fun _ _ => hZ _, hC, hW,
    fun r' => ?_⟩
  have e1 : ThetaConnection (T.map j) (fun r => (E.map (iA p)).map j r r') =
      fun r => j (((E.map (iA p)).map (senDerivation₂ p d e c t) + T * E.map (iA p)) r r') := funext fun r => by
    simp only [ThetaConnection, Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum, map_mul, hE,
      Matrix.mulVec, dotProduct]
  rw [e1]
  rw [h6] at h7
  generalize (E.map (iA p)).map (senDerivation₂ p d e c t) + T * E.map (iA p) = Θ at h7
  funext r
  have h8 := congrArg j (congrFun (congrFun h7 r) r')
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, map_add, map_sum, map_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ht, hu, zero_mul, Finset.sum_const_zero, add_zero] at h8
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  rw [h8]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eigensection_subconnection_of_mem_span {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    {T T' : Matrix (Fin R) (Fin R) (PowerSeries CC)} {E : Matrix (Fin R) (Fin m) (PowerSeries CC)}
    {W : Matrix (Fin R) (Fin q) (PowerSeries CC)} {La La' g Γ} (hS : IsSubconnectionModEigensections p β T E W La La' g Γ)
    (h1 : ∀ v ∈ ClosedSurfaceClasses.Sat (Submodule.span (PowerSeries CC) (Set.range fun i r => W r i)), T'.mulVec v = T.mulVec v)
    (h2 : ∀ k, T'.mulVec (fun r => E r k) - T.mulVec (fun r => E r k) ∈
      Submodule.span (PowerSeries CC) (Set.range fun i r => W r i)) : IsSubconnectionModEigensections p β T' E W La La' g Γ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hS
  refine ⟨s1, s2, s3, s4, s5, s6, fun i => ?_, fun k => ?_⟩
  · obtain ⟨a, a1, a2⟩ := s7 i
    refine ⟨a, a1, fun r => ?_⟩
    rw [← a2 r, ThetaConnection, ThetaConnection, h1 _ ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, rfl⟩⟩]
  · obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h2 k)
    have e1 : W.mulVec f = ∑ i, f i • fun r => W r i := by
      funext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have e2 : ThetaConnection T' (fun r => E r k) = ThetaConnection T (fun r => E r k) + W.mulVec f := by
      rw [e1, hf]
      funext r
      simp only [ThetaConnection, Pi.add_apply, Pi.sub_apply]
      ring
    rw [e2, smul_add, s8 k, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec f, s1.2.2.2.2,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, add_assoc]

theorem senDerivation_commutes_with_restriction {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {d e m : ℕ}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
    {g : padicComplexPowerSeries p (d + 1 + e)} {C : Fin (d + 1) → Matrix (Fin m) (Fin m) (padicComplexPowerSeries p (d + 1 + e))}
    (hF : ∀ j k, g • (C j).map (auxiliaryDerivationDatum p (c k)) - auxiliaryDerivationDatum p (c k) g • C j -
      (g • (C k).map (auxiliaryDerivationDatum p (c j)) - auxiliaryDerivationDatum p (c j) g • C k) + (C k * C j - C j * C k) = 0)
    (θ : Fin (d + 1) → CC) (j : padicComplexPowerSeries p (d + 1 + e) →+* PowerSeries CC)
    (ht : ∀ l, j (t l) = PowerSeries.C (θ l) * PowerSeries.X)
    (hE : ∀ f, j (senDerivation₂ p d e c t f) = PowerSeries.X * PowerSeries.derivative (R := CC) (j f))
    (Dk : CC → CC) (k : Fin (d + 1))
    (hD : ∀ f, CoefficientwiseDerivation₂ Dk (j f) = PowerSeries.C (θ k) * PowerSeries.X * j (auxiliaryDerivationDatum p (c k) f))
    (hS : ∀ f : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e), CoefficientwiseDerivation₂ Dk (∑ l, PowerSeries.C (θ l) * j (f l)) =
      PowerSeries.C (θ k) * j (f k) + ∑ l, PowerSeries.C (θ l) * CoefficientwiseDerivation₂ Dk (j (f l)))
    (Γ Ck : Matrix (Fin m) (Fin m) (PowerSeries CC))
    (hΓ : Γ = ∑ l, (PowerSeries.C (θ l) : PowerSeries CC) • (C l).map j)
    (hCk : Ck = (PowerSeries.C (θ k) : PowerSeries CC) • (C k).map j) :
    j g • Γ.map (CoefficientwiseDerivation₂ Dk) - CoefficientwiseDerivation₂ Dk (j g) • Γ + (PowerSeries.X : PowerSeries CC) • (Ck * Γ - Γ * Ck) -
      (j g • ((PowerSeries.X : PowerSeries CC) • Ck).map (PowerSeries.derivative (R := CC)) -
        (PowerSeries.derivative (R := CC) (j g) * PowerSeries.X) • Ck) = 0 := by
  have hd : ∀ f, PowerSeries.derivative (R := CC) (j f) = ∑ l, PowerSeries.C (θ l) * j (auxiliaryDerivationDatum p (c l) f) := by
    intro f
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := CC))
    rw [← hE, sz_E_eq, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ht]; ring
  have h := sz_comm (fun l => (PowerSeries.C (θ l) : PowerSeries CC)) PowerSeries.X (j g)
    (fun l => j (auxiliaryDerivationDatum p (c l) g)) (fun l => (C l).map j) (fun l l' => ((C l').map (auxiliaryDerivationDatum p (c l))).map j) k
    (fun l => by
      have := congrArg (fun M : Matrix (Fin m) (Fin m) _ => M.map j) (hF l k)
      refine Matrix.ext fun r r' => ?_
      have h2 := congrFun (congrFun this r) r'
      simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, map_add, map_sub, map_mul, map_sum, Matrix.zero_apply, map_zero] using h2)
  rw [← h, hD, hd, hΓ, hCk]
  congr 3
  · congr 1
    refine Matrix.ext fun r r' => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hS, hD,
      mul_assoc]
  · refine Matrix.ext fun r r' => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_C, hd, mul_zero, add_zero, mul_one]
    rw [add_comm, mul_assoc]

theorem apply_eq_add_beta_PP₂ {g h : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (x : G.CC) (σ : G.De)
    (h : Eqv β x (σ.1 x)) : σ.1 x = x + β (G.PP β x σ) := by
  obtain ⟨a, ha⟩ := h
  have : β (G.PP β x σ) = σ.1 x - x :=
    Classical.epsilon_spec (p := fun a => β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
  rw [this]; ring

theorem hom_PP_of_eqv {g h : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC) (hinj : Function.Injective β)
    (hβ : ∀ a b, β (a + b) = β a + β b) (hm : ∀ a, β a ∈ G.FF) (x : G.CC) (hx : G.IsContinuousHomOnOpenSubgroup (G.PP β x))
    {L : Subfield G.CC} (hle : G.FF ≤ L) (hE : ∀ σ : isometricAutFixing L, Eqv β x (σ.1 x)) (i : Fin h) :
    GaussFieldAbelConverse.Hom L fun σ => G.PP β x (sz_j G hle σ) i := by
  have hs : ∀ σ : isometricAutFixing L, σ.1 x = x + β (G.PP β x (sz_j G hle σ)) := fun σ =>
    apply_eq_add_beta_PP₂ G β x (sz_j G hle σ) (hE σ)
  have hadd : ∀ σ τ : isometricAutFixing L, G.PP β x (sz_j G hle (σ * τ)) =
      G.PP β x (sz_j G hle σ) + G.PP β x (sz_j G hle τ) := by
    intro σ τ
    apply hinj
    have h1 : (σ * τ).1 x = σ.1 (τ.1 x) := rfl
    rw [hs (σ * τ), hs τ, map_add, hs σ, σ.2.2 _ (hle (hm _)), add_assoc] at h1
    rw [hβ]
    exact add_left_cancel h1
  refine ⟨fun σ τ => congrFun (hadd σ τ) i, fun k => ?_⟩
  obtain ⟨-, -, -, hk⟩ := hx
  obtain ⟨T, hT, hT2⟩ := hk k
  refine ⟨T, fun s hs' => ?_, fun σ τ hστ => ?_⟩
  · obtain ⟨q, h0, h1, h2⟩ := hT s hs'
    exact ⟨q, h0, fun n => hle (h1 n), h2⟩
  · have h1 := hT2 (sz_j G hle (σ⁻¹ * τ)) (fun s hs' => by
      show (σ⁻¹).1 (τ.1 s) = s
      rw [← hστ s hs']
      exact σ.1.symm_apply_apply s) i
    have h2 := congrFun (hadd σ (σ⁻¹ * τ)) i
    rw [mul_inv_cancel_left] at h2
    show PadicInt.toZModPow k (G.PP β x (sz_j G hle σ) i) = PadicInt.toZModPow k (G.PP β x (sz_j G hle τ) i)
    rw [h2, Pi.add_apply, map_add]
    obtain ⟨b, hb⟩ := h1
    rw [hb, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.S0
