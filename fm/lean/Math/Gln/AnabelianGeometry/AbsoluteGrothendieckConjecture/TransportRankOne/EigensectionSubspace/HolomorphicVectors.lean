import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.Main

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne.S0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

structure holomorphicClosureProperties₂ (β : (Fin h → ℤ_[p]) → CC) : Prop where
  C : ∀ a, Hol β (PowerSeries.C a)
  X : Hol β PowerSeries.X
  es : ∀ a, Hol β (es (β a))
  add : ∀ {f g}, Hol β f → Hol β g → Hol β (f + g)
  mul : ∀ {f g}, Hol β f → Hol β g → Hol β (f * g)
  der : ∀ {f}, Hol β f → Hol β (PowerSeries.derivative (R := CC) f)
  mono : ∀ {r r' f}, 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r f → IsHolomorphicOverRadius β r' f
  eqv : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (L0.es y * f) → Eqv β 0 y
  ode : ∀ (y : CC) (f g : PowerSeries CC), g ≠ 0 → PowerSeries.derivative (R := CC) f * g -
    f * PowerSeries.derivative (R := CC) g = PowerSeries.C y * (f * g) → ∃ c : CC, f = PowerSeries.C c * L0.es y * g

theorem holomorphicClosureProperties_of_disc (hF : FunAuxiliaryStatement p) {g0 : ℕ} (G : GaussField₂ p g0) (β : (Fin h → ℤ_[p]) → G.CC)
    (hβ : ∀ a, β a = ∑ i, G.zp (a i) * β (Pi.single i 1)) : holomorphicClosureProperties₂ β := by
  obtain ⟨h1, -, -, -, -, -, h7, h8, -⟩ := hF G.CC G.io h β G.io_norm hβ
  have h0 : β 0 = 0 := by rw [hβ]; simp
  refine ⟨sz_hol_C β h0, fun r _ => ?_, fun a r _ => ?_, fun a b r hr => (h1 r hr _ _ (a r hr) (b r hr)).1,
    fun a b r hr => (h1 r hr _ _ (a r hr) (b r hr)).2.1, fun a r hr => (h1 r hr _ _ (a r hr) (a r hr)).2.2.1,
    fun h2 h3 a => (h1 _ (h2.trans_le h3) _ _ a a).2.2.2 _ h2 h3, h7, h8⟩
  · refine ⟨{0}, fun _ => PowerSeries.X, by simp [h0, expSeries_zero₅], fun _ _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [PowerSeries.coeff_X, if_neg (by omega), norm_zero, zero_mul]
  · refine ⟨{a}, fun _ => 1, by simp, fun _ _ => ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [PowerSeries.coeff_one, if_neg (by omega), norm_zero, zero_mul]

variable {β : (Fin h → ℤ_[p]) → CC}

theorem hol_zero_of_closure (H : holomorphicClosureProperties₂ β) : Hol β 0 := by simpa using H.C 0
theorem hol_one_of_closure (H : holomorphicClosureProperties₂ β) : Hol β 1 := by simpa using H.C 1
theorem hol_neg_of_closure (H : holomorphicClosureProperties₂ β) {f : PowerSeries CC} (hf : Hol β f) : Hol β (-f) := by
  simpa using H.mul (H.C (-1)) hf
theorem hol_sub_of_closure (H : holomorphicClosureProperties₂ β) {f g : PowerSeries CC} (hf : Hol β f) (hg : Hol β g) : Hol β (f - g) := by
  rw [sub_eq_add_neg]; exact H.add hf (hol_neg_of_closure H hg)
theorem hol_sum_of_closure (H : holomorphicClosureProperties₂ β) {ι : Type} (s : Finset ι) {f : ι → PowerSeries CC} (hf : ∀ i, Hol β (f i)) :
    Hol β (∑ i ∈ s, f i) := Finset.sum_induction _ (Hol β) (fun _ _ => H.add) (hol_zero_of_closure H) fun i _ => hf i
theorem hol_mulVec_of_closure (H : holomorphicClosureProperties₂ β) {m : ℕ} {A : Matrix (Fin m) (Fin R) (PowerSeries CC)} (hA : ∀ i j, Hol β (A i j))
    {v : Fin R → PowerSeries CC} (hv : ∀ i, Hol β (v i)) (i : Fin m) : Hol β (A.mulVec v i) :=
  show Hol β (∑ j, A i j * v j) from hol_sum_of_closure H _ fun j => H.mul (hA i j) (hv j)

theorem derivative_expSeries_eq (y : CC) : PowerSeries.derivative (R := CC) (es y) = PowerSeries.C y * es y := by
  ext n
  simp only [es, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, Nat.factorial_succ, map_div₀, map_one, map_natCast, Nat.cast_mul]
  have h1 : ((n + 1 : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have h2 : ((n.factorial : ℕ) : CC) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  push_cast at h1 ⊢
  field_simp
  ring

theorem Th_smul_leibniz (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (f : PowerSeries CC) (v : Fin R → PowerSeries CC) :
    ThetaConnection T (f • v) = (PowerSeries.X * PowerSeries.derivative (R := CC) f) • v + f • ThetaConnection T v := by
  funext i
  simp only [ThetaConnection, Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem Th_finset_sum (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) {ι : Type} (s : Finset ι)
    (v : ι → Fin R → PowerSeries CC) : ThetaConnection T (∑ i ∈ s, v i) = ∑ i ∈ s, ThetaConnection T (v i) := by
  funext r
  simp only [ThetaConnection, Matrix.mulVec_sum, Finset.sum_apply, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem eigBasis_coeff_unique {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC} {ws : Fin R → Fin R → PowerSeries CC}
    (hB : EigBasis p β T xs ws) (f f' : Fin R → PowerSeries CC) (hf : ∑ i, f i • ws i = ∑ i, f' i • ws i) :
    f = f' := by
  have h1 : Matrix.vecMul (f - f') (Matrix.of ws) = 0 := by
    funext r
    have := congrFun hf r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, this,
      sub_self, Pi.zero_apply]
  exact sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero hB.2.1 h1)

theorem exists_hol_coeff_X_smul_eq_sum (H : holomorphicClosureProperties₂ β) {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
    {ws : Fin R → Fin R → PowerSeries CC} (hB : EigBasis p β T xs ws) (v : Fin R → PowerSeries CC)
    (hv : ∀ i, Hol β (v i)) : ∃ f : Fin R → PowerSeries CC, (∀ i, Hol β (f i)) ∧
      (PowerSeries.X : PowerSeries CC) • v = ∑ i, f i • ws i := by
  obtain ⟨A1, A2, hA, -, h2⟩ := hB.1.2.2.2
  refine ⟨A2.mulVec v, hol_mulVec_of_closure H (fun i j => (hA i j).2) hv, ?_⟩
  have h3 := congrArg (fun M : Matrix (Fin R) (Fin R) (PowerSeries CC) => M.mulVec v) h2
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h3
  rw [h3]
  funext r
  generalize A2.mulVec v = y
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
