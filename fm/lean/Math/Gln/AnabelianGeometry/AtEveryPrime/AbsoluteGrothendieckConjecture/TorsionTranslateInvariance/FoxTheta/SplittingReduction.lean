import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingReduction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeSplittingStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.PairCompatibility


namespace AbsoluteGrothendieck.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W72.Fox AbsoluteGrothendieck.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k : ℕ} {π π0 : M'.B →ₗ[ℤ_[p]] M.B}
  {D0 : X.F → Fin M'.R → padicIntMvPowerSeries p M.h} {T0 : Matrix (Fin M'.R) (Fin M'.R) (padicComplexPowerSeries p M.h)}

abbrev th_M0_atEveryPrime (hM0 : IsModAtEveryPrime X M'.V M.d M.e M'.R M'.b (fun v => π0 (M'.ab v)) D0 T0) : ModAtEveryPrime X :=
  ⟨M'.V, M.d, M.e, M'.R, M'.b, fun v => π0 (M'.ab v), D0, T0, hM0⟩

theorem th_res_atEveryPrime {V V' : Subgroup X.F} (hle : V' ≤ V) {n : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p X.ρ V n) :
    (fun v : V' => φ ⟨v, hle v.2⟩) ∈ HomsOfWeight₂ p X.ρ V' n := by
  obtain ⟨H, a1, a2, a3, a4⟩ := h
  have hc : Continuous fun v : V' => (⟨v, hle v.2⟩ : V) := continuous_subtype_val.subtype_mk _
  exact ⟨H, a1, a2, ⟨a3.1.comp hc,
    fun u v => a3.2 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => a4 σ hσ ⟨u, hle u.2⟩ (hle h)⟩

theorem th_wt_atEveryPrime (z : PtAtEveryPrime M) (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (h0 : ∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) (j : Fin (M.d + 1)) :
    (fun v : M'.V => form ((p : ℂ_[p]) ^ k • z.c j) (π0 (M'.ab v))) ∈ HomsOfWeight₂ p X.ρ M'.V 1 := by
  have e : (fun v : M'.V => form ((p : ℂ_[p]) ^ k • z.c j) (π0 (M'.ab v))) =
      fun v : M'.V => form (z.c j) (M.ab v) := funext fun v => by rw [th_form_smul, h0, hπ v v.2]
  rw [e]
  exact th_res_atEveryPrime hle (φ := fun v : M.V => form (z.c j) (M.ab v)) (z.c_wt j)

theorem th_ind_atEveryPrime (z : PtAtEveryPrime M) (k : ℕ) : LinearIndependent ℂ_[p] fun j => (p : ℂ_[p]) ^ k • z.c j :=
  z.c_ind.units_smul fun _ => Units.mk0 ((p : ℂ_[p]) ^ k) (pow_ne_zero k (NeZero.ne _))

abbrev th_z0_atEveryPrime (hM0 : IsModAtEveryPrime X M'.V M.d M.e M'.R M'.b (fun v => π0 (M'.ab v)) D0 T0) (z : PtAtEveryPrime M) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (h0 : ∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) : PtAtEveryPrime (th_M0_atEveryPrime hM0) where
  c := fun j => (p : ℂ_[p]) ^ k • z.c j
  c_wt := fun j => by
    unfold ModAtEveryPrime.FormHasWeight
    exact th_wt_atEveryPrime z hle hπ h0 j
  c_ind := th_ind_atEveryPrime z k
  G := z.G

theorem th_beta_atEveryPrime (hM0 : IsModAtEveryPrime X M'.V M.d M.e M'.R M'.b (fun v => π0 (M'.ab v)) D0 T0) (z : PtAtEveryPrime M)
    (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (h0 : ∀ a, (p : ℤ_[p]) ^ k • π0 a = π a)
    (a : M'.B) : (th_z0_atEveryPrime hM0 z hle hπ h0).β (π0 a) = z.β (π a) := by
  rw [← h0]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t => z.G.θ j * z.G.io t) (th_form_smul _ _ _)

theorem th_T0_atEveryPrime (hΨ : th_Psi_atEveryPrime p) (hM0 : IsModAtEveryPrime X M'.V M.d M.e M'.R M'.b (fun v => π0 (M'.ab v)) D0 T0)
    (z0 : PtAtEveryPrime (th_M0_atEveryPrime hM0)) : z0.T = M'.T.map (onS z0.G.io fun a => z0.β (π0 a)) := by
  have hT := hΨ X (th_M0_atEveryPrime hM0) M' z0 π0 le_rfl (fun _ _ => rfl)
    (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z0.G.CC)) fun r l => by
    obtain ⟨-, -, _, _, _, _, -, hD, -⟩ := hM0
    have e : D0 (M'.b l) = Pi.single l 1 := hD.2.1 l
    show _ = onZ z0.G.io z0.β (D0 (M'.b l) r)
    rw [e, ← th_J_eq, Matrix.one_apply, Pi.single_apply]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  have e1 : (1 : Matrix (Fin M'.R) (Fin M'.R) (PowerSeries z0.G.CC)).map
      (fun g => PowerSeries.X * PowerSeries.derivative (R := z0.G.CC) g) = 0 := Matrix.ext fun i j => by
    rw [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e1, zero_add, Matrix.mul_one, Matrix.one_mul] at hT
  exact hT

theorem split_of_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hΨ : th_Psi_atEveryPrime p) : FoxSplittingSublatticeAtEveryPrime p := by
  intro X M M' z k π hV hπ
  obtain ⟨π0, h0, h1⟩ := th_pi0_atEveryPrime hV hπ
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).mp hv).1
  obtain ⟨D0, T0, hM0⟩ := (hEx.2.2.2 X).2.1 M'.V M.d M.e M'.R M'.b act (fun v => π0 (M'.ab v)) c up M'.ex.1
    M'.ex.2.1 (th_pair_atEveryPrime hV hπ h0 h1 hP hB.1.1) hB.1
  have hβ := th_beta_atEveryPrime hM0 z hle hπ h0
  have hT := th_T0_atEveryPrime hΨ hM0 (th_z0_atEveryPrime hM0 z hle hπ h0)
  obtain ⟨x, w, i0, hE, a1, a2, a3⟩ := (hC X _ (th_z0_atEveryPrime hM0 z hle hπ h0)).1
  rw [funext hβ] at hT
  have hS := hE.1
  rw [hT] at hS
  have hd : ∀ v, dd (fun a => z.β (π a)) (fun r => M'.ab (M'.b r)) v =
      dd (th_z0_atEveryPrime hM0 z hle hπ h0).β (fun r => π0 (M'.ab (M'.b r))) v :=
    fun v => Finset.sum_congr rfl fun r _ => congrArg (fun t => v r * (es t - 1)) (hβ _).symm
  refine ⟨x, w, i0, th_split_congr (fun a => ?_) hS, a1, (hd _).trans a2, fun i hi => (hd _).trans (a3 i hi)⟩
  obtain ⟨a', rfl⟩ := h1 a
  exact ⟨a', (hβ a').symm⟩

end

end AbsoluteGrothendieck.W72.Th
