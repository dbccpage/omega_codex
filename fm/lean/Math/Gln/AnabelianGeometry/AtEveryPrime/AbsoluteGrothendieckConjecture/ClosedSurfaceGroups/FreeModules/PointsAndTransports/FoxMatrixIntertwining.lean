import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixIntertwining
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.Statement


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_action_pair_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : ∃ act : OpenInertiaAction p M.h, Pair p X.ρ M.V act M.ab := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  exact ⟨act, hP⟩

theorem mem_range_projection_iff_congr_zero_atEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k M'.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {CC : Type} (β : M.B → CC) (y : CC) :
    (∃ a', y = β (π a')) ↔ ∃ a, Cong k a 0 ∧ y = β a := by
  obtain ⟨act, hP⟩ := exists_action_pair_atEveryPrime M
  obtain ⟨act', hP'⟩ := exists_action_pair_atEveryPrime M'
  constructor
  · rintro ⟨a', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    refine ⟨π (M'.ab v), fun i => ?_, rfl⟩
    rw [Pi.zero_apply, sub_zero, ← hπ v hv]
    exact ((hV v).1 hv).2 i
  · rintro ⟨a, ha, rfl⟩
    have hdiv : ∀ i, ∃ c : ℤ_[p], a i = (p : ℤ_[p]) ^ k * c := fun i => by
      obtain ⟨c, hc⟩ := ha i
      exact ⟨c, by rw [← hc, Pi.zero_apply, sub_zero]⟩
    choose c hc using hdiv
    obtain ⟨v, hv, hvc⟩ := hP.2.2.2.1 c
    have hpow := isHom_map_pow_eq_nsmul hP.2.2.1 hv (p ^ k)
    have hmem : v ^ p ^ k ∈ M'.V := by
      refine (hV _).2 ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [hpow, hvc]
      exact ⟨c i, by simp [nsmul_eq_mul]⟩
    refine ⟨M'.ab (v ^ p ^ k), ?_⟩
    rw [← hπ _ hmem, hpow, hvc]
    congr 1
    funext i
    rw [hc i]
    simp [nsmul_eq_mul]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem foxMatrix_sublattice_naturality_atEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {act : OpenInertiaAction p M.h} {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hFx : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U)
    {act' : OpenInertiaAction p M'.h} {U' : padicInertiaSubgroup p → Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h)}
    (hP' : Pair p X.ρ M'.V act' M'.ab)
    (hFx' : IsFoxDerivationMatrix (R := M'.R) (m := 0) p X.ρ M'.V M'.V act' M'.ab M'.b Fin.elim0 M'.D U')
    {y : X.F} (hy : y ∈ M'.V) (r : Fin M.R) :
    M.D y r = ∑ l, M.D (M'.b l) r * binomialSubstRingHom (fun i => π (Pi.single i 1)) (M'.D y l) := by
  have hπ' : ∀ v ∈ M'.V, M.ab v = ∑ k, M'.ab v k • (fun i => π (Pi.single i 1)) k :=
    fun v hv => by rw [hπ v hv, linearMap_pi_eq_sum_single]
  refine crossedMap_eq_sum_of_basis (E := fun y => M.D y r) M'.ex.2.1 hP'.2.2.1 _ hπ' (fun v hv w hw => ?_) (fun k => ?_)
    (D' := M'.D) (fun v hv w hw => hFx'.1 v hv w hw) (fun k l => hFx'.2.2.2.1 k l) (fun l => hFx'.2.1 l) hy
  · have e := congrFun (hFx.1 v (hle hv) w (hle hw)) r
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using e
  · have hc : Continuous fun y : M'.V => (⟨(y : X.F), hle y.2⟩ : M.V) :=
      continuous_subtype_val.subtype_mk _
    exact (hFx.2.2.2.1 k r).comp_continuous hc

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem foxMatrix_intertwines_senOperator_atEveryPrime (hp : 2 ≤ p) (hEq : SenCommutesTwistedEquivariantMapAtEveryPrime p) (hO : RestrictionToSigmaRingHom p) {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a))
    {act : OpenInertiaAction p M.h} {c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])} {up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hP : Pair p X.ρ M.V act M.ab)
    (hFx : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U)
    (hB : Bare p M.d M.e M.R act c up U M.T) (hc : ∀ j a, c j (toV p a) = form (z.c j) a)
    {act' : OpenInertiaAction p M'.h} {c' : Fin (M'.d + 1) → (padicRationalSpace p M'.h →+ ℂ_[p])}
    {up' : Fin M'.e → (padicRationalSpace p M'.h →+ ℂ_[p])}
    {U' : padicInertiaSubgroup p → Matrix (Fin M'.R) (Fin M'.R) (padicIntMvPowerSeries p M'.h)} (hP' : Pair p X.ρ M'.V act' M'.ab)
    (hFx' : IsFoxDerivationMatrix (R := M'.R) (m := 0) p X.ρ M'.V M'.V act' M'.ab M'.b Fin.elim0 M'.D U')
    (hB' : Bare p M'.d M'.e M'.R act' c' up' U' M'.T) :
    (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)).map
        (fun g => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) g) +
      z.T * (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)) =
      (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)) *
        M'.T.map (onS z.G.io fun a => z.β (π a)) := by
  set Mπ : Fin M'.h → Fin M.h → ℤ_[p] := fun i => π (Pi.single i 1) with hMπ
  have hπ' : ∀ v ∈ M'.V, M.ab v = ∑ k, M'.ab v k • Mπ k := fun v hv => by rw [hπ v hv, linearMap_pi_eq_sum_single]
  have hN : ∀ y ∈ M'.V, ∀ r, M.D y r = ∑ l, M.D (M'.b l) r * binomialSubstRingHom Mπ (M'.D y l) :=
    fun y hy r => foxMatrix_sublattice_naturality_atEveryPrime M M' π hle hπ hFx hP' hFx' hy r
  obtain ⟨hHT, H0a, H1a, n1, c1, -, hSen⟩ := hB
  obtain ⟨hHT', H0b, H1b, n1', c1', -, hSen'⟩ := hB'
  obtain ⟨th', u', hL⟩ := hSen.2.2.2.2.1
  have hI := itw_refl_of_le hP hP' hle Mπ hπ'
  have hC : IsConjugationBy p 1 (MulEquiv.refl (padicInertiaSubgroup p)) := fun τ => by simp
  set Φ : Matrix (Fin M.R) (Fin M'.R) (padicComplexPowerSeries p M.h) :=
    (Matrix.of fun r l => M.D (M'.b l) r).map (MvPowerSeries.map (rankOneBaseCp p).ι) with hΦ
  have hT : ∀ i j, Φ i j ∈ tateAlgebraEqualRadius ℂ_[p] (M.d + 1 + M.e) (torsionPointRadius p 0) := fun i j =>
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate _ (AbsoluteGrothendieck.SenDataFromTilt.J.torsionPointRadius_pos (p := p) 0).le
      (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.rho_lt_one (p := p) 0)
  have hE : ∀ τ ∈ act.G ⊓ act'.G, Φ * ((U' τ).map (psh p Mπ)).map (MvPowerSeries.map (rankOneBaseCp p).ι) =
      cocycleOverPadicComplex p U (MulEquiv.refl (padicInertiaSubgroup p) τ) * Φ.map (semilinearSeriesAction₂ p act (MulEquiv.refl (padicInertiaSubgroup p) τ)) :=
    fun τ hτ => foxMatrix_intertwines_padicComplex (τ := ⟨τ, hP.1 hτ.1⟩) hFx hFx' hP' hle Mπ hN hτ.1 hτ.2
  have key := hEq hp M'.d M'.e M.d M.e act' act c' up' c up hHT' hHT 1 (MulEquiv.refl _) Mπ
    (act.G ⊓ act'.G) hC hI M'.R M.R H0b H1b H0a H1a U' U M'.T M.T n1' n1 c1' c1 hSen' hSen 0 Φ hT hE
    th' u' hL
  have hβ : z.β = beta p z.G.io z.G.θ c := by
    funext a
    simp only [PtAtEveryPrime.β, beta, hc]
  have hEf : ∀ f, onS z.G.io z.β (senDerivation₂ p M.d M.e c th' f) =
      PowerSeries.X * PowerSeries.derivative (R := z.G.CC) (onS z.G.io z.β f) := by
    intro f
    rw [hβ]
    exact ((hO M.d M.e c up z.G.CC z.G.io z.G.θ).2.2.2 act th' u' hHT hL).2.2 f
  have k2 := congrArg (fun A => A.map (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom z.G.io z.β)) key
  simp only [Matrix.map_mul] at k2
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul] at k2
  have e1 : (Φ.map (senDerivation₂ p M.d M.e c th')).map (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom z.G.io z.β) =
      (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)).map
        (fun g => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) g) := by
    refine Matrix.ext fun r l => ?_
    simp only [Matrix.map_apply, AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom_apply, hEf, hΦ, Matrix.of_apply, onS_iota]
  have e2 : M.T.map (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom z.G.io z.β) = z.T := by
    refine Matrix.ext fun r l => ?_
    simp only [Matrix.map_apply, AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom_apply]
    rfl
  have e3 : Φ.map (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom z.G.io z.β) = Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r) := by
    refine Matrix.ext fun r l => ?_
    simp only [Matrix.map_apply, AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom_apply, hΦ, Matrix.of_apply, onS_iota]
  have e4 : (M'.T.map (twistedSubstitutionCp p 1 Mπ)).map (AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom z.G.io z.β) =
      M'.T.map (onS z.G.io fun a => z.β (π a)) := by
    refine Matrix.ext fun r l => ?_
    simp only [Matrix.map_apply, AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Sn.restrictionToSigmaHom_apply]
    exact restriction_pushforward_eq z.G.io z.β hth Mπ _ (fun i => rfl) _
  rw [e1, e2, e3, e4] at k2
  exact k2

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

theorem holomorphic_restriction_iwasawa_atEveryPrime (p : ℕ) [Fact p.Prime] (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (hlin : ∀ a, z.β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * z.β (Pi.single i 1)) (g : padicIntMvPowerSeries p M.h) :
    Hol z.β (onZ z.G.io z.β g) := by
  refine ((hFun z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate g (le_trans (by positivity) hr.1) hr.2.1

theorem foxMatrixProperty_of_sublattice_atEveryPrime (p : ℕ) [Fact p.Prime] : FoxBasisSublatticeOfInputsAtEveryPrime p → FoxSplittingSublatticeOfInputsAtEveryPrime p → FoxMatrixPropertyAtEveryPrime p := by
  intro hTh hSp hEx hFun hOnS hCL1 hEqv X M M' z k π hV hπ β0 hβ0
  subst hβ0
  have hp : 2 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : 2 ≤ p := X.hyp.1.1
    omega
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).1 hv).1
  have hlin := (hCL1 X M z).2.2.1
  have hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a) :=
    (hFun z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.1
  obtain ⟨-, act, c, up, U, hP, hFx, hB, hc, -⟩ := (hEx.2.2.2 X).2.2 M |>.2.2.2.2 z
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  have hpsi := foxMatrix_intertwines_senOperator_atEveryPrime hp hEqv hOnS M M' z π hle hπ hth hP hFx hB hc hP' hFx' hB'
  refine ⟨lin_comp_linearMap_eq_sum z.G.io hlin π, fun i j => ?_, fun y => mem_range_projection_iff_congr_zero_atEveryPrime M M' k π hV hπ z.β y,
    hSp hEx hFun hOnS hCL1 hEqv X M M' z k π hV hπ, ?_⟩
  · obtain ⟨_, _, _, _, _, _, hSen'⟩ := hB'
    exact fun r hr => hSen'.2.2.1 r hr i j
  obtain ⟨m, n, q, ξ, Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, hΨ2, hΘ, hΨΘ, hΘΘ, hdd⟩ :=
    hTh hEx hFun hCL1 X M M' z k π hV hπ
  refine ⟨m, n, q, ξ, foxColumnMatrix₂AtEveryPrime p M M' z Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, fun r t => ?_, hΘ, hΨΘ, hΘΘ,
    fun l => ?_, hdd, fun w => theta_intertwining_of_matrix _ _ _ hpsi w⟩
  · rcases t with l | j
    · exact holomorphic_restriction_iwasawa_atEveryPrime p hFun z hlin _
    · exact hΨ2 r j
  · have e := (hCL1 X M z).2.2.2.2.2.1 _ (hle (M'.b l).2)
    rw [hπ _ (M'.b l).2] at e
    exact e

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

end
