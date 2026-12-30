import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.SublatticeModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.W72.Iso AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem is_hol {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}
    (hio : ∀ a, ‖io a‖ = ‖a‖) (hL : AbsoluteGrothendieck.W72.Lin io β) (g : padicIntMvPowerSeries p h) : Hol β (onZ io β g) := by
  refine ((AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p CC io h β hio hL).2.2.2.2.2.2.2.2.2 _ fun r hr => ?_).1
  exact AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate g (le_trans (by positivity) hr.1) hr.2.1

theorem is_nat {X : Ctx p} (M M' : Mod X) (z : Pt M) (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {v : X.F} (hv : v ∈ M'.V) :
    (Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r)).mulVec
      (fun l => onZ z.G.io (fun a => z.β (π a)) (M'.D v l)) = fun r => onZ z.G.io z.β (M.D v r) := by
  have hlin := (Up.markedGroups_classesOfPoint p X M z).2.2.1
  have hth : ∀ a, onZ z.G.io z.β (th p a) = es (z.β a) :=
    (AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, act, c, up, U, hP, hFx, hB⟩ := M.ex
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  funext r
  have e := congrArg (AbsoluteGrothendieck.W72.Th.th_J z.G.io z.β) (foxMatrix_sublattice_naturality M M' π hle hπ hFx hP' hFx' hv r)
  simp only [map_sum, map_mul, AbsoluteGrothendieck.W72.Th.th_J_phi z.G.io z.β hth π, AbsoluteGrothendieck.W72.Th.th_J_eq] at e
  exact e.symm

theorem exists_sublattice_fox_matrix {X : Ctx p} (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (β0 : M'.B → z.G.CC)
    (hβ0 : β0 = fun a => z.β (π a)) (K0 : z.G.CC → Submodule z.G.CC (Fin M'.R → PowerSeries z.G.CC))
    (hK0d : K0 = KK β0 (M'.T.map (onS z.G.io β0)) fun r => M'.ab (M'.b r)) :
    ∃ Φ : Matrix (Fin M.R) (Fin M'.R) (PowerSeries z.G.CC),
      (∀ u, (∀ l, Hol β0 (u l)) → ∀ u', (∀ l, Hol β0 (u' l)) → Φ.mulVec u = Φ.mulVec u' → u = u') ∧
      (∀ y, ∀ u ∈ K0 y, (∀ l, Hol β0 (u l)) ∧ Φ.mulVec u ∈ z.K y) ∧
      (∀ y, ∀ w ∈ z.K y, ∃ u ∈ K0 y, w = Φ.mulVec u) ∧
      (∀ v ∈ M'.V, (∀ l, Hol β0 (onZ z.G.io β0 (M'.D v l))) ∧
        Φ.mulVec (fun l => onZ z.G.io β0 (M'.D v l)) = fun r => onZ z.G.io z.β (M.D v r)) ∧
      ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) → ∃ Λ : Matrix (Fin M.R) (Fin M'.R) z.G.CC,
        ∀ u, (∀ l, Hol β0 (u l)) → (fun r => val z.β ψ (Φ.mulVec u r)) = Λ.mulVec (AbsoluteGrothendieck.W72.ev0 u) := by
  have hEx := Up.up_Ex p
  have hCL1 := Up.markedGroups_classesOfPoint p
  have hF := AbsoluteGrothendieck.W71.discFunctionProperties_holds₃ p
  have hOnS := AbsoluteGrothendieck.W71.restrictionToSigmaRingHom_holds p
  have hEqv := AbsoluteGrothendieck.SenSplittingMarkedGroup.senCommutesTwistedEquivariantMap_holds p
  have hD := dir_main p hF (AbsoluteGrothendieck.W72.Mult.gen_main p hF (AbsoluteGrothendieck.W71.functionsDirectSumDecomposition_holds p))
  obtain ⟨hL0, hTate, hrng, -⟩ := Up.W72.foxMatrixProperty_holds p hEx hF hOnS hCL1 hEqv X M M' z k π hV hπ β0 hβ0
  subst hβ0
  subst hK0d
  have hp : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : p ≠ 2 := X.hyp.1.1
    omega
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).1 hv).1
  obtain ⟨-, ⟨c, hc, hcb⟩, hL, -, -, hdv, -⟩ := hCL1 X M z
  have hio := z.G.io_norm
  obtain ⟨hIsHolomorphicOverRadius, hPsi, -, -, -, -, -, -, hth, -⟩ := hF z.G.CC z.G.io M.h z.β hio hL
  obtain ⟨hyp180, -, -, -, -, -, -, -, -, hlast⟩ := hF z.G.CC z.G.io M'.h _ hio hL0
  have hT0 : ∀ i j, Hol (fun a => z.β (π a)) ((M'.T.map (onS z.G.io fun a => z.β (π a))) i j) :=
    fun i j => (hlast (M'.T i j) (hTate i j)).1
  obtain ⟨-, act, c1, up, U, hP, hFx, hB, hc1, -⟩ := (hEx.2.2.2 X).2.2 M |>.2.2.2.2 z
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  have hpsi := foxMatrix_intertwines_senOperator hp hEqv hOnS M M' z π hle hπ hth hP hFx hB hc1 hP' hFx' hB'
  obtain ⟨m, n, q, ξ, Ψ2, Θ, Θ', hq1, hq2, hξ1, hξ2, hΨ2, hΘ, hΨΘ, hΘΘ', hdj⟩ :=
    Up.W72.Th.theta_main p hEx hF hCL1 X M M' z k π hV hπ
  have hdl : ∀ l, dd z.β (fun r => M.ab (M.b r)) (fun r => foxColumnMatrix₂ p M M' z Ψ2 r (Sum.inl l)) =
      es (z.β (π (M'.ab (M'.b l)))) - 1 := fun l => by
    have e := hdv _ (hle (M'.b l).2)
    rw [hπ _ (M'.b l).2] at e
    exact e
  have hTh := fun w => AbsoluteGrothendieck.W72.Fox.theta_intertwining_of_matrix _ _ _ hpsi w
  have hΨ : ∀ r t, Hol z.β (foxColumnMatrix₂ p M M' z Ψ2 r t) := by
    rintro r (l | j)
    · exact is_hol p hio hL _
    · exact hΨ2 r j
  obtain ⟨hDA, hDB⟩ := hD z.G.CC z.G.io M.h M'.h k z.β _ c hio hL hL0 hc hcb hrng
  have hindn := (hDB (Fin n) ξ hξ2).1
  have hdec := (hDB (Fin n) ξ hξ2).2 hξ1
  have hindq := (hDB (Option (Fin m)) (fun o => Option.elim o 0 q) (opt_dist hq1 hq2)).1
  refine ⟨Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r), fun u hu u' hu' e => ?_, fun y u hu => ?_,
    fun y w hw => ?_, fun v hv => ⟨fun l => is_hol p hio hL0 _, is_nat p M M' z π hle hπ hv⟩, fun ψ hψ => ?_⟩
  · have e0 : izΦ (foxColumnMatrix₂ p M M' z Ψ2) (u - u') = 0 := by
      rw [comparisonMap_sub]; exact sub_eq_zero.2 e
    have := eq_zero_of_hol_of_mulVec_eq_zero hyp180 hindn hΘ hΨΘ hΘΘ' (Sum.elim (u - u') (0 : Fin m → PowerSeries z.G.CC))
      (by rintro (l | j); exacts [hol_sub_of_closed hyp180 hL0 (hu l) (hu' l), hol_zero_series]) (by rw [mulVec_sum_elim_zero_eq_comparisonMap]; exact e0)
    funext l
    exact sub_eq_zero.1 (congrFun this (Sum.inl l))
  · have h1 := (holomorphicClosure_mem_KK_iff hyp180 hL0 _ _ y u).1 hu
    exact ⟨h1.1.1, (holomorphicClosure_mem_KK_iff hIsHolomorphicOverRadius hL _ _ y _).2
      (comparisonMap_isEig_and_dd_eq_zero (Ψ := foxColumnMatrix₂ p M M' z Ψ2) hIsHolomorphicOverRadius (fun f hf => (hDA f hf).1) hΨ hdl hTh h1)⟩
  · obtain ⟨u, hu, e⟩ := eigensection_comparison_surjective hyp180 hL hL0 hdec hindn hindq hΘ hΨΘ hΘΘ' hdl hdj hTh hT0
      ((holomorphicClosure_mem_KK_iff hIsHolomorphicOverRadius hL _ _ y w).1 hw)
    exact ⟨u, (holomorphicClosure_mem_KK_iff hyp180 hL0 _ _ y u).2 hu, e⟩
  · have hT : Tors z.β ψ := by
      refine ⟨⟨k, hψ⟩, fun a ha => ?_⟩
      have h1 := hcb a
      rw [ha, norm_zero] at h1
      have h2 : ‖a‖ ≤ 0 := by nlinarith [norm_nonneg a]
      rw [norm_le_zero_iff.1 h2, AddChar.map_zero_eq_one]
    obtain ⟨-, -, hvm, hvC, -⟩ := hPsi ψ hT
    have hv0 : val z.β ψ 0 = 0 := by simpa using hvC 0
    refine ⟨Matrix.of fun r l => val z.β ψ (foxColumnMatrix₂ p M M' z Ψ2 r (Sum.inl l)), fun u hH => funext fun r => ?_⟩
    have := map_sum_and_pred_sum (val z.β ψ) (fun f g hf hg => ⟨(hvm f g hf hg).1, hol_add_of_closed hIsHolomorphicOverRadius hf hg⟩) hol_zero_series hv0
      Finset.univ (fun l => foxColumnMatrix₂ p M M' z Ψ2 r (Sum.inl l) * u l)
      fun l _ => hol_mul_of_closed hIsHolomorphicOverRadius (hΨ r _) ((hDA _ (hH l)).1)
    refine this.1.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [(hvm _ _ (hΨ r _) ((hDA _ (hH l)).1)).2, (hDA _ (hH l)).2 ψ hψ]
    rfl

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.SublatticeModule
