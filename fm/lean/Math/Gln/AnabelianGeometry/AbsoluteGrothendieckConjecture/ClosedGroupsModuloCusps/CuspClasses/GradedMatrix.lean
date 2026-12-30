import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.PointLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.JetsModuloSpan

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (GaussField₂ Hol Tors val es expSeries_add₅ expSeries_zero₅ Eqv onZ onS dd dZ chi form toV beta ThetaConnection IsEig Eig KK EigBasis eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (exponentialProperties independentEigensectionFamily y_rad cusp_vectors_linearIndependent)
noncomputable section
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint res)
variable {p : ℕ} [Fact p.Prime]

theorem exists_ringHom_eq_res_iA {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ} (io : ℂ_[p] →+* CC)
    (β : (Fin h → ℤ_[p]) → CC) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) :
    ∃ j : padicIntMvPowerSeries p h →+* PowerSeries CC, ∀ f, j f = res p io β ζ (iA p f) := by
  obtain ⟨hH, -, -, -, -, hs⟩ := TransportRankOne.torsionTranslationRingHom_main p h
  obtain ⟨-, hs1, hs2, -⟩ := hs ζ hζ
  let j : padicIntMvPowerSeries p h →+* padicComplexPowerSeries p h :=
    { toFun := fun g => AbsoluteGrothendieck.L0.shift p ζ (iA p g)
      map_one' := by simpa [iA] using hs2 1
      map_zero' := by simpa [iA] using hs2 0
      map_mul' := fun a b => by rw [← (hs1 _ _ (hH a) (hH b)).2, iA, map_mul]; rfl
      map_add' := fun a b => by rw [← (hs1 _ _ (hH a) (hH b)).1, iA, map_add]; rfl }
  exact ⟨(Sn.restrictionToSigmaHom io β).comp j, fun _ => Sn.restrictionToSigmaHom_apply _ _ _⟩

theorem eucl_ab_pow {X : Ctx p} (M : Mod X) {v : X.F} (hv : v ∈ M.V) (m : ℕ) :
    M.ab (v ^ m) = (m : ℤ_[p]) • M.ab v := by
  induction m with
  | zero => simp [abelianCoords_one (isHom_abelianization_coord M)]
  | succ m ih => rw [pow_succ, abelianCoords_mul (isHom_abelianization_coord M) (M.V.pow_mem hv m) hv, ih, Nat.cast_succ, add_smul, one_smul]

section
variable {X : Ctx p} {M M' : Mod X} (z : Pt M) {π : M'.B →ₗ[ℤ_[p]] M.B} {c' : Fin (M.d + 1) → Fin M'.h → ℂ_[p]}

theorem linearIndependent_pullback_forms (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (hc' : ∀ k a, form (c' k) a = form (z.c k) (π a)) :
    LinearIndependent ℂ_[p] c' := by
  have hVo := M'.ex.1
  refine Fintype.linearIndependent_iff.2 fun t ht => Fintype.linearIndependent_iff.1 z.c_ind t (funext fun i => ?_)
  obtain ⟨-, -, act0, -, -, -, hP0, -⟩ := M.ex
  obtain ⟨v, hv, hv1⟩ := hP0.2.2.2.1 (Pi.single i 1)
  have : Finite (X.F ⧸ M'.V) := M'.V.quotient_finite_of_isOpen hVo
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := M'.V)) v
  have h3 : ∑ k, t k * form (c' k) (M'.ab (v ^ m)) = 0 := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h4 := congrFun ht l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
    simp only [mul_left_comm (t _), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ h4
  have h5 : ∀ k, form (c' k) (M'.ab (v ^ m)) = m * z.c k i := fun k => by
    rw [hc', ← hπ _ hm, eucl_ab_pow M hv, hv1]
    simp [form, Pi.single_apply, apply_ite]
  simp only [h5, mul_left_comm (t _), ← Finset.mul_sum] at h3
  simpa using (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 m0.ne')

theorem eucl_pull_wt (hle : M'.V ≤ M.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (hc' : ∀ k a, form (c' k) a = form (z.c k) (π a)) {act' : OpenInertiaAction p M'.h} (hP' : Pair p X.ρ M'.V act' M'.ab)
    (k : Fin (M.d + 1)) : AbsoluteGrothendieck.T0.WtF p act' 1 (c' k) := by
  obtain ⟨H, b1, b2, ⟨b3, b4⟩, b5⟩ := z.c_wt k
  have he : (fun v : M'.V => form (c' k) (M'.ab v)) =
      fun v : M'.V => form (z.c k) (M.ab v) := funext fun v => by rw [hc', hπ v v.2]
  rw [OpenSubgroupModule.OpenSubgroupAbelianisation.ab_wt hP', he]
  refine ⟨H, b1, b2, ⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
  · have hi : Continuous fun v : M'.V => (⟨v, hle v.2⟩ : M.V) := continuous_subtype_val.subtype_mk _
    have h := b3.comp hi
    simp only [Function.comp_def] at h
    exact h
  · have h := b4 ⟨u, hle u.2⟩ ⟨v, hle v.2⟩
    simp only [Subgroup.coe_mul] at h ⊢
    exact h
  · have h := b5 σ hσ ⟨u, hle u.2⟩ (hle hu)
    simp only at h ⊢
    exact h

theorem eucl_Gr_ex (hM : Mark_Cut p) (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) (hle : M'.V ≤ M.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {β : M'.B → z.G.CC} (hβ : β = fun a : M'.B => z.β (π a))
    {ζ : Fin M'.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) :
    ∃ T', Grd z.G.FF β (M'.T.map (res p z.G.io β ζ)) (M'.dz z.G β ζ) (M'.TranslateCuspSpan z.G β ζ) T' := by
  obtain ⟨g, f, α0, β0, y, h1, h2⟩ := hM X M'
  obtain ⟨hVo, -, act, c, up, U, hP, hX, hB⟩ := M'.ex
  obtain ⟨n, act', N, a1, a3, -, hI, -⟩ := hD X M' act c up U hP hX hB g f α0 β0 y h1 h2
  have hP' : Pair p X.ρ M'.V act' M'.ab := ⟨a1.trans hP.1, fun σ hσ => hP.2.1 σ (a1 hσ), hP.2.2.1, hP.2.2.2.1,
    fun σ hσ v hv i => by rw [a3 σ hσ]; exact hP.2.2.2.2 σ (a1 hσ) v hv i⟩
  obtain ⟨c', hc'⟩ : ∃ c' : Fin (M.d + 1) → Fin M'.h → ℂ_[p], ∀ k a, form (c' k) a = form (z.c k) (π a) :=
    ⟨fun k i => form (z.c k) (π (Pi.single i 1)), fun k a =>
      (W72.Fox.lin_comp_linearMap_eq_sum (RingHom.id _) (form_eq_sum_form_single (z.c k)) π a).symm⟩
  have hli := linearIndependent_pullback_forms z hπ hc'
  have hw := eucl_pull_wt z hle hπ hc' hP'
  have hβ' : β = fun a => ∑ k, z.G.θ k * z.G.io (form (c' k) a) := by
    rw [hβ]
    simp only [hc']
    rfl
  obtain ⟨T', hT⟩ := hL M'.h M'.R f n act' N U M'.T _ _ _ hI _ z.G c' β ζ (fun h => hli.ne_zero 0 (congrFun h 0)) hw
    (hli.comp _ Subtype.val_injective) hβ' hζ
  obtain ⟨j, hj⟩ := exists_ringHom_eq_res_iA z.G.io β hζ
  have h3 := eucl_map_span h2 j
  simp only [hj] at h3
  have h4 : cL z.G.io β ζ (fun k => M'.D (y k)) = M'.TranslateCuspSpan z.G β ζ := h3.symm
  rw [h4] at hT
  exact ⟨T', hT⟩
end

theorem eucl_Gr (hM : Mark_Cut p) (hD : Dat_Cut p) (hL : GaussLineGradedMatrixExists p) : GradedOrGrowthStatement p := by
  intro X M M' z π β hle hπ hβ
  have key := fun ζ hζ => eucl_Gr_ex z hM hD hL hle hπ hβ (ζ := ζ) hζ
  refine ⟨?_, fun ζ hζ => Classical.epsilon_spec (key ζ hζ)⟩
  have e1 : res p z.G.io β 1 = onS z.G.io β := funext fun F => congrArg _ ((TransportRankOne.torsionTranslationRingHom_main p _).2.1 F)
  have e2 : ∀ F, res p z.G.io β 1 (iA p F) = onZ z.G.io β F := fun F => by rw [e1, iA, rankOneBaseCp_iota_eq_zc]; rfl
  have hlin : ∀ a, β a = ∑ i, z.G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1) := by
    rw [hβ]
    exact W72.Fox.lin_comp_linearMap_eq_sum _ (eucl_lin z) π
  have e3 : M'.dz z.G β 1 = fun r => es (β (M'.ab (M'.b r))) - 1 := funext fun r => by
    rw [Mod.dz, e2, (discFunctionProperties_holds₃ p z.G.CC z.G.io M'.h β z.G.io_norm hlin).2.2.2.2.2.2.2.2.1]
  have e4 : M'.TranslateCuspSpan z.G β 1 = M'.CuspSpanOnLine z.G β := by simp only [Mod.TranslateCuspSpan, Mod.CuspSpanOnLine, e2]
  have h := key 1 ⟨0, fun _ => one_pow _⟩
  rw [e1, e3, e4] at h
  exact Classical.epsilon_spec h

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
