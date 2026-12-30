import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixIntertwining


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

noncomputable section

theorem theta_main_atEveryPrime (p : ℕ) [Fact p.Prime] : FoxBasisSublatticeOfInputsAtEveryPrime p := by
  classical
  intro _ hFun hC X M M' z k π hV hπ
  obtain ⟨hVo, hb, act, c, up, U, hP, hD, -⟩ := M.ex
  obtain ⟨hVo', hb', act', -, -, -, hP', -⟩ := M'.ex
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).mp hv).1
  obtain ⟨m, q, hB⟩ := th_bas hVo' hle hb'
  have hL := (hC X M z).2.2.1
  have hL0 := lin_comp_linearMap_eq_sum z.G.io hL π
  have hF' := hFun _ z.G.io _ z.β z.G.io_norm hL
  have hF0' := hFun _ z.G.io _ (fun a => z.β (π a)) z.G.io_norm hL0
  have hth := hF'.2.2.2.2.2.2.2.2.1
  have hF := fun f hf => (hF'.2.2.2.2.2.2.2.2.2 f hf).1
  have hF0 := fun f hf => (hF0'.2.2.2.2.2.2.2.2.2 f hf).1
  have tate : ∀ {h : ℕ} (f : padicIntMvPowerSeries p h), ∀ r ∈ admissibleNormRadii ℂ_[p] p,
      MvPowerSeries.map (GaussFieldAbelConverse.zc p) f ∈ tateAlgebraEqualRadius ℂ_[p] h r := fun f r hr =>
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.u_int_tate f (le_trans (by positivity) hr.1) hr.2.1
  have hcong : ∀ y ∈ M.V, ∀ y' ∈ M.V, Cong k (M.ab y) (M.ab y') ↔ y * y'⁻¹ ∈ M'.V := by
    intro y hy y' hy'
    have h1 := abelianCoords_mul hP.2.2.1 (M.V.mul_mem hy (M.V.inv_mem hy')) hy'
    rw [inv_mul_cancel_right] at h1
    rw [hV, h1]
    simp [Cong, M.V.mul_mem hy (M.V.inv_mem hy')]
  have h1 : M.ab 1 = 0 := abelianCoords_one hP.2.2.1
  clear hF' hF0'
  let g : Fin (m + 1) → X.F := Fin.cons 1 q
  have hg : ∀ i, g i ∈ M.V := Fin.cases M.V.one_mem fun j => (hB.2.2.1 j).1
  have hq0 : ∀ j, ¬ Cong k (M.ab (q j)) 0 := fun j h => by
    rw [← h1, hcong _ (hB.2.2.1 j).1 _ M.V.one_mem] at h
    exact (hB.2.2.1 j).2 (by simpa using h)
  have hqq : ∀ j j', Cong k (M.ab (q j)) (M.ab (q j')) → j = j' := fun j j' h =>
    (hB.2.2.2 _ (hB.2.2.1 j).1 (hB.2.2.1 j).2).unique (by simp)
      ((hcong _ (hB.2.2.1 j).1 _ (hB.2.2.1 j').1).mp h)
  have hon := th_onto X.hyp.1.2.2.1 hVo' hVo hB hb hP'.2.2.1
  have hsec := fun t : Fin (M'.R + m) => (Submodule.mem_span_range_iff_exists_fun _).mp
    (hon ▸ Submodule.mem_top (x := Pi.single t (1 : padicIntMvPowerSeries p M'.h)))
  choose cc hcc using hsec
  let J := th_J z.G.io z.β
  let J0 := th_J z.G.io fun a => z.β (π a)
  let D := foxDerivation hB.2.1 M'.ab M.V q
  have hexp : ∀ y ∈ M.V, ∀ r : Fin M.R, J (M.D y r) =
      ∑ t, foxColumnMatrix₂AtEveryPrime p M M' z (fun r j => J (M.D (q j) r)) r t * J0 (D y (finSumFinEquiv t)) := by
    intro y hy r
    have := th_exp hB hP'.2.2.1 (ab := M.ab) (fun i => π (Pi.single i 1))
      (fun v hv => by
        rw [hπ v hv]
        conv_lhs => rw [← Finset.univ_sum_single (M'.ab v), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one])
      (E := fun y => M.D y r) (fun v hv y hy => congrFun (hD.1 v hv y hy) r) (fun k => hD.2.2.2.1 k r) hy
    rw [Fintype.sum_sum_type]
    refine (congrArg J this).trans ?_
    simp only [map_add, map_sum, map_mul, foxColumnMatrix₂AtEveryPrime, Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, J, th_J_phi z.G.io z.β hth, ← th_J_eq]
    rfl
  refine ⟨m, m + 1, fun j => M.ab (q j), fun i => M.ab (g i), fun r j => J (M.D (q j) r),
    fun t u => J0 ((D (g u.1 * M.b u.2) - D (g u.1)) (finSumFinEquiv t)), fun u t => J0 (cc (finSumFinEquiv t) u),
    hq0, hqq, fun a => ?_, fun i i' => ?_, fun r j => ?_, fun t u => ⟨?_, ?_⟩, fun r u => ?_, ?_, fun j => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hP.2.2.2.1 a
    by_cases h : y ∈ M'.V
    · exact ⟨0, (hcong _ hy _ M.V.one_mem).mpr (by simpa using h)⟩
    · obtain ⟨j, hj, -⟩ := hB.2.2.2 y hy h
      exact ⟨j.succ, (hcong _ hy _ (hB.2.2.1 j).1).mpr hj⟩
  · refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) i'
    · exact fun _ => rfl
    · intro h
      refine absurd (fun l => ?_) (hq0 j')
      have := (h l).neg_right
      simpa [g, h1] using this
    · intro h
      exact absurd (by simpa [g, h1] using h) (hq0 j)
    · exact fun h => congrArg Fin.succ (hqq j j' h)
  · simp only [J, th_J_eq]; exact hF _ (tate _)
  · simp only [J0, th_J_eq]; exact hF0 _ (tate _)
  · simp only [J0, th_J_eq]; exact hF0 _ (tate _)
  · refine Matrix.mul_apply.trans ?_
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [← hexp _ (M.V.mul_mem (hg _) (M.b _).2), ← hexp _ (hg _), ← map_sub,
      hD.1 _ (hg _) _ (M.b u.2).2, hD.2.1 u.2]
    have e : M.D (g u.1) r + th p (M.ab (g u.1)) * (Pi.single u.2 1 : Fin M.R → padicIntMvPowerSeries p M.h) r -
        M.D (g u.1) r = if r = u.2 then th p (M.ab (g u.1)) else 0 := by
      simp [Pi.single_apply]
    refine (congrArg J e).trans ?_
    split_ifs
    · rw [th_J_eq, hth]
    · exact map_zero _
  · refine Matrix.ext fun t t' => Matrix.mul_apply.trans ?_
    have := congrArg J0 (congrFun (hcc (finSumFinEquiv t')) (finSumFinEquiv t))
    rw [Finset.sum_apply, map_sum] at this
    rw [Matrix.one_apply]
    refine (Finset.sum_congr rfl fun u _ => ?_).trans (this.trans ?_)
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
    · simp [Pi.single_apply, apply_ite J0]
  · simp only [J, th_J_eq]
    exact (hC X M z).2.2.2.2.2.1 _ (hB.2.2.1 j).1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def th_Psi_atEveryPrime (p : ℕ) [Fact p.Prime] : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M'.V ≤ M.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ Ψ : Matrix (Fin M.R) (Fin M'.R) (PowerSeries z.G.CC),
    (∀ r l, Ψ r l = onZ z.G.io z.β (M.D (M'.b l) r)) →
    Ψ.map (fun g => PowerSeries.X * PowerSeries.derivative (R := z.G.CC) g) + z.T * Ψ =
      Ψ * M'.T.map (onS z.G.io fun a => z.β (π a))
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k : ℕ} {π : M'.B →ₗ[ℤ_[p]] M.B}

theorem th_pi0_atEveryPrime (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) :
    ∃ π0 : M'.B →ₗ[ℤ_[p]] M.B, (∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) ∧ Function.Surjective π0 := by
  have h1 : ∀ i, ∃ t : M.B, (p : ℤ_[p]) ^ k • t = π (Pi.single i 1) := fun i => by
    obtain ⟨a, ha, e⟩ := (mem_range_projection_iff_congr_zero_atEveryPrime M M' k π hV hπ id _).mp ⟨Pi.single i 1, rfl⟩
    choose t ht using ha
    exact ⟨t, funext fun j => by have := ht j; rw [← id_eq a, ← e] at this; simpa using this.symm⟩
  choose t ht using h1
  have h2 : ∀ a, (p : ℤ_[p]) ^ k • (Pi.basisFun ℤ_[p] (Fin M'.h)).constr ℤ_[p] t a = π a := fun a =>
    LinearMap.congr_fun ((Pi.basisFun ℤ_[p] (Fin M'.h)).ext
      (f₁ := (p : ℤ_[p]) ^ k • (Pi.basisFun ℤ_[p] (Fin M'.h)).constr ℤ_[p] t) (f₂ := π) fun i => by
        rw [LinearMap.smul_apply, Module.Basis.constr_basis, ht, Pi.basisFun_apply]) a
  refine ⟨_, h2, fun a => ?_⟩
  obtain ⟨a', e⟩ := (mem_range_projection_iff_congr_zero_atEveryPrime M M' k π hV hπ id ((p : ℤ_[p]) ^ k • a)).mpr ⟨_, fun i => ⟨a i, by simp⟩, rfl⟩
  refine ⟨a', smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))) ?_⟩
  exact (h2 a').trans e.symm

theorem th_pair_atEveryPrime (hV : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {π0 : M'.B →ₗ[ℤ_[p]] M.B}
    (h0 : ∀ a, (p : ℤ_[p]) ^ k • π0 a = π a) (h1 : Function.Surjective π0) {act : OpenInertiaAction p M.h}
    (hP : Pair p X.ρ M.V act M.ab) (hint : ∀ σ (a : padicRationalSpace p M.h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    Pair p X.ρ M'.V act fun v => π0 (M'.ab v) := by
  obtain ⟨act', hP'⟩ := exists_action_pair_atEveryPrime M'
  have hk : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ u ∈ M'.V, X.ρ σ u ∈ M'.V := by
    intro σ hσ u hu
    obtain ⟨hu1, hu2⟩ := (hV u).mp hu
    refine (hV _).mpr ⟨(hP.2.1 σ hσ u).mpr hu1, fun i => ?_⟩
    choose t ht using hu2
    refine ⟨⟨act σ (fun j => (t j : ℚ_[p])) i, hint _ _ (fun j => (t j).2) i⟩, Subtype.ext ?_⟩
    refine (hP.2.2.2.2 σ hσ u hu1 i).trans ?_
    have : (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) = (p : ℚ_[p]) ^ k • fun j => (t j : ℚ_[p]) :=
      funext fun j => by rw [ht j]; simp
    rw [this, map_smul]
    refine Eq.trans ?_ (PadicInt.coe_mul _ _).symm
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]
    rfl
  refine ⟨hP.1, fun σ hσ u => ⟨fun h => ?_, hk σ hσ u⟩, fun i => ⟨?_, fun x hx y hy => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · simpa using hk σ⁻¹ (act.G.inv_mem hσ) _ h
  · exact ((continuous_apply i).comp π0.continuous_on_pi).comp_continuousOn
      (continuousOn_pi.mpr fun j => (hP'.2.2.1 j).1)
  · show π0 (M'.ab (x * y)) i = _
    rw [abelianCoords_mul hP'.2.2.1 hx hy, map_add, Pi.add_apply]
  · obtain ⟨a', rfl⟩ := h1 a
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    exact ⟨v, hv, rfl⟩
  · have e : ∀ u ∈ M'.V, (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) =
        (p : ℚ_[p]) ^ k • fun j => ((π0 (M'.ab u) j : ℤ_[p]) : ℚ_[p]) := fun u hu =>
      funext fun j => by rw [hπ u hu, ← h0]; simp
    have := hP.2.2.2.2 σ hσ v ((hV v).mp hv).1 i
    rw [e v hv, map_smul, congrFun (e _ (hk σ hσ v hv)) i] at this
    exact smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℚ_[p]))) this

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k : ℕ} {π π0 : M'.B →ₗ[ℤ_[p]] M.B}
  {D0 : X.F → Fin M'.R → padicIntMvPowerSeries p M.h} {T0 : Matrix (Fin M'.R) (Fin M'.R) (padicComplexPowerSeries p M.h)}

abbrev th_M0_atEveryPrime (hM0 : IsModAtEveryPrime X M'.V M.d M.e M'.R M'.b (fun v => π0 (M'.ab v)) D0 T0) : ModAtEveryPrime X :=
  ⟨M'.V, M.d, M.e, M'.R, M'.b, fun v => π0 (M'.ab v), D0, T0, hM0,
    M'.cap.1, fun y hy => by simp only [M'.cap.2 y hy, map_zero]⟩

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
    unfold ModAtEveryPrime.MarkedFormHasWeight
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

theorem split_of_atEveryPrime (hEx : MarkedGroupDataExistAtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hΨ : th_Psi_atEveryPrime p) : FoxSplittingSublatticeAtEveryPrime p := by
  intro X M M' z k π hV hπ
  obtain ⟨π0, h0, h1⟩ := th_pi0_atEveryPrime hV hπ
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  have hle : M'.V ≤ M.V := fun v hv => ((hV v).mp hv).1
  obtain ⟨D0, T0, hM0⟩ := (hEx.2.2.2 X).2.1 M'.V M.d M.e M'.R M'.b act (fun v => π0 (M'.ab v)) c up M'.ex.1
    M'.ex.2.1 M'.cap.1 (fun y hy => by simp only [M'.cap.2 y hy, map_zero]) (th_pair_atEveryPrime hV hπ h0 h1 hP hB.1.1) hB.1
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

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 Filter Topology AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Fox

noncomputable section

theorem split_main_atEveryPrime (p : ℕ) [Fact p.Prime] : FoxSplittingSublatticeOfInputsAtEveryPrime p := by
  intro hEx hFun hO hC hEq
  refine split_of_atEveryPrime hEx hC fun X M M' z π hle hπ Ψ hΨ => ?_
  have hp : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 : 2 ≤ p := X.hyp.1.1
    omega
  obtain ⟨act, c, up, U, hP, hFx, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨-, -, act', c', up', U', hP', hFx', hB'⟩ := M'.ex
  obtain rfl : Ψ = Matrix.of fun r l => onZ z.G.io z.β (M.D (M'.b l) r) := Matrix.ext hΨ
  exact foxMatrix_intertwines_senOperator_atEveryPrime hp hEq hO M M' z π hle hπ
    (hFun _ z.G.io _ z.β z.G.io_norm (hC X M z).2.2.1).2.2.2.2.2.2.2.2.1 hP hFx hB hc hP' hFx' hB'

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W72.Th

end
