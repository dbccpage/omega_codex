import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.WeightHomomorphisms

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {h : ℕ}
theorem lt_form_add (c c' : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (c + c') a = form c a + form c' a := by
  simp [form, mul_add, Finset.sum_add_distrib]
theorem lt_form_smul (t : ℂ_[p]) (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : form (t • c) a = t * form c a := by
  simp [form, Finset.mul_sum, mul_left_comm]
theorem lt_form_zero (a : Fin h → ℤ_[p]) : form (0 : Fin h → ℂ_[p]) a = 0 := by simp [form]
theorem lt_form_sum {g : ℕ} (t : Fin g → ℂ_[p]) (c : Fin g → Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) :
    form (∑ l, t l • c l) a = ∑ l, t l * form (c l) a := by
  simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
theorem lt_form_single (c : Fin h → ℂ_[p]) (j : Fin h) : form c (Pi.single j 1) = c j := by
  simp [form, Pi.single_apply]
theorem lt_form_norm (c : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : ‖form c a‖ ≤ ‖c‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_padicIntCoe_le_one _)).trans (norm_le_pi_norm c j)
end

variable {X : AbsoluteGrothendieck.TM.Ctx p} (M : AbsoluteGrothendieck.TM.Mod X) {N : Subgroup X.F}

theorem lt_ev_cont (hV : M.V = N) (c : Fin M.h → ℂ_[p]) : ContinuousOn (fun y => form c (M.ab y)) N := by
  subst hV
  exact continuousOn_finsetSum _ fun j _ =>
    (continuous_padicIntCoe.comp_continuousOn (M.pair.2.2.1 j).1).mul continuousOn_const

theorem lt_ev_add (hV : M.V = N) (c : Fin M.h → ℂ_[p]) :
    ∀ x ∈ N, ∀ y ∈ N, form c (M.ab (x * y)) = form c (M.ab x) + form c (M.ab y) := by
  subst hV
  intro x hx y hy
  have := fun j => (M.pair.2.2.1 j).2 x hx y hy
  simp only [form, this, map_add, add_mul, Finset.sum_add_distrib]

theorem lt_ev_ext (hV : M.V = N) {c c' : Fin M.h → ℂ_[p]}
    (e : ∀ y ∈ N, form c (M.ab y) = form c' (M.ab y)) : c = c' := by
  subst hV
  funext j
  obtain ⟨y, hy, hj⟩ := M.pair.2.2.2.1 (Pi.single j 1)
  have := e y hy
  rwa [hj, lt_form_single, lt_form_single] at this

theorem lt_ev_wt (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (hV : M.V = N) (w : ℤ) (c : Fin M.h → ℂ_[p]) :
    WtF p M.act w c ↔ isWeightHomOn X N w fun y => form c (M.ab y) := by
  subst hV
  rw [← mem_weightHom_iff_isWeightHomOn]
  exact ((hE X).2 M).2.2.1 w c

theorem lt_ev_ex (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (hV : M.V = N) (f : X.F → ℂ_[p]) (hc : ContinuousOn f N)
    (ha : ∀ x ∈ N, ∀ y ∈ N, f (x * y) = f x + f y) : ∃ c : Fin M.h → ℂ_[p], ∀ y ∈ N, form c (M.ab y) = f y := by
  subst hV
  obtain ⟨c, hc⟩ := ((hE X).2 M).2.2.2 (fun y => f y)
    ⟨continuousOn_iff_continuous_domRestrict.1 hc, fun x y => ha x x.2 y y.2⟩
  exact ⟨c, fun y hy => (congrFun hc ⟨y, hy⟩).symm⟩

theorem lt_ev_keep (hV : M.V = N) : ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ N, X.ρ τ u ∈ N := by
  subst hV
  exact (lt_ev X M.act.G_open).mono fun τ hτ u hu => (M.pair.2.1 τ hτ u).2 hu

theorem lt_B (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (hV : M.V = N) (v : X.F) (σ : X.H0) (hm : ∀ y ∈ N, v * X.ρ σ y * v⁻¹ ∈ N) :
    ∃ B : (Fin M.h → ℂ_[p]) →+ (Fin M.h → ℂ_[p]),
      (∀ c, ∀ y ∈ N, form (B c) (M.ab y) = ga σ⁻¹ (form c (M.ab (v * X.ρ σ y * v⁻¹)))) ∧
      (∀ (a : ℂ_[p]) c, B (a • c) = ga σ⁻¹ a • B c) ∧ (∀ c, ‖B c‖ ≤ ‖c‖) ∧
      ∀ c, WtF p M.act 1 c → WtF p M.act 1 (B c) := by
  choose B hB using fun c : Fin M.h → ℂ_[p] => lt_ev_ex M hE hV
    (fun y => ga σ⁻¹ (form c (M.ab (v * X.ρ σ y * v⁻¹))))
    ((galoisExtendCompletion_continuous _).comp_continuousOn ((lt_ev_cont M hV c).comp (lt_m_cont X v σ).continuousOn hm))
    (fun x hx y hy => by
      rw [← galoisAct_add, ← lt_ev_add M hV c _ (hm x hx) _ (hm y hy), map_mul]
      congr 3
      group)
  refine ⟨AddMonoidHom.mk' B fun c c' => lt_ev_ext M hV fun y hy => ?_, hB,
    fun a c => lt_ev_ext M hV fun y hy => ?_, fun c => ?_, fun c hc => ?_⟩
  · rw [lt_form_add, hB _ y hy, hB _ y hy, hB _ y hy, lt_form_add, galoisAct_add]
  · simp only [AddMonoidHom.mk'_apply]
    rw [lt_form_smul, hB _ y hy, hB _ y hy, lt_form_smul, galoisAct_mul]
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    obtain ⟨y, hy, hj⟩ := M.pair.2.2.2.1 (Pi.single j 1)
    simp only [AddMonoidHom.mk'_apply]
    rw [← lt_form_single (B c) j, ← hj, hB _ y (hV ▸ hy), norm_galoisAct]
    exact lt_form_norm _ _
  · rw [lt_ev_wt M hE hV] at hc ⊢
    exact lt_congr (lt_twist (hV ▸ M.V_open) (lt_ev_keep M hV) v σ hm hc) (hB c)

theorem lt_r (hE : AbsoluteGrothendieck.TM.MetabelianModulesExist p) (hV : M.V = N) (v : X.F) :
    ∃ r : (Fin M.h → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.h → ℂ_[p]), (∀ y ∈ N, v * y * v⁻¹ ∈ N) →
      (∀ c, ∀ y ∈ N, form (r c) (M.ab y) = form c (M.ab (v * y * v⁻¹))) ∧
      ∀ c, WtF p M.act 1 c → WtF p M.act 1 (r c) := by
  by_cases hm : ∀ y ∈ N, v * y * v⁻¹ ∈ N
  · obtain ⟨B, h1, h2, -, h4⟩ := lt_B M hE hV v 1 (by simpa using hm)
    exact ⟨⟨B, fun a c => by simpa [galoisAct_one_apply] using h2 a c⟩, fun _ => ⟨fun c y hy => by simpa [galoisAct_one_apply] using h1 c y hy, h4⟩⟩
  · exact ⟨0, fun h => absurd h hm⟩

def lt_D (p : ℕ) [Fact p.Prime] : Set ℂ_[p] := {a | ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
  ∀ σ ∈ H, (σ : padicAbsGaloisGroup p) • a = a}

theorem lt_D_dense : Dense (lt_D p) := by
  refine Dense.mono ?_ (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p))
  rintro _ ⟨a, rfl⟩
  refine ⟨(MulAction.stabilizer (padicAbsGaloisGroup p) a).comap (padicInertiaSubgroup p).subtype,
    (stabilizer_isOpen_of_isIntegral a).preimage continuous_subtype_val, fun σ hσ => ?_⟩
  exact (padicAbsGalois_smul_coe _ a).trans (congrArg _ hσ)

theorem lt_S_add {h : ℕ} (act : OpenInertiaAction p h) (c c' : Fin h → ℂ_[p]) (hc : WtF p act 1 c) (hc' : WtF p act 1 c') :
    WtF p act 1 (c + c') := by
  obtain ⟨H, h1, h2, h3⟩ := hc
  obtain ⟨H', h1', -, h3'⟩ := hc'
  refine ⟨H ⊓ H', h1.inter h1', inf_le_left.trans h2, fun σ hσ a => ?_⟩
  rw [lt_form_add, lt_form_add, h3 σ hσ.1, h3' σ hσ.2]
  simp only [padicAbsGalois_smul_def, map_add, mul_add]

theorem lt_S_smul {h : ℕ} (act : OpenInertiaAction p h) (t : ℂ_[p]) (ht : t ∈ lt_D p) (c : Fin h → ℂ_[p])
    (hc : WtF p act 1 c) : WtF p act 1 (t • c) := by
  obtain ⟨H, h1, h2, h3⟩ := hc
  obtain ⟨H', h1', h3'⟩ := ht
  refine ⟨H ⊓ H', h1.inter h1', inf_le_left.trans h2, fun σ hσ a => ?_⟩
  rw [lt_form_smul, lt_form_smul, h3 σ hσ.1]
  have := h3' σ hσ.2
  simp only [padicAbsGalois_smul_def, map_mul] at this ⊢
  rw [this]
  ring

end
end AbsoluteGrothendieck.TM.HolonomyTower.Lat
