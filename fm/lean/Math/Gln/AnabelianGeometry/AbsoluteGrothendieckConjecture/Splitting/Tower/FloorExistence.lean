import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.Floors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F}

theorem tw_form_add {n : ℕ} (c : Fin n → ℂ_[p]) (x y : Fin n → ℤ_[p]) :
    form c (x + y) = form c x + form c y := by
  simp only [form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem tw_form_smul {n : ℕ} (c : Fin n → ℂ_[p]) (t : ℤ_[p]) (x : Fin n → ℤ_[p]) :
    form c (t • x) = GaussFieldAbelConverse.zc p t * form c x := by
  simp only [form, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem padicInt_eq_zero_of_coe_complex_eq_zero {t : ℤ_[p]} (h : GaussFieldAbelConverse.zc p t = 0) : t = 0 := by
  have h1 : (algebraMap ℚ_[p] ℂ_[p]) ((t : ℚ_[p])) = 0 := h
  have h2 : ((t : ℚ_[p])) = 0 := (algebraMap ℚ_[p] ℂ_[p]).injective (h1.trans (map_zero _).symm)
  simpa using (show (t : ℚ_[p]) = 0 from h2)

def commonKernelOfForms₃ (n : ℕ) (S : Set (Fin n → ℂ_[p])) : Submodule ℤ_[p] (Fin n → ℤ_[p]) where
  carrier := {x | ∀ c ∈ S, form c x = 0}
  add_mem' := fun hx hy c hc => by rw [tw_form_add, hx c hc, hy c hc, add_zero]
  zero_mem' := fun c _ => by simp [form]
  smul_mem' := fun t x hx c hc => by rw [tw_form_smul, hx c hc, mul_zero]

instance instIsTorsionFreeQuotientCommonKernel (n : ℕ) (S : Set (Fin n → ℂ_[p])) :
    Module.IsTorsionFree ℤ_[p] ((Fin n → ℤ_[p]) ⧸ commonKernelOfForms₃ n S) where
  isSMulRegular r hr := by
    intro a b hab
    change r • a = r • b at hab
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
    rw [Submodule.Quotient.eq]
    intro c hc
    have h1 := hab c hc
    rw [← smul_sub, tw_form_smul] at h1
    exact (mul_eq_zero.1 h1).resolve_left fun h0 => hr.ne_zero (padicInt_eq_zero_of_coe_complex_eq_zero h0)

theorem tw_th_add {h : ℕ} (a b : Fin h → ℤ_[p]) : th p (a + b) = th p a * th p b :=
  AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul (p := p) a b

theorem tw_th_zero {h : ℕ} : th p (0 : Fin h → ℤ_[p]) = 1 := AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one (p := p)

theorem tw_psi {W : Subgroup F} {h : ℕ} (ab : F → Fin h → ℤ_[p])
    (hab : ∀ x ∈ W, ∀ y ∈ W, ab (x * y) = ab x + ab y) :
    ∃ ψ : W →* (padicIntMvPowerSeries p h)ˣ, ∀ v : W, (ψ v : padicIntMvPowerSeries p h) = th p (ab v) := by
  have h1 : ab 1 = 0 := by
    have := hab 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this
    simpa using this
  let u : W → (padicIntMvPowerSeries p h)ˣ := fun v => ⟨th p (ab v), th p (-ab v),
    by rw [← tw_th_add, add_neg_cancel, tw_th_zero], by rw [← tw_th_add, neg_add_cancel, tw_th_zero]⟩
  refine ⟨{ toFun := u, map_one' := Units.ext ?_, map_mul' := fun x y => Units.ext ?_ }, fun v => rfl⟩
  · show th p (ab 1) = 1
    rw [h1, tw_th_zero]
  · show th p (ab ((x : F) * y)) = th p (ab x) * th p (ab y)
    rw [hab _ x.2 _ y.2, tw_th_add]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem nonempty_floor_of_isOpen (hG : GalHypS p H0 F ρ) {W : Subgroup F} (hW : IsOpen (W : Set F)) {g : ℕ} {a b : Fin g → W}
    (hS : SurfSys p W g a b) : Nonempty (SurfaceTowerFloor p ρ W) := by
  classical
  obtain ⟨n, gg, π, hπ, -, hs, -, hz⟩ := AbsoluteGrothendieck.OpenSubgroupModule.OpenSubgroupAbelianisation.ab_dual hG hW
  let S : Set (Fin n → ℂ_[p]) := {c | ∃ φ ∈ HomsOfWeight₂ p ρ W 1, c = fun i => φ (gg i)}
  let Kb := commonKernelOfForms₃ n S
  let bQ := Module.finBasis ℤ_[p] ((Fin n → ℤ_[p]) ⧸ Kb)
  let h := Module.finrank ℤ_[p] ((Fin n → ℤ_[p]) ⧸ Kb)
  let f : Fin h → (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p] :=
    fun i => (Finsupp.lapply i) ∘ₗ bQ.repr.toLinearMap ∘ₗ Kb.mkQ
  have hf : ∀ i, Continuous (f i) := fun i => by
    have e : ⇑(f i) = fun x => ∑ j, x j • f i (fun k => if j = k then 1 else 0) :=
      funext fun x => LinearMap.pi_apply_eq_sum_univ (f i) x
    rw [e]
    fun_prop
  have hπv : ∀ x ∈ W, ∀ y ∈ W, π (x * y) = π x + π y := fun x hx y hy =>
    funext fun i => (hπ i).2 x hx y hy
  have hπc : ContinuousOn π W := continuousOn_pi.2 fun i => (hπ i).1
  let ab : F → Fin h → ℤ_[p] := fun y i => f i (π y)
  have habm : ∀ x ∈ W, ∀ y ∈ W, ab (x * y) = ab x + ab y := fun x hx y hy => funext fun i => by
    simp only [ab, Pi.add_apply]; rw [hπv x hx y hy, map_add]
  obtain ⟨ψ, hψ⟩ := tw_psi ab habm
  have hfz : ∀ x, (∀ i, f i x = 0) ↔ x ∈ Kb := fun x => by
    constructor
    · intro h0
      have h2 : bQ.repr (Kb.mkQ x) = 0 := Finsupp.ext fun i => h0 i
      have h3 : Kb.mkQ x = 0 := bQ.repr.injective (h2.trans (map_zero _).symm)
      exact (Submodule.Quotient.mk_eq_zero _).1 h3
    · intro hm i
      simp [f, (Submodule.Quotient.mk_eq_zero _).2 hm]
  refine ⟨⟨g, Sum.elim a (Sum.elim b Fin.elim0), hS, h, ab,
    fun i => ⟨(hf i).comp_continuousOn hπc, fun x hx y hy => congrFun (habm x hx y hy) i⟩,
    fun c => ?_, fun v => ?_, ψ, hψ⟩⟩
  · obtain ⟨x, hx⟩ := Kb.mkQ_surjective (bQ.repr.symm (Finsupp.equivFunOnFinite.symm c))
    obtain ⟨v, hv, hvx⟩ := hs x
    rw [Submodule.mkQ_apply] at hx
    exact ⟨v, hv, funext fun i => by simp [ab, f, hvx, hx]⟩
  · have e1 : ab v = 0 ↔ π v ∈ Kb := by
      rw [← hfz]
      exact ⟨fun h0 i => congrFun h0 i, fun h0 => funext h0⟩
    rw [e1]
    constructor
    · intro hm φ hφ
      have hh : isContinuousHomToCp p W φ := by obtain ⟨_, _, _, he⟩ := hφ; exact he.1
      rw [congrFun (hz φ hh) v]
      exact hm _ ⟨φ, hφ, rfl⟩
    · rintro h0 c ⟨φ, hφ, rfl⟩
      have hh : isContinuousHomToCp p W φ := by obtain ⟨_, _, _, he⟩ := hφ; exact he.1
      have h1 := h0 φ hφ
      rw [congrFun (hz φ hh) v] at h1
      exact h1

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingTower₂
