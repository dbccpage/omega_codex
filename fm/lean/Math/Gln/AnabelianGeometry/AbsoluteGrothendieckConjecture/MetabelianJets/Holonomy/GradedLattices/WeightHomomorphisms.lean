import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Transfer

namespace AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lt_chi (σ : padicInertiaSubgroup p) (k : ℤ) :
    (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ k : ℤ_[p]ˣ) : ℤ_[p]) = chi p (σ : padicAbsGaloisGroup p) ^ k := by
  have h := congrArg Units.val (map_zpow (Units.map (GaussFieldAbelConverse.zc p).toMonoidHom) (inertiaCyclotomicChar p σ) k)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h
  exact h

theorem galois_smul_padicIntCoe (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a :=
  padicAbsGalois_smul_algebraMap σ (a : ℚ_[p])

theorem norm_padicIntCoe_le_one (a : ℤ_[p]) : ‖GaussFieldAbelConverse.zc p a‖ ≤ 1 := by
  show ‖algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p])‖ ≤ 1
  rw [norm_algebraMap']
  exact a.2

theorem continuous_padicIntCoe : Continuous (GaussFieldAbelConverse.zc p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem lt_chi_mul (σ τ : padicAbsGaloisGroup p) : chi p (σ * τ) = chi p σ * chi p τ := by simp [chi]

theorem lt_chi_inv (σ : padicAbsGaloisGroup p) : chi p σ * chi p σ⁻¹ = 1 := by rw [← lt_chi_mul]; simp [chi]

section
variable {X : AbsoluteGrothendieck.TM.Ctx p} (σ : X.H0)
theorem galoisAct_eq_galoisExtendCompletion (x : ℂ_[p]) : ga σ x = galoisExtendCompletion ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) x := rfl
theorem galoisAct_add (x y : ℂ_[p]) : ga σ (x + y) = ga σ x + ga σ y := map_add (galoisExtendCompletion _) x y
theorem galoisAct_mul (x y : ℂ_[p]) : ga σ (x * y) = ga σ x * ga σ y := map_mul (galoisExtendCompletion _) x y
theorem galoisAct_one_apply (x : ℂ_[p]) : ga (1 : X.H0) x = x := (instMulSemiringActionAbsGaloisPadicComplex (p := p)).one_smul x
theorem galoisAct_galoisAct (τ : X.H0) (x : ℂ_[p]) : ga σ (ga τ x) = ga (σ * τ) x :=
  ((instMulSemiringActionAbsGaloisPadicComplex (p := p)).mul_smul _ _ x).symm
theorem norm_galoisAct (x : ℂ_[p]) : ‖ga σ x‖ = ‖x‖ := galoisExtendCompletion_norm _ x
theorem galoisAct_inv_cancel (x : ℂ_[p]) : ga σ (ga σ⁻¹ x) = x := by rw [galoisAct_galoisAct, mul_inv_cancel, galoisAct_one_apply]
theorem galoisAct_cyclotomicChar_zpow (τ : X.H0) (k : ℤ) : ga σ (ch τ ^ k) = ch τ ^ k := by
  rw [galoisAct_eq_galoisExtendCompletion, map_zpow₀]
  exact congrArg (· ^ k) (galois_smul_padicIntCoe _ _)
end

def isWeightHomOn (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (k : ℤ) (f : X.F → ℂ_[p]) : Prop :=
  ContinuousOn f W ∧ (∀ x ∈ W, ∀ y ∈ W, f (x * y) = f x + f y) ∧
    ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ W, X.ρ τ u ∈ W → f (X.ρ τ u) = ch τ ^ k * ga τ (f u)

theorem lt_nhds (X : AbsoluteGrothendieck.TM.Ctx p) {s : Set X.H0} (hs : s ∈ 𝓝 (1 : X.H0)) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → σ ∈ s := by
  obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).1 hs
  obtain ⟨U, hUt, hU, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.inter X.hyp.2.1)
    ⟨h1, X.H0.one_mem⟩
  exact ⟨H.toSubgroup, H.isOpen', fun σ hσ => (hH hσ).2, fun σ hσ => hts (hUt (hH hσ).1)⟩

theorem lt_ev (X : AbsoluteGrothendieck.TM.Ctx p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∀ᶠ τ : X.H0 in 𝓝 1, (τ : padicInertiaSubgroup p) ∈ H :=
  (hH.preimage continuous_subtype_val).mem_nhds H.one_mem

theorem mem_weightHom_iff_isWeightHomOn (X : AbsoluteGrothendieck.TM.Ctx p) (W : Subgroup X.F) (k : ℤ) (f : X.F → ℂ_[p]) :
    (fun y : W => f y) ∈ HomsOfWeight₂ p X.ρ W k ↔ isWeightHomOn X W k f := by
  constructor
  · rintro ⟨H, hH, -, ⟨hc, ha⟩, he⟩
    refine ⟨continuousOn_iff_continuous_domRestrict.2 hc, fun x hx y hy => ha ⟨x, hx⟩ ⟨y, hy⟩, ?_⟩
    filter_upwards [lt_ev X hH] with τ hτ u hu hu'
    have := he τ hτ ⟨u, hu⟩ hu'
    rw [lt_chi] at this
    exact this
  · rintro ⟨hc, ha, he⟩
    obtain ⟨H, hH, hle, hs⟩ := lt_nhds X he
    refine ⟨H, hH, hle, ⟨continuousOn_iff_continuous_domRestrict.1 hc, fun x y => ha x x.2 y y.2⟩, fun σ hσ u hu => ?_⟩
    rw [lt_chi]
    exact hs σ hσ u u.2 hu

theorem lt_congr {X : AbsoluteGrothendieck.TM.Ctx p} {W : Subgroup X.F} {k : ℤ} {f f' : X.F → ℂ_[p]} (hf : isWeightHomOn X W k f)
    (e : ∀ y ∈ W, f' y = f y) : isWeightHomOn X W k f' := by
  rw [← mem_weightHom_iff_isWeightHomOn] at hf ⊢
  rwa [show (fun y : W => f' y) = fun y : W => f y from funext fun y => e y y.2]

theorem lt_res {X : AbsoluteGrothendieck.TM.Ctx p} {W W' : Subgroup X.F} {k : ℤ} {f : X.F → ℂ_[p]} (hf : isWeightHomOn X W k f)
    (hle : W' ≤ W) : isWeightHomOn X W' k f :=
  ⟨hf.1.mono hle, fun x hx y hy => hf.2.1 x (hle hx) y (hle hy),
    hf.2.2.mono fun _ hτ u hu hu' => hτ u (hle hu) (hle hu')⟩

section
variable {F : Type} [Group F] {W : Subgroup F} {f : F → ℂ_[p]}
theorem lt_one (ha : ∀ x ∈ W, ∀ y ∈ W, f (x * y) = f x + f y) : f 1 = 0 := by
  have := ha 1 W.one_mem 1 W.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem lt_pow (ha : ∀ x ∈ W, ∀ y ∈ W, f (x * y) = f x + f y) {y : F} (hy : y ∈ W) (n : ℕ) :
    f (y ^ n) = n * f y := by
  induction n with
  | zero => simp [lt_one ha]
  | succ n ih => rw [pow_succ, ha _ (W.pow_mem hy n) _ hy, ih]; push_cast; ring
theorem lt_conj (ha : ∀ x ∈ W, ∀ y ∈ W, f (x * y) = f x + f y) {x y : F} (hx : x ∈ W) (hy : y ∈ W) :
    f (x * y * x⁻¹) = f y := by
  have h1 := ha x hx _ (W.inv_mem hx)
  rw [mul_inv_cancel, lt_one ha] at h1
  rw [ha _ (W.mul_mem hx hy) _ (W.inv_mem hx), ha _ hx _ hy]
  linear_combination -h1
end

theorem lt_rho_cont (X : AbsoluteGrothendieck.TM.Ctx p) (σ : X.H0) : Continuous fun y => X.ρ σ y :=
  (show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.2.2.2.2.1).comp
    (continuous_const.prodMk continuous_id)

theorem lt_m_cont (X : AbsoluteGrothendieck.TM.Ctx p) (v : X.F) (σ : X.H0) : Continuous fun y => v * X.ρ σ y * v⁻¹ :=
  (continuous_const.mul (lt_rho_cont X σ)).mul continuous_const

theorem lt_twist {X : AbsoluteGrothendieck.TM.Ctx p} {W : Subgroup X.F} {k : ℤ} {f : X.F → ℂ_[p]} (hW : IsOpen (W : Set X.F))
    (hk : ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ W, X.ρ τ u ∈ W) (v : X.F) (σ : X.H0)
    (hm : ∀ y ∈ W, v * X.ρ σ y * v⁻¹ ∈ W) (hf : isWeightHomOn X W k f) :
    isWeightHomOn X W k fun y => ga σ⁻¹ (f (v * X.ρ σ y * v⁻¹)) := by
  obtain ⟨hc, ha, he⟩ := hf
  refine ⟨(galoisExtendCompletion_continuous _).comp_continuousOn (hc.comp (lt_m_cont X v σ).continuousOn hm),
    fun x hx y hy => ?_, ?_⟩
  · beta_reduce
    rw [← galoisAct_add, ← ha _ (hm x hx) _ (hm y hy), map_mul]
    congr 2
    group
  · have h1 : ∀ᶠ τ : X.H0 in 𝓝 1, v * (X.ρ τ v)⁻¹ ∈ W := by
      have hc' : Continuous fun τ : X.H0 => v * (X.ρ τ v)⁻¹ :=
        continuous_const.mul ((show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.2.2.2.2.1).comp
          (continuous_id.prodMk continuous_const)).inv
      exact (hW.preimage hc').mem_nhds (by simp)
    have ht : Tendsto (fun τ : X.H0 => σ * τ * σ⁻¹) (𝓝 1) (𝓝 1) := by
      have : Continuous fun τ : X.H0 => σ * τ * σ⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
      simpa using this.tendsto 1
    filter_upwards [ht.eventually (h1.and (hk.and he))] with τ hτ u hu _
    obtain ⟨h2, h3, h4⟩ := hτ
    have e : v * X.ρ σ (X.ρ τ u) * v⁻¹ = (v * (X.ρ (σ * τ * σ⁻¹) v)⁻¹) * X.ρ (σ * τ * σ⁻¹) (v * X.ρ σ u * v⁻¹) *
        (v * (X.ρ (σ * τ * σ⁻¹) v)⁻¹)⁻¹ := by
      have : X.ρ (σ * τ * σ⁻¹) (X.ρ σ u) = X.ρ σ (X.ρ τ u) := by
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
      rw [map_mul (X.ρ (σ * τ * σ⁻¹)), map_mul (X.ρ (σ * τ * σ⁻¹)), map_inv (X.ρ (σ * τ * σ⁻¹)), this]
      group
    have e2 : ch (σ * τ * σ⁻¹) = ch τ := by
      show chi p (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)⁻¹) = _
      rw [lt_chi_mul, lt_chi_mul, mul_right_comm, lt_chi_inv, one_mul]
    rw [e, lt_conj ha h2 (h3 _ (hm u hu)), h4 _ (hm u hu) (h3 _ (hm u hu)), e2]
    rw [galoisAct_mul, galoisAct_cyclotomicChar_zpow, galoisAct_galoisAct, galoisAct_galoisAct, mul_assoc σ, inv_mul_cancel_left]

theorem lt_extend {X : AbsoluteGrothendieck.TM.Ctx p} {W N : Subgroup X.F} {f : X.F → ℂ_[p]} (fin : N.FiniteIndex) (hle : N ≤ W)
    (nor : ∀ v ∈ W, ∀ y ∈ N, v * y * v⁻¹ ∈ N) {m : ℕ} (hm0 : m ≠ 0) (hm : ∀ y ∈ W, y ^ m ∈ N)
    (hf : isWeightHomOn X N 1 f) (hinv : ∀ v ∈ W, ∀ y ∈ N, f (v * y * v⁻¹) = f y) :
    ∃ C : X.F → ℂ_[p], isWeightHomOn X W 1 C ∧ ∀ y ∈ N, C y = f y := by
  obtain ⟨hc, ha, he⟩ := hf
  obtain ⟨ψ, h1, h2⟩ := lt_ext (N.subgroupOf W) (fun w : W => f w) (fun x hx y hy => ha x hx y hy)
    (fun g x hx => hinv g g.2 x hx) ⟨fun y hy v => nor v v.2 y hy⟩
  have hm' : (m : ℂ_[p]) ≠ 0 := by exact_mod_cast hm0
  have h3 : ∀ y : W, (m : ℂ_[p])⁻¹ * f ((y : X.F) ^ m) = ψ y := by
    intro y
    have := lt_pow (W := ⊤) (f := ψ) (fun x _ y _ => h1 x y) (Subgroup.mem_top y) m
    rw [h2 (y ^ m) (hm y y.2)] at this
    rw [inv_mul_eq_iff_eq_mul₀ hm']
    exact this
  refine ⟨fun y => (m : ℂ_[p])⁻¹ * f (y ^ m), ⟨continuousOn_const.mul (hc.comp (continuous_pow m).continuousOn hm),
    fun x hx y hy => ?_, ?_⟩, fun y hy => ?_⟩
  · have h4 := h1 ⟨x, hx⟩ ⟨y, hy⟩
    rw [← h3, ← h3, ← h3] at h4
    simpa only [Subgroup.coe_mul, MulMemClass.mk_mul_mk] using h4
  · filter_upwards [he] with τ hτ u hu hu'
    have h4 := hm _ hu'
    rw [← map_pow] at h4 ⊢
    rw [hτ _ (hm u hu) h4]
    simp only [galoisAct_eq_galoisExtendCompletion, map_natCast, map_mul, map_inv₀]
    ring
  · exact (h3 ⟨y, hle hy⟩).trans (h2 _ hy)

end
end AbsoluteGrothendieck.TM.HolonomyTower.Lat
