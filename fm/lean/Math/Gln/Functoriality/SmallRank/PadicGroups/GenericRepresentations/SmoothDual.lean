import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open SymplecticTransfer LB
section
open LocalHarmonicAnalysis.GelfandKazhdan
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {κ : G → ℂ} {N P : Subgroup G} {τ : G → G}
  {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {d : P → G} {S : Finset G}
theorem gelfandKazhdan_invariant_bilinForm_of_unitary (U : UnitaryFormData π ip) (H : GelfandKazhdanData P N τ κ d S) (h1 : ∀ u ∈ N, κ u * starRingEnd ℂ (κ u) = 1)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (hi : Irred π) {l : V →ₗ[ℂ] ℂ} (hl : IsEquivariantFunctional π N κ l)
    (h0 : l ≠ 0) : ∃ B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ, B ≠ 0 ∧ ∀ g y y', B (π g y) (π (τ g⁻¹) y') = B y y' := by
  classical
  have ind : ∀ x, ∃ f : SmoothFunctionSpace₂ G, ∃ c : ℂ, c ≠ 0 ∧ U.pf μ f x = c • x := fun x => by
    obtain ⟨K, a, b, c⟩ := U.sm _ ((U.ad.1 x).mem_nhds (by simp))
    refine ⟨⟨(K : Set G).indicator 1, mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => ?_,
      mem_of_superset (a.mem_nhds K.one_mem) fun k hk g => ?_, K, b, fun g hg => indicator_of_notMem hg _⟩,
      (μ.real K : ℝ), ?_, dual_ext fun m => ?_⟩
    · simp [indicator, K.mul_mem_cancel_right hk]
    · simp [indicator, K.mul_mem_cancel_left hk]
    · exact_mod_cast (ENNReal.toReal_ne_zero.2 ⟨a.measure_ne_zero μ ⟨1, K.one_mem⟩, b.measure_lt_top.ne⟩)
    · rw [U.dual_integratedAction, show (fun g => _) = (K : Set G).indicator fun _ => m x from funext fun g => by
        by_cases h : g ∈ K
        · simp [h, show π g x = x from c h]
        · simp [h], integral_indicator_const _ a.measurableSet]
      simp
  have sj : (U.representingVectorMap μ l).range = ⊤ := (hi.2 _ (by rintro g _ ⟨f, rfl⟩; exact ⟨_, U.representingVector_rightTranslate μ l f g⟩)).resolve_left
    fun e => h0 (LinearMap.ext fun x => by
      obtain ⟨f, c, a, b⟩ := ind x
      have := U.inner_representer_eq_heckeAction μ l f x
      rw [show U.w μ l f = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨f, rfl⟩, b] at this
      simpa [a] using this.symm)
  choose σ hσ using LinearMap.range_eq_top.1 sj
  let s : SmoothFunctionSpace₂ G →ₗ⋆[ℂ] SmoothFunctionSpace₂ G :=
    { toFun := fun f => st (H.ai.T f)
      map_add' := fun f f' => Subtype.ext (funext fun g => by simp)
      map_smul' := fun c f => Subtype.ext (funext fun g => by simp) }
  have sv : ∀ f g, (s f).1 g = starRingEnd ℂ (f.1 (τ g⁻¹)) := fun _ _ => rfl
  have ti : ∀ g, τ g⁻¹ = (τ g)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_left (by rw [← H.ai.mul]; simp [H.ai.one])
  have e : ∀ f f', U.representingVectorMap μ l f = U.representingVectorMap μ l f' → U.representingVectorMap μ l (s f) = U.representingVectorMap μ l (s f') := fun f f' h => by
    rw [← sub_eq_zero, ← map_sub] at h ⊢; rw [← map_sub]; exact U.key μ H h1 hi hl hl h0 h
  let A : V →ₗ⋆[ℂ] V :=
    { toFun := fun x => U.representingVectorMap μ l (s (σ x))
      map_add' := fun x y => by rw [← map_add, ← map_add]; exact e _ _ (by simp [hσ])
      map_smul' := fun c x => (e _ (starRingEnd ℂ c • σ x) (by simp [hσ])).trans (by simp) }
  have hA : ∀ f, A (U.representingVectorMap μ l f) = U.representingVectorMap μ l (s f) := fun f => e _ _ (hσ _)
  have eq : ∀ g x, A (π (τ g⁻¹) x) = π g (A x) := fun g x => by
    rw [← hσ x, hA]
    refine (congrArg A (U.representingVector_rightTranslate μ l _ _).symm).trans ((hA _).trans (Eq.trans (congrArg _ ?_) (U.representingVector_rightTranslate μ l _ g)))
    exact Subtype.ext (funext fun h => by simp [sv, H.ai.mul])
  let B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun := fun y => ip (A y), map_add' := by simp, map_smul' := by simp }
  refine ⟨B.flip, fun z => ?_, fun g y y' => ?_⟩
  · have := hi.1
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have h2 : A (A x) = x := by
      rw [← hσ x, hA, hA]; congr 1
      exact Subtype.ext (funext fun h => by simp [sv, ti, H.ai.inv])
    have := U.pos x hx
    have h3 : B.flip x (A x) = 0 := by rw [z]; rfl
    change ip (A (A x)) x = 0 at h3
    rw [h2] at h3; simp [h3] at this
  · show ip (A (π (τ g⁻¹) y')) (π g y) = ip (A y') y
    exact (congrArg (ip · (π g y)) (eq g y')).trans (U.inv g _ _)
end
open LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
def sd : Submodule ℂ (Module.Dual ℂ V) where
  carrier := {l | ∀ᶠ g in 𝓝 (1 : G), π.dual g l = l}
  zero_mem' := by simp
  add_mem' := fun a b => by filter_upwards [a, b] with g x y; simp only [map_add, x, y]
  smul_mem' := fun c _ a => a.mono fun g x => by simp only [map_smul, x]
theorem sd_inv : Inv π.dual (sd π) := fun h l a => by
  have : Tendsto (fun g : G => h⁻¹ * g * h) (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul continuous_id).mul continuous_const).tendsto' _ _ (by simp)
  filter_upwards [this.eventually a] with g x
  rw [← pi_mul, show g * h = h * (h⁻¹ * g * h) by group, pi_mul, x]
theorem sd_smooth : Smooth (sub π.dual _ (sd_inv π)) := smooth_iff.2 fun l => l.2.mono fun _ e => Subtype.ext e
variable {π}
theorem sd_val (g) (l : sd π) (x) : (sub π.dual _ (sd_inv π) g l).1 x = l.1 (π g⁻¹ x) := rfl
theorem dual_apply_ej_of_fixed (hs : Smooth π) {J : Subgroup G} (hJ : IsCompact (J : Set G)) {l : Module.Dual ℂ V}
    (h : ∀ j ∈ J, π.dual j l = l) (x) : l (ej hs hJ x) = l x := by
  rw [← sub_eq_zero, ← map_sub]
  exact coinvariantsKer_le₂ (S := LinearMap.ker l) (fun a ha ξ => by
    have := LinearMap.congr_fun (h _ (J.inv_mem ha)) ξ
    simpa [sub_eq_zero, Module.Dual.transpose_apply] using this) (ej_sub_mem_cv hs hJ x)
theorem sd_irr (sm : LocalHarmonicAnalysis.GelfandKazhdan.Small G) (ha : Admis π) (hi : Irred π) : Irred (sub π.dual _ (sd_inv π)) := by
  have := hi.1
  have hd := sd_smooth π
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    obtain ⟨J, a, b, c⟩ := sm _ (smooth_iff.1 ha.1 x)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
    refine ⟨⟨l ∘ₗ ej ha.1 b, mem_of_superset (a.mem_nhds J.one_mem) fun j hj => LinearMap.ext fun y =>
      congrArg l (ej_apply_translate ha.1 b (J.inv_mem hj) y)⟩, 0, fun e => ?_⟩
    have := LinearMap.congr_fun (congrArg Subtype.val e) x
    simp [ej_eq_self_of_mem_fx ha.1 b (show x ∈ fx π J from c), hl] at this
  rw [or_iff_not_imp_left]
  intro h0
  have sep : ∀ x, (∀ w ∈ W, w.1 x = 0) → x = 0 := fun x hx => by
    let A : Submodule ℂ V := ⨅ w : W, LinearMap.ker w.1.1
    have mA : ∀ x, x ∈ A ↔ ∀ w ∈ W, w.1 x = 0 := fun x => by simp [A]
    rcases hi.2 A fun g y hy => (mA _).2 fun w hw => by
      simpa [sd_val, Module.Dual.transpose_apply] using (show (w.1 : V → ℂ) (π g⁻¹⁻¹ y) = 0 from (mA _).1 hy _ (hW g⁻¹ w hw)) with e | e
    · simpa [e] using (mA x).2 hx
    · exact absurd (eq_bot_iff.2 fun w hw => Subtype.ext (LinearMap.ext fun y => (mA y).1 (by simp [e]) w hw)) h0
  refine eq_top_iff.2 fun l _ => ?_
  obtain ⟨J, a, b, c⟩ := sm _ l.2
  have := fd_adm ha a
  let r : sd π →ₗ[ℂ] Module.Dual ℂ (fx π J) := (fx π J).subtype.dualMap ∘ₗ (sd π).subtype
  have av : ∀ w : sd π, r (ej hd b w) = r w := fun w => by
    rw [← sub_eq_zero, ← map_sub]
    exact coinvariantsKer_le₂ (S := LinearMap.ker r) (fun a ha ξ => LinearMap.ext fun x => by
      show ξ.1 (π a⁻¹ x.1) - ξ.1 x.1 = 0
      rw [x.2 _ (J.inv_mem ha), sub_self]) (ej_sub_mem_cv hd b w)
  have top : W.map r = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W.map r), Submodule.dualAnnihilator_eq_top_iff,
      eq_bot_iff]
    intro x hx
    refine Subtype.ext (sep x.1 fun w hw => ?_)
    exact (Submodule.mem_dualCoannihilator _).1 hx _ ⟨w, hw, rfl⟩
  obtain ⟨w, hw, e⟩ : r l ∈ W.map r := by simp [top]
  have : l = ej hd b w := Subtype.ext (LinearMap.ext fun x => by
    rw [← dual_apply_ej_of_fixed ha.1 b (l := l.1) c, ← dual_apply_ej_of_fixed ha.1 b (l := (ej hd b w).1)
      (fun j hj => congrArg Subtype.val (ej_mem_fx hd b w j hj))]
    exact (LinearMap.congr_fun ((av w).trans e) ⟨_, ej_mem_fx ha.1 b x⟩).symm)
  exact this ▸ ej_mem_of_invariant hd b (fun j _ => hW j) hw
end AutomorphicRepresentationsGL.Red
