import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O O' : OpenSubgroup X.F} {S S' : Submodule ℚ_[p] (X.F → ℚ_[p])} {f h : X.F → ℂ_[p]}
theorem eventually_inv_mul_action_mem (O : OpenSubgroup X.F) : ∀ᶠ e in 𝓝 1, ∀ y, y⁻¹ * KernelConj X.M e y ∈ O := by
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e y => y⁻¹ * KernelConj X.M e y ∈ O) fun y _ =>
    (continuous_snd.inv.mul (continuous_kernelConj_apply X.M continuous_fst continuous_snd)).continuousAt.eventually_mem (O.isOpen.mem_nhds (by simp))
theorem admissibleSpace_bot : IsStableFunctionSpace₂ O ⊥ := ⟨inferInstance, by rintro _ rfl; exact ⟨continuous_const, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, .of_forall (by rintro _ _ rfl; rfl)⟩
theorem admissibleSpace_sup (a : IsStableFunctionSpace₂ O S) (b : IsStableFunctionSpace₂ O S') : IsStableFunctionSpace₂ O (S ⊔ S') := by
  have := a.1
  have := b.1
  refine ⟨inferInstance, fun f m => ?_, (a.2.2.and b.2.2).mono fun e o f m => ?_⟩ <;> obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 m
  · have c := a.2.1 u hu
    have d := b.2.1 w hw
    exact ⟨c.1.add d.1, fun y o => by simp [c.2.1 y o, d.2.1 y o], fun x o => ⟨Submodule.add_mem_sup (c.2.2 x o).1 (d.2.2 x o).1, Submodule.add_mem_sup (c.2.2 x o).2 (d.2.2 x o).2⟩⟩
  · exact Submodule.add_mem_sup (o.1 u hu) (o.2 w hw)
theorem admissibleSpace_mul (a : IsStableFunctionSpace₂ O S) (b : IsStableFunctionSpace₂ O S') : IsStableFunctionSpace₂ O (S * S') := by
  refine ⟨Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 a.1).mul (Module.Finite.iff_fg.1 b.1)), fun f m => ?_, (a.2.2.and b.2.2).mono fun e o f m => ?_⟩
  · refine Submodule.mul_induction_on m (fun u hu w hw => ?_) fun u w c d => ⟨c.1.add d.1, fun y o => by simp [c.2.1 y o, d.2.1 y o], fun x o => ⟨add_mem (c.2.2 x o).1 (d.2.2 x o).1, add_mem (c.2.2 x o).2 (d.2.2 x o).2⟩⟩
    have c := a.2.1 u hu
    have d := b.2.1 w hw
    exact ⟨c.1.mul d.1, fun y o => by simp [c.2.1 y o], fun x o => ⟨Submodule.mul_mem_mul (c.2.2 x o).1 (d.2.2 x o).1, Submodule.mul_mem_mul (c.2.2 x o).2 (d.2.2 x o).2⟩⟩
  · exact Submodule.mul_induction_on (C := fun f => f ∘ KernelConj X.M e ∈ S * S') m (fun u hu w hw => Submodule.mul_mem_mul (o.1 u hu) (o.2 w hw)) fun _ _ c d => add_mem c d
def indicatorCompMap (R : Type) [Field R] (O : OpenSubgroup X.F) (φ : X.F → X.F) : (X.F → R) →ₗ[R] (X.F → R) where
  toFun f := (O : Set X.F).indicator (f ∘ φ)
  map_add' _ _ := by ext y; by_cases y ∈ O <;> simp [*]
  map_smul' _ _ := by ext y; by_cases y ∈ O <;> simp [*]
def complexSpanOfRational (S : Submodule ℚ_[p] (X.F → ℚ_[p])) : Submodule ℂ_[p] (X.F → ℂ_[p]) := .span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (X.F → ℚ_[p])))
theorem complexSpanOfRational_mono (a : S ≤ S') : complexSpanOfRational S ≤ complexSpanOfRational S' := Submodule.span_mono (Set.image_mono a)
def admissibleFunctions (O : OpenSubgroup X.F) : Submodule ℂ_[p] (X.F → ℂ_[p]) where
  carrier := {f | ∃ S, IsStableFunctionSpace₂ O S ∧ indicatorCompMap _ O id f ∈ complexSpanOfRational S}
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, admissibleSpace_sup a c, map_add (indicatorCompMap ℂ_[p] O id) _ _ ▸ add_mem (complexSpanOfRational_mono le_sup_left b) (complexSpanOfRational_mono le_sup_right d)⟩
  zero_mem' := ⟨_, admissibleSpace_bot, by simp⟩
  smul_mem' := fun r _ ⟨_, a, b⟩ => ⟨_, a, map_smul (indicatorCompMap ℂ_[p] O id) _ _ ▸ Submodule.smul_mem _ r b⟩
theorem isAdmissibleFunction_iff_dual_comp_mem {W : Type} [AddCommGroup W] [Module ℂ_[p] W] {c : X.F → W} : IsAdmissibleFunction O c ↔ Module.Finite ℂ_[p] W ∧ ∀ l : Dual ℂ_[p] W, l ∘ c ∈ admissibleFunctions O := by
  refine and_congr_right fun _ => ⟨fun ⟨S, a, b⟩ l => ⟨S, a, b l⟩, fun a => ?_⟩
  let b := finBasis ℂ_[p] W
  choose S hS hc using fun i => a (b.coord i)
  refine ⟨Finset.univ.sup S, Finset.sup_induction admissibleSpace_bot (fun _ c _ d => admissibleSpace_sup c d) fun i _ => hS i, fun l => ?_⟩
  change indicatorCompMap _ O id (l ∘ c) ∈ complexSpanOfRational _
  rw [show l ∘ c = ∑ i, l (b i) • (b.coord i ∘ c) by
    ext y
    conv_lhs => rw [Function.comp, ← b.sum_repr (c y), map_sum]
    simp [mul_comm], map_sum]
  exact sum_mem fun i _ => map_smul (indicatorCompMap ℂ_[p] O id) _ _ ▸ Submodule.smul_mem _ _ (complexSpanOfRational_mono (Finset.le_sup (Finset.mem_univ i)) (hc i))
theorem mul_mem_admissibleFunctions (a : f ∈ admissibleFunctions O) (b : h ∈ admissibleFunctions O) : f * h ∈ admissibleFunctions O := by
  obtain ⟨S, a, c⟩ := a
  obtain ⟨S', b, d⟩ := b
  refine ⟨_, admissibleSpace_mul a b, ?_⟩
  have := Submodule.mul_mem_mul c d
  rw [complexSpanOfRational, complexSpanOfRational, Submodule.span_mul_span] at this
  refine Set.mem_of_eq_of_mem ?_ (Submodule.span_mono ?_ this)
  · ext y; by_cases y ∈ O <;> simp [indicatorCompMap, *]
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, Submodule.mul_mem_mul hu hw, by ext y; simp⟩
theorem continuousOn_of_mem_admissibleFunctions (a : f ∈ admissibleFunctions O) : ContinuousOn f O := by
  obtain ⟨S, a, c⟩ := a
  have : Continuous (indicatorCompMap _ O id f) := Submodule.span_induction (p := fun u _ => Continuous u) (by rintro _ ⟨u, hu, rfl⟩; exact (continuous_algebraMap _ _).comp (a.2.1 u hu).1)
    continuous_const (fun _ _ _ _ c d => c.add d) (fun r _ _ c => c.const_smul r) c
  exact this.continuousOn.congr fun y o => by simp [indicatorCompMap, o]
theorem comp_mem_admissibleFunctions (a : f ∈ admissibleFunctions O) {φ : X.F → X.F} (c : Continuous φ) (m : ∀ y ∈ O', φ y ∈ O) (t : ∀ S, IsStableFunctionSpace₂ O S → (∀ x ∈ O', ∀ u ∈ S, (∃ w ∈ S, ∀ y, u (φ (x * y)) = w (φ y)) ∧ ∃ w ∈ S, ∀ y, u (φ (y * x)) = w (φ y)) ∧
    ∀ᶠ e in 𝓝 1, ∀ u ∈ S, ∃ w ∈ S, ∀ y, u (φ (KernelConj X.M e y)) = w (φ y)) : f ∘ φ ∈ admissibleFunctions O' := by
  obtain ⟨S, a, b⟩ := a
  obtain ⟨t, t'⟩ := t S a
  have := a.1
  have k : ∀ (ψ : X.F → X.F) u, (∀ y, ψ y ∈ O' ↔ y ∈ O') → (∃ w ∈ S, ∀ y, u (φ (ψ y)) = w (φ y)) → indicatorCompMap _ O' φ u ∘ ψ ∈ S.map (indicatorCompMap _ O' φ) := fun ψ u o ⟨w, hw, e⟩ =>
    ⟨w, hw, by ext y; by_cases y ∈ O' <;> simp [indicatorCompMap, *]⟩
  refine ⟨S.map (indicatorCompMap _ O' φ), ⟨inferInstance, ?_, (t'.and (eventually_inv_mul_action_mem O')).mono ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨O'.isClopen.continuous_indicator ((a.2.1 u hu).1.comp c), fun y o => by simp [indicatorCompMap, o], fun x o =>
      ⟨k _ u (fun _ => mul_mem_cancel_left o) (t x o u hu).1, k _ u (fun _ => mul_mem_cancel_right o) (t x o u hu).2⟩⟩
  · rintro e o _ ⟨u, hu, rfl⟩
    exact k _ u (fun y => by simpa using mul_mem_cancel_right (x := y⁻¹ * KernelConj X.M e y) (y := y) (o.2 y)) (o.1 u hu)
  have := Submodule.mem_map_of_mem (f := indicatorCompMap ℂ_[p] O' φ) b
  rw [complexSpanOfRational, Submodule.map_span] at this
  refine Set.mem_of_eq_of_mem ?_ (Submodule.span_mono ?_ this)
  · ext y; by_cases o : y ∈ O'
    · simp [indicatorCompMap, o, m y o]
    · simp [indicatorCompMap, o]
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, by ext y; by_cases y ∈ O' <;> simp [indicatorCompMap, *]⟩
theorem mem_admissibleFunctions_of_le (a : f ∈ admissibleFunctions O) (m : O' ≤ O) : f ∈ admissibleFunctions O' :=
  comp_mem_admissibleFunctions a continuous_id m fun _ s => ⟨fun x o u hu => ⟨⟨_, ((s.2.1 u hu).2.2 x (m o)).1, fun _ => rfl⟩, _, ((s.2.1 u hu).2.2 x (m o)).2, fun _ => rfl⟩, s.2.2.mono fun _ o u hu => ⟨_, o u hu, fun _ => rfl⟩⟩
theorem mem_admissibleFunctions_top_of_eventually_const (a : ∀ y, ∀ᶠ z in 𝓝 y, f z = f y) : f ∈ admissibleFunctions ⊤ := by
  classical
  have : ∀ᶠ x in 𝓝 1, ∀ y ∈ Set.univ, f (y * x) = f y := isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
    (((continuous_snd.mul continuous_fst).tendsto' (1, y) y (mul_one y)).eventually (a y)).mp ((continuous_snd.tendsto (1, y)).eventually (a y) |>.mono fun _ c d => d.trans c.symm)
  obtain ⟨U, hU, oU, m⟩ := mem_nhds_iff.1 this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU m
  let π := QuotientGroup.mk' N.toSubgroup
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  have := Fintype.ofFinite (X.F ⧸ N.toSubgroup)
  refine ⟨(LinearMap.funLeft ℚ_[p] ℚ_[p] π).range, ⟨inferInstance, ?_, (eventually_inv_mul_action_mem N.toOpenSubgroup).mono ?_⟩, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨(continuous_of_discreteTopology (f := u)).comp QuotientGroup.continuous_mk, fun y o => (o trivial).elim, fun x _ => ⟨⟨(u <| π x * ·), rfl⟩, (u <| · * π x), rfl⟩⟩
  · rintro e o _ ⟨u, rfl⟩
    exact ⟨u, funext fun y => congrArg u (QuotientGroup.eq.2 (o y))⟩
  rw [show indicatorCompMap _ ⊤ id f = ∑ q : X.F ⧸ N.toSubgroup, f q.out • (algebraMap ℚ_[p] ℂ_[p] ∘ Pi.single q 1 ∘ π) by
    ext y
    obtain ⟨x, e⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup y
    simp [indicatorCompMap, Pi.single_apply, apply_ite, π, e, hU (hN x.2) y trivial]]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨Pi.single q 1, rfl⟩, rfl⟩)
theorem mem_admissibleFunctions_of_isLocallyConstant (a : IsLocallyConstant fun y : O => f y) : f ∈ admissibleFunctions O := by
  obtain ⟨S, b, c⟩ := mem_admissibleFunctions_of_le (O' := O) (mem_admissibleFunctions_top_of_eventually_const (f := indicatorCompMap _ O id f) fun y => by
    by_cases o : y ∈ O
    · rw [← O.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, o⟩]
      exact (a.eventually_eq ⟨y, o⟩).mono fun z e => by simpa [indicatorCompMap, o] using e
    · filter_upwards [O.isClosed.isOpen_compl.mem_nhds o] with z e
      simp [indicatorCompMap, o, show z ∉ O from e]) le_top
  exact ⟨S, b, Set.mem_of_eq_of_mem (by ext y; by_cases y ∈ O <;> simp [indicatorCompMap, *]) c⟩
end
theorem k3_holds : ProPGrothendieck.IR.J2.K3 := by
  intro p _ g n X O _ W W' W'' _ _ _ _ _ _ F c c'
  simp only [isAdmissibleFunction_iff_dual_comp_mem]
  refine ⟨fun d h => ⟨F, fun l => h.elim (fun h => mem_admissibleFunctions_of_isLocallyConstant (h.comp l)) fun h => (h l).2 LinearMap.id⟩, fun ⟨a, h⟩ => ⟨fun O' o => ⟨a, fun l => mem_admissibleFunctions_of_le (h l) o⟩, ⟨a, fun l => ?_⟩, fun u o => ⟨a, fun l => ?_⟩,
    fun l => continuousOn_of_mem_admissibleFunctions (h l), fun ⟨a', h'⟩ => ⟨⟨inferInstance, fun l => ?_⟩, fun b => ⟨F, fun l => ?_⟩⟩⟩⟩
  · exact comp_mem_admissibleFunctions (h l) continuous_inv (fun _ => inv_mem) fun _ s => ⟨fun x o u hu => ⟨⟨_, ((s.2.1 u hu).2.2 _ (inv_mem o)).2, by simp⟩, _, ((s.2.1 u hu).2.2 _ (inv_mem o)).1, by simp⟩,
      s.2.2.mono fun _ o u hu => ⟨_, o u hu, by simp⟩⟩
  · exact comp_mem_admissibleFunctions (h l) (continuous_kernelConj_apply X.M continuous_const continuous_id) (fun y => (o y).2) fun _ s => ⟨fun x m w hw => ⟨⟨_, ((s.2.1 w hw).2.2 _ ((o x).2 m)).1, by simp⟩, _, ((s.2.1 w hw).2.2 _ ((o x).2 m)).2, by simp⟩,
      (((IsTopologicalGroup.continuous_conj u).tendsto' 1 1 (by simp)).eventually s.2.2).mono fun _ o w hw => ⟨_, o w hw, by simp⟩⟩
  · convert add_mem (h (l ∘ₗ LinearMap.inl _ _ _)) (h' (l ∘ₗ LinearMap.inr _ _ _)) using 1
    ext y; simp [← map_add]
  let e := finBasis ℂ_[p] W
  convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem_admissibleFunctions (h (e.coord i)) (h' (l ∘ₗ b (e i))) using 1
  ext y
  conv_lhs => rw [Function.comp, ← e.sum_repr (c y), map_sum, LinearMap.sum_apply, map_sum]
  simp
end ProPGrothendieck.IR.J2
