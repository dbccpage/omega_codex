import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurLemma
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open ContinuousLinearMap (adjoint)
section line
variable {G : Type} [Group G] [TopologicalSpace G] (E : URep G)
theorem line (S : Submodule ℂ (E.E × E.E)) (hS : ∀ g, ∀ p ∈ S, (E.ρ g p.1, E.ρ g p.2) ∈ S) (D : Set E.E)
    (hD : ∀ z, (∀ d ∈ D, ⟪d, z⟫_ℂ = 0) → z = 0) (h : ∀ d ∈ D, ∃ C : ℝ, ∀ p ∈ S, ‖⟪d, p.2⟫_ℂ‖ ≤ C * ‖p.1‖) :
    ∃ c : ℂ, ∀ p ∈ S, p.2 = c • p.1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E.E E.E
  let Γ : Submodule ℂ (WithLp 2 (E.E × E.E)) := S.topologicalClosure.comap e.toLinearMap
  have : CompleteSpace Γ := IsClosed.completeSpace_coe (hs := S.isClosed_topologicalClosure.preimage e.continuous)
  let p1 : Γ →L[ℂ] E.E := (ContinuousLinearMap.fst ℂ _ _).comp (e.toContinuousLinearMap.comp Γ.subtypeL)
  let p2 : Γ →L[ℂ] E.E := (ContinuousLinearMap.snd ℂ _ _).comp (e.toContinuousLinearMap.comp Γ.subtypeL)
  have ip : ∀ x y : Γ, ⟪x, y⟫_ℂ = ⟪p1 x, p1 y⟫_ℂ + ⟪p2 x, p2 y⟫_ℂ := fun x y => rfl
  let U : G → Γ → Γ := fun g x => ⟨e.symm (E.ρ g (p1 x), E.ρ g (p2 x)), by
    have : MapsTo (fun p : E.E × E.E => (E.ρ g p.1, E.ρ g p.2)) (closure S) (closure S) :=
      MapsTo.closure (hS g) (by fun_prop)
    exact this x.2⟩
  have u1 : ∀ g x, p1 (U g x) = E.ρ g (p1 x) := fun _ _ => rfl
  have u2 : ∀ g x, p2 (U g x) = E.ρ g (p2 x) := fun _ _ => rfl
  have ai : ∀ g x y, ⟪E.ρ g x, y⟫_ℂ = ⟪x, E.ρ g⁻¹ y⟫_ℂ := fun g x y => by
    rw [← (E.ρ g⁻¹).inner_map_map]; congr 1
    exact congrArg (· x) ((map_mul E.ρ _ _).symm.trans (by simp) : E.ρ g⁻¹ * E.ρ g = 1)
  have ad : ∀ g x, adjoint p1 (E.ρ g x) = U g (adjoint p1 x) := fun g x => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left, ai, ← u1, ← ContinuousLinearMap.adjoint_inner_left, ip, ip, u1, u1, u2,
      u2, ai, ai]
  have inj : ∀ x, p1 x = 0 → x = 0 := fun x hx => by
    have : p2 x = 0 := hD _ fun d hd => by
      obtain ⟨C, hC⟩ := h d hd
      have := closure_minimal (t := {p : E.E × E.E | ‖⟪d, p.2⟫_ℂ‖ ≤ C * ‖p.1‖}) hC
        (isClosed_le (by fun_prop) (by fun_prop)) x.2
      change ‖⟪d, p2 x⟫_ℂ‖ ≤ C * ‖p1 x‖ at this
      simpa [hx] using this
    exact inner_self_eq_zero.1 (by rw [ip, hx, this]; simp : ⟪x, x⟫_ℂ = 0)
  obtain ⟨c1, h1⟩ := WhittakerFunctionals.schur_op E (p1 ∘L adjoint p1) fun g x => by simp [ad, u1]
  obtain ⟨c2, h2⟩ := WhittakerFunctionals.schur_op E (p2 ∘L adjoint p1) fun g x => by simp [ad, u2]
  have k : ∀ x, adjoint p1 (p1 x) = c1 • x := fun x => sub_eq_zero.1 (inj _ (by
    rw [map_sub, map_smul, ← h1]; simp))
  refine ⟨c2 / c1, fun p hp => ?_⟩
  let x : Γ := ⟨e.symm p, subset_closure hp⟩
  show p2 x = _ • p1 x
  by_cases c0 : c1 = 0
  · have : p1 x = 0 := inner_self_eq_zero.1 (by
      rw [← ContinuousLinearMap.adjoint_inner_left, k, c0]; simp : ⟪p1 x, p1 x⟫_ℂ = 0)
    simp [inj x this]
  · have := h2 (p1 x)
    rw [ContinuousLinearMap.comp_apply, k, map_smul] at this
    rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ c0]
theorem ai (g x y) : ⟪E.ρ g x, y⟫_ℂ = ⟪x, E.ρ g⁻¹ y⟫_ℂ := by
  rw [← (E.ρ g⁻¹).inner_map_map]; congr 1
  exact congrArg (· x) ((map_mul E.ρ _ _).symm.trans (by simp) : E.ρ g⁻¹ * E.ρ g = 1)
theorem dense_of (S : Submodule ℂ E.E) (hS : ∀ g, ∀ x ∈ S, E.ρ g x ∈ S) (h0 : ∃ x ∈ S, x ≠ 0) (z)
    (h : ∀ d ∈ S, ⟪d, z⟫_ℂ = 0) : z = 0 := by
  obtain ⟨x, hx, x0⟩ := h0
  have := (E.irr S.topologicalClosure S.isClosed_topologicalClosure fun g =>
    MapsTo.closure (hS g) (E.ρ g).continuous).resolve_left fun e =>
      x0 ((Submodule.eq_bot_iff _).1 e x (subset_closure hx))
  have hz : z ∈ closure (S : Set E.E) := by
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  exact inner_self_eq_zero.1 (closure_minimal (t := {d | ⟪d, z⟫_ℂ = 0}) h (isClosed_eq (by fun_prop) (by fun_prop)) hz)
end line
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
def IsContinuousCompactSupport₂ (a : G → ℂ) : Prop := Continuous a ∧ HasCompactSupport a
def CF {M : Type} [TopologicalSpace M] (f : M → G → ℂ) : Prop := (Continuous fun p : M × G => f p.1 p.2) ∧
  ∀ C : Set M, IsCompact C → ∃ K, IsCompact K ∧ ∀ m ∈ C, ∀ g ∉ K, f m g = 0
def Bd {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (P : (G → ℂ) →ₗ[ℂ] Y) : Prop :=
  ∀ K, IsCompact K → ∃ C : ℝ, ∀ a (B : ℝ), Continuous a → (∀ g ∉ K, a g = 0) → (∀ g, ‖a g‖ ≤ B) → ‖P a‖ ≤ C * B
variable {M : Type} [TopologicalSpace M] {f : M → G → ℂ}
theorem CF.cc (h : CF f) (m) : IsContinuousCompactSupport₂ (f m) := ⟨h.1.comp (Continuous.prodMk_right m),
  let ⟨K, a, b⟩ := h.2 _ (isCompact_singleton (x := m)); HasCompactSupport.intro a (b m rfl)⟩
theorem CF.comp (h : CF f) {M' : Type} [TopologicalSpace M'] {φ : M' → M} (hφ : Continuous φ) : CF fun m => f (φ m) :=
  ⟨h.1.comp (hφ.prodMap continuous_id), fun C hC => let ⟨K, a, b⟩ := h.2 _ (hC.image hφ)
    ⟨K, a, fun m hm => b _ ⟨m, hm, rfl⟩⟩⟩
theorem IsContinuousCompactSupport₂.cf {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : CF fun p : G × G => fun g => a (p.1 * g * p.2) :=
  ⟨h.1.comp (by fun_prop), fun C hC => ⟨_, ((hC.image continuous_fst).inv.mul h.2).mul (hC.image continuous_snd).inv,
    fun m hm g hg => image_eq_zero_of_notMem_tsupport fun e => hg ⟨_, ⟨m.1⁻¹, inv_mem_inv.2 ⟨m, hm, rfl⟩, _, e, rfl⟩,
      m.2⁻¹, inv_mem_inv.2 ⟨m, hm, rfl⟩, by simp [mul_assoc]⟩⟩⟩
theorem IsContinuousCompactSupport₂.cfR {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : CF fun k : G => fun g => a (g * k) := by
  simpa using h.cf.comp (φ := fun k : G => (1, k)) (by fun_prop)
theorem IsContinuousCompactSupport₂.cfL {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : CF fun k : G => fun g => a (k * g) := by
  simpa using h.cf.comp (φ := fun k : G => (k, 1)) (by fun_prop)
variable [LocallyCompactSpace M]
theorem CF.unif (h : CF f) (m) : ∃ K, IsCompact K ∧ ∀ ε > (0 : ℝ), ∀ᶠ m' in 𝓝 m, (∀ g ∉ K, f m' g - f m g = 0) ∧
    ∀ g, ‖f m' g - f m g‖ ≤ ε := by
  obtain ⟨C, c1, c2⟩ := exists_compact_mem_nhds m
  obtain ⟨K, k1, k2⟩ := h.2 C c1
  refine ⟨K, k1, fun ε e0 => ?_⟩
  have := k1.eventually_forall_of_forall_eventually (x₀ := m) (P := fun m' g => ‖f m' g - f m g‖ < ε) fun g _ =>
    ContinuousAt.eventually_lt (f := fun p : M × G => ‖f p.1 p.2 - f m p.2‖) (g := fun _ => ε)
      (h.1.sub ((h.cc m).1.comp continuous_snd)).norm.continuousAt continuousAt_const (by simpa using e0)
  filter_upwards [this, c2] with m' h1 h2
  have z : ∀ g ∉ K, f m' g - f m g = 0 := fun g hg => by simp [k2 _ h2 g hg, k2 _ (mem_of_mem_nhds c2) g hg]
  refine ⟨z, fun g => ?_⟩
  by_cases e : g ∈ K
  · exact (h1 g e).le
  · simp [z g e, e0.le]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {P : (G → ℂ) →ₗ[ℂ] Y}
theorem Bd.cont (hP : Bd P) (h : CF f) : Continuous fun m => P (f m) := continuous_iff_continuousAt.2 fun m => by
  obtain ⟨K, k1, k2⟩ := h.unif m
  obtain ⟨C, hC⟩ := hP K k1
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ < ε := Tendsto.eventually_lt_const e0
    (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
  obtain ⟨δ, d1, d2⟩ := (this.and self_mem_nhdsWithin).exists
  filter_upwards [k2 δ d2] with m' hm
  rw [dist_eq_norm, ← map_sub]
  exact (hC _ δ ((h.cc _).1.sub (h.cc _).1) hm.1 hm.2).trans_lt d1
open BoundedContinuousFunction in
def bc (a : G → ℂ) : G →ᵇ ℂ := open Classical in
  if h : IsContinuousCompactSupport₂ a then ofNormedAddCommGroup a h.1 _ (h.1.bounded_above_of_compact_support h.2).choose_spec else 0
theorem coe_boundedContinuous_of_compactSupport {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : ⇑(bc a) = a := by rw [bc, dif_pos h]; rfl
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {ν : Measure M} {c : M → ℂ} {C : Set M}
theorem int_w (hc : Integrable c ν) (hC : IsCompact C) (h0 : ∀ m ∉ C, c m = 0) {φ : M → Y} (hφ : Continuous φ) :
    Integrable (fun m => c m • φ m) ν := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
  refine (hc.norm.mul_const B).mono' (hc.1.smul hφ.aestronglyMeasurable) (.of_forall fun m => ?_)
  by_cases e : m ∈ C
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB m e) (norm_nonneg _)
  · simp [h0 m e]
open BoundedContinuousFunction in
theorem Bd.int [CompleteSpace Y] (hP : Bd P) (h : CF f) (hc : Integrable c ν) (hC : IsCompact C)
    (h0 : ∀ m ∉ C, c m = 0) : IsContinuousCompactSupport₂ (fun g => ∫ m, c m * f m g ∂ν) ∧
      P (fun g => ∫ m, c m * f m g ∂ν) = ∫ m, c m • P (f m) ∂ν := by
  obtain ⟨K, k1, k2⟩ := h.2 C hC
  obtain ⟨B, hB⟩ := hP K k1
  have fc : Continuous fun m => bc (f m) := continuous_iff_continuousAt.2 fun m => by
    obtain ⟨K, -, k2⟩ := h.unif m
    refine Metric.tendsto_nhds.2 fun ε e0 => (k2 (ε / 2) (by positivity)).mono fun m' hm => ?_
    refine ((dist_le (by positivity)).2 fun g => ?_).trans_lt (half_lt_self e0)
    rw [coe_boundedContinuous_of_compactSupport (h.cc _), coe_boundedContinuous_of_compactSupport (h.cc _), dist_eq_norm]; exact hm.2 g
  have i := int_w hc hC h0 fc
  have ev : ⇑(∫ m, c m • bc (f m) ∂ν) = fun g => ∫ m, c m * f m g ∂ν := funext fun g => by
    refine ((evalCLM ℂ g).integral_comp_comm i).symm.trans ?_
    simp [coe_boundedContinuous_of_compactSupport (h.cc _)]
  have z : ∀ g ∉ K, ∫ m, c m * f m g ∂ν = 0 := fun g hg => by
    rw [show (fun m => c m * f m g) = fun _ => 0 from funext fun m => by
      by_cases e : m ∈ C
      · simp [k2 m e g hg]
      · simp [h0 m e], integral_zero]
  refine ⟨⟨ev ▸ BoundedContinuousFunction.continuous _, HasCompactSupport.intro k1 z⟩, ?_⟩
  let X : Submodule ℂ (G →ᵇ ℂ) :=
    { carrier := {a | ∀ g ∉ K, a g = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun a b g hg => by simp [a g hg, b g hg]
      smul_mem' := fun _ _ b g hg => by simp [b g hg] }
  let Q : X →L[ℂ] Y := LinearMap.mkContinuous
    { toFun := fun a => P a.1
      map_add' := fun a b => map_add P _ _
      map_smul' := fun a b => map_smul P _ _ } B fun a => hB _ _ a.1.continuous a.2 a.1.norm_coe_le_norm
  refine SeparatingDual.eq_iff_forall_dual_eq (R := ℂ).2 fun l => ?_
  obtain ⟨l', hl, -⟩ := exists_extension_norm_eq X (l.comp Q)
  have := hl ⟨∫ m, c m • bc (f m) ∂ν, by rw [show ∀ a, a ∈ X ↔ ∀ g ∉ K, a g = 0 from fun _ => Iff.rfl, ev]; exact z⟩
  rw [← ev]
  refine this.symm.trans ?_
  rw [← l'.integral_comp_comm i, ← l.integral_comp_comm (int_w hc hC h0 (hP.cont h))]
  refine integral_congr_ae (.of_forall fun m => ?_)
  by_cases e : m ∈ C
  · have := hl ⟨bc (f m), by rw [show ∀ a, a ∈ X ↔ ∀ g ∉ K, a g = 0 from fun _ => Iff.rfl, coe_boundedContinuous_of_compactSupport (h.cc _)]; exact k2 m e⟩
    simp only [map_smul]; congr 1
    exact this.trans (congrArg (fun a => l (P a)) (coe_boundedContinuous_of_compactSupport (h.cc _)))
  · simp [h0 m e]
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped ContDiff
section sm
variable {Z V W W' : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {ρ : Z → V} {f : Z → W} {f' : Z → W'} {z : Z}
def IsSmoothViaAt (ρ : Z → V) (f : Z → W) (z : Z) : Prop := ∃ F : V → W, ContDiffAt ℝ ∞ F (ρ z) ∧ f =ᶠ[𝓝 z] fun y => F (ρ y)
theorem IsSmoothViaAt.congr (h : IsSmoothViaAt ρ f z) {g : Z → W} (e : g =ᶠ[𝓝 z] f) : IsSmoothViaAt ρ g z :=
  let ⟨F, a, b⟩ := h; ⟨F, a, e.trans b⟩
theorem smAt_of_contDiffAt {F : V → W} (h : ContDiffAt ℝ ∞ F (ρ z)) : IsSmoothViaAt ρ (fun y => F (ρ y)) z := ⟨F, h, .rfl⟩
theorem smAt_const_fun (c : W) : IsSmoothViaAt ρ (fun _ => c) z := ⟨fun _ => c, contDiffAt_const, .rfl⟩
theorem IsSmoothViaAt.comp (h : IsSmoothViaAt ρ f z) {u : W → W'} (hu : ContDiffAt ℝ ∞ u (f z)) : IsSmoothViaAt ρ (fun y => u (f y)) z :=
  let ⟨F, a, b⟩ := h; ⟨u ∘ F, ContDiffAt.comp _ (b.eq_of_nhds ▸ hu) a, b.mono fun y e => congrArg u e⟩
theorem IsSmoothViaAt.pair (h : IsSmoothViaAt ρ f z) (h' : IsSmoothViaAt ρ f' z) : IsSmoothViaAt ρ (fun y => (f y, f' y)) z :=
  let ⟨F, a, b⟩ := h; let ⟨F', a', b'⟩ := h'
  ⟨fun v => (F v, F' v), a.prodMk a', (b.and b').mono fun y e => Prod.ext e.1 e.2⟩
theorem IsSmoothViaAt.cont (hρ : Continuous ρ) (h : IsSmoothViaAt ρ f z) : ContinuousAt f z :=
  let ⟨F, a, b⟩ := h; (a.continuousAt.comp hρ.continuousAt).congr b.symm
theorem IsSmoothViaAt.pull {Z' V' : Type} [TopologicalSpace Z'] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ρ' : Z' → V'}
    {φ : Z' → Z} {z' : Z'} (h : IsSmoothViaAt ρ f (φ z')) (hφ : ContinuousAt φ z') (h' : IsSmoothViaAt ρ' (fun y => ρ (φ y)) z') :
    IsSmoothViaAt ρ' (fun y => f (φ y)) z' :=
  let ⟨F, a, b⟩ := h; (h'.comp a).congr (hφ.eventually b)
theorem IsSmoothViaAt.add {g : Z → W} (h : IsSmoothViaAt ρ f z) (h' : IsSmoothViaAt ρ g z) : IsSmoothViaAt ρ (fun y => f y + g y) z :=
  (h.pair h').comp (u := fun p => p.1 + p.2) (by fun_prop)
theorem IsSmoothViaAt.mul {f g : Z → ℂ} (h : IsSmoothViaAt ρ f z) (h' : IsSmoothViaAt ρ g z) : IsSmoothViaAt ρ (fun y => f y * g y) z :=
  (h.pair h').comp (u := fun p => p.1 * p.2) (by fun_prop)
theorem smAt_pi_of_forall {I : Type} [Fintype I] {f : Z → I → W} (h : ∀ i, IsSmoothViaAt ρ (fun y => f y i) z) : IsSmoothViaAt ρ f z := by
  choose F a b using h
  exact ⟨fun v i => F i v, contDiffAt_pi.2 a, (eventually_all.2 b).mono fun y e => funext e⟩
theorem smAt_finset_sum {I : Type} (s : Finset I) {f : I → Z → W} (h : ∀ i ∈ s, IsSmoothViaAt ρ (f i) z) :
    IsSmoothViaAt ρ (fun y => ∑ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smAt_const_fun 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
theorem smAt_mul_of_tsupport {u h : Z → ℂ} (hh : ∀ z, IsSmoothViaAt ρ h z) (hu : ∀ z ∈ tsupport h, IsSmoothViaAt ρ u z) (z) :
    IsSmoothViaAt ρ (fun y => u y * h y) z := by
  by_cases e : z ∈ tsupport h
  · exact (hu z e).mul (hh z)
  · exact (smAt_const_fun 0).congr ((notMem_tsupport_iff_eventuallyEq.1 e).mono fun y e => by simp [e])
theorem hasDerivAt_comp_of_eventuallyEq {φ : ℝ → Z} {v : V} {F : V → W} (c : ContinuousAt φ 0) (e0 : φ 0 = z)
    (d : HasDerivAt (fun t => ρ (φ t)) v 0) (hF : DifferentiableAt ℝ F (ρ z)) (e : f =ᶠ[𝓝 z] fun y => F (ρ y)) :
    HasDerivAt (fun t => f (φ t)) (fderiv ℝ F (ρ z) v) 0 := by
  subst e0
  exact (hF.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq (c.eventually e)
theorem ev_gen (hρ : Continuous ρ) {φ : Z → ℝ → Z} {v : V → V} {F : V → W} (c : ∀ z, ContinuousAt (φ z) 0)
    (e0 : ∀ z, φ z 0 = z) (d : ∀ z, HasDerivAt (fun t => ρ (φ z t)) (v (ρ z)) 0) (hF : ContDiffAt ℝ ∞ F (ρ z))
    (e : f =ᶠ[𝓝 z] fun y => F (ρ y)) :
    (fun y => deriv (fun t => f (φ y t)) 0) =ᶠ[𝓝 z] fun y => fderiv ℝ F (ρ y) (v (ρ y)) := by
  have := ((hF.of_le (m := 1) (by simp)).eventually (by simp))
  filter_upwards [hρ.continuousAt.eventually this, e.eventuallyEq_nhds] with y h1 h2
  exact (hasDerivAt_comp_of_eventuallyEq (c y) (e0 y) (d y) (h1.differentiableAt (by simp)) h2).deriv
theorem contDiffAt_fderiv_apply_vectorField {F : V → W} {x} {v : V → V} (hF : ContDiffAt ℝ ∞ F x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ F y (v y)) x := (hF.fderiv_right (m := ∞) le_rfl).clm_apply hv
end sm
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A)
def fl (X Y : L.g) (g : G) (t : ℝ) : G := L.ex X t * g * L.ex Y t
def vf (X Y : L.g) (M : A) : A := X.1 * M + M * Y.1
def dd (X Y : L.g) (f : G → ℂ) (g : G) : ℂ := deriv (fun t => f (fl L X Y g t)) 0
def dw : List (L.g × L.g) → (G → ℂ) → G → ℂ
  | [], f => f
  | p :: w, f => dw w (dd L p.1 p.2 f)
def IsSmoothOnLieGroup (f : G → ℂ) : Prop := ∀ g, IsSmoothViaAt L.r f g
def SmoothTestFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | IsSmoothOnLieGroup L f ∧ HasCompactSupport f}
  zero_mem' := ⟨fun _ => smAt_const_fun 0, HasCompactSupport.zero⟩
  add_mem' := fun a b => ⟨fun g => (a.1 g).add (b.1 g), a.2.add b.2⟩
  smul_mem' := fun c _ b => ⟨fun g => (smAt_const_fun c).mul (b.1 g), b.2.mul_left (f := fun _ => c)⟩
variable {L} {f h : G → ℂ} {g : G} {X Y : L.g}
theorem continuous_twoSidedFlow (X Y g) : Continuous (fl L X Y g) := ((L.ex_cont X).mul continuous_const).mul (L.ex_cont Y)
theorem twoSidedFlow_zero (X Y g) : fl L X Y g 0 = g := by simp [fl, L.ex_zero]
theorem twoSidedFlow_add (X Y g s t) : fl L X Y g (t + s) = fl L X Y (fl L X Y g t) s := by
  simp only [fl]; rw [L.ex_add Y, add_comm, L.ex_add X]; simp only [mul_assoc]
theorem hasDerivAt_twoSidedFlow (X Y g) : HasDerivAt (fun t => L.r (fl L X Y g t)) (vf L X Y (L.r g)) 0 := by
  have := (((L.ex_d X 0).mul_const (L.r g)).mul (L.ex_d Y 0))
  simp only [fl, map_mul]
  exact this.congr_deriv (by simp [L.ex_zero, vf])
theorem contDiffAt_vf (X Y M) : ContDiffAt ℝ ∞ (vf L X Y) M := by unfold vf; fun_prop
theorem IsSmoothOnLieGroup.cont (h : IsSmoothOnLieGroup L f) : Continuous f := continuous_iff_continuousAt.2 fun g => (h g).cont L.emb.continuous
theorem isContinuousCompactSupport_of_smoothTest (h : f ∈ SmoothTestFunctions L) : IsContinuousCompactSupport₂ f := ⟨h.1.cont, h.2⟩
theorem comp_mem_smoothTestFunctions {a : A → ℂ} (h : L.Test a) : (fun g => a (L.r g)) ∈ SmoothTestFunctions L := ⟨fun g => smAt_of_contDiffAt h.1.contDiffAt, h.2⟩
theorem IsSmoothViaAt.hd (h : IsSmoothViaAt L.r f g) (X Y) : HasDerivAt (fun t => f (fl L X Y g t)) (dd L X Y f g) 0 :=
  let ⟨F, a, b⟩ := h
  (hasDerivAt_comp_of_eventuallyEq (continuous_twoSidedFlow X Y g).continuousAt (twoSidedFlow_zero ..) (hasDerivAt_twoSidedFlow ..) (a.differentiableAt (by simp)) b).differentiableAt.hasDerivAt
theorem flowDeriv_eventuallyEq_fderiv {F : A → ℂ} (hF : ContDiffAt ℝ ∞ F (L.r g)) (e : f =ᶠ[𝓝 g] fun y => F (L.r y)) (X Y) :
    dd L X Y f =ᶠ[𝓝 g] fun y => fderiv ℝ F (L.r y) (vf L X Y (L.r y)) :=
  ev_gen L.emb.continuous (fun z => (continuous_twoSidedFlow X Y z).continuousAt) (twoSidedFlow_zero X Y) (hasDerivAt_twoSidedFlow X Y) hF e
theorem IsSmoothViaAt.dd (h : IsSmoothViaAt L.r f g) (X Y) : IsSmoothViaAt L.r (dd L X Y f) g :=
  let ⟨F, a, b⟩ := h; ⟨_, contDiffAt_fderiv_apply_vectorField a (contDiffAt_vf X Y _), flowDeriv_eventuallyEq_fderiv a b X Y⟩
theorem IsSmoothOnLieGroup.hd (h : IsSmoothOnLieGroup L f) (X Y g t) : HasDerivAt (fun t => f (fl L X Y g t)) (dd L X Y f (fl L X Y g t)) t := by
  have := ((h (fl L X Y g t)).hd X Y)
  rw [← sub_self t] at this
  simpa [← twoSidedFlow_add] using this.comp_sub_const t t
theorem flowDeriv_congr (e : f =ᶠ[𝓝 g] h) (X Y) : dd L X Y f g = dd L X Y h g :=
  EventuallyEq.deriv_eq (((continuous_twoSidedFlow X Y g).tendsto' 0 g (twoSidedFlow_zero ..)).eventually e)
theorem flowDeriv_eq_zero_of_notMem_tsupport (e : g ∉ tsupport f) (X Y) : dd L X Y f g = 0 :=
  (flowDeriv_congr (notMem_tsupport_iff_eventuallyEq.1 e) X Y).trans (deriv_const _ _)
theorem flowDeriv_eq_zero_off_closed {K : Set G} (hK : IsClosed K) (e : ∀ g ∉ K, f g = 0) (X Y) : ∀ g ∉ K, dd L X Y f g = 0 := fun g hg =>
  flowDeriv_eq_zero_of_notMem_tsupport (fun o => hg (closure_minimal (fun x (hx : _ ≠ _) => by_contra fun c => hx (e x c)) hK o)) X Y
theorem dw_eq_zero_of_notMem_closed {K : Set G} (hK : IsClosed K) (w) : ∀ {f}, (∀ g ∉ K, f g = 0) → ∀ g ∉ K, dw L w f g = 0 := by
  induction w with
  | nil => exact fun e => e
  | cons p w ih => exact fun e => ih (flowDeriv_eq_zero_off_closed hK e _ _)
theorem tsupport_dd_subset (X Y) : tsupport (dd L X Y f) ⊆ tsupport f :=
  closure_minimal (fun x (hx : _ ≠ _) => by_contra fun c => hx (flowDeriv_eq_zero_of_notMem_tsupport c X Y)) isClosed_closure
theorem dd_mem_Tst (h : f ∈ SmoothTestFunctions L) (X Y) : dd L X Y f ∈ SmoothTestFunctions L :=
  ⟨fun g => (h.1 g).dd X Y, HasCompactSupport.intro h.2 fun g e => flowDeriv_eq_zero_of_notMem_tsupport e X Y⟩
theorem dw_mem_Tst (w) : ∀ {f}, f ∈ SmoothTestFunctions L → dw L w f ∈ SmoothTestFunctions L := by
  induction w with
  | nil => exact fun e => e
  | cons p w ih => exact fun e => ih (dd_mem_Tst e _ _)
theorem flowDeriv_add (a : IsSmoothViaAt L.r f g) (b : IsSmoothViaAt L.r h g) (X Y) : dd L X Y (f + h) g = dd L X Y f g + dd L X Y h g :=
  ((a.hd X Y).add (b.hd X Y)).deriv
theorem flowDeriv_smul (c : ℂ) (f) (X Y) : dd L X Y (c • f) = c • dd L X Y f := funext fun g => deriv_const_mul_field c
theorem flowDeriv_mul (a : IsSmoothViaAt L.r f g) (b : IsSmoothViaAt L.r h g) (X Y) :
    dd L X Y (fun y => f y * h y) g = dd L X Y f g * h g + f g * dd L X Y h g := by
  have := ((a.hd X Y).mul (b.hd X Y)).deriv
  rw [twoSidedFlow_zero] at this; exact this
theorem dd_mul_of_tsupport {u : G → ℂ} (hh : IsSmoothOnLieGroup L h) (hu : ∀ z ∈ tsupport h, IsSmoothViaAt L.r u z) (X Y) :
    dd L X Y (fun y => u y * h y) = fun g => dd L X Y u g * h g + u g * dd L X Y h g := funext fun g => by
  by_cases e : g ∈ tsupport h
  · exact flowDeriv_mul (hu g e) (hh g) X Y
  · rw [flowDeriv_eq_zero_of_notMem_tsupport e, image_eq_zero_of_notMem_tsupport e, flowDeriv_eq_zero_of_notMem_tsupport fun o => e (tsupport_mul_subset_right o)]; simp
theorem mul_mem_smoothTestFunctions {u : G → ℂ} (hh : h ∈ SmoothTestFunctions L) (hu : ∀ z ∈ tsupport h, IsSmoothViaAt L.r u z) : (fun y => u y * h y) ∈ SmoothTestFunctions L :=
  ⟨smAt_mul_of_tsupport hh.1 hu, hh.2.mul_left⟩
theorem dw_add_of_mem_Tst (w) : ∀ {f h}, f ∈ SmoothTestFunctions L → h ∈ SmoothTestFunctions L → dw L w (f + h) = dw L w f + dw L w h := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons p w ih =>
    intro f h a b
    rw [dw, show dd L p.1 p.2 (f + h) = dd L p.1 p.2 f + dd L p.1 p.2 h from funext fun g => flowDeriv_add (a.1 g) (b.1 g) _ _]
    exact ih (dd_mem_Tst a _ _) (dd_mem_Tst b _ _)
theorem dw_const_smul (c : ℂ) (w) : ∀ f, dw L w (c • f) = c • dw L w f := by
  induction w with
  | nil => exact fun _ => rfl
  | cons p w ih => exact fun a => by rw [dw, flowDeriv_smul, ih]; rfl
theorem integral_twoSidedFlow_deriv_eq_sub (h : IsSmoothOnLieGroup L f) (X Y g s) : ∫ t in (0 : ℝ)..s, dd L X Y f (fl L X Y g t) = f (fl L X Y g s) - f g := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.hd X Y g t)
    (((IsSmoothOnLieGroup.cont (fun g => (h g).dd X Y)).comp (continuous_twoSidedFlow X Y g)).intervalIntegrable _ _), twoSidedFlow_zero]
theorem IsSmoothViaAt.jet (h : IsSmoothViaAt L.r f g) : ∃ (Q : A →L[ℝ] A →L[ℝ] ℂ) (D : A →L[ℝ] ℂ), (∀ a b, Q a b = Q b a) ∧
    (∀ X Y, RealWhittakerUniqueness.dd L X Y f g = D (vf L X Y (L.r g))) ∧ ∀ X Y X' Y', RealWhittakerUniqueness.dd L X Y (RealWhittakerUniqueness.dd L X' Y' f) g =
      Q (vf L X Y (L.r g)) (vf L X' Y' (L.r g)) + D (vf L X' Y' (vf L X Y (L.r g))) := by
  obtain ⟨F, a, b⟩ := h
  refine ⟨fderiv ℝ (fderiv ℝ F) (L.r g), fderiv ℝ F (L.r g), (a.isSymmSndFDerivAt (by simp)).eq,
    fun X Y => (flowDeriv_eventuallyEq_fderiv a b X Y).eq_of_nhds, fun X Y X' Y' => ?_⟩
  rw [(flowDeriv_eventuallyEq_fderiv (contDiffAt_fderiv_apply_vectorField a (contDiffAt_vf X' Y' _)) (flowDeriv_eventuallyEq_fderiv a b X' Y') X Y).eq_of_nhds]
  have h1 := ((a.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (vf L X' Y') _ (L.r g) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (L.r g)).const_mul X'.1).add ((hasFDerivAt_id (𝕜 := ℝ) (L.r g)).mul_const' Y'.1)
  rw [(h1.clm_apply h2).fderiv]
  simp [vf, add_mul]; ring
def Fam (L : LG G A) {M : Type} [TopologicalSpace M] (f : M → G → ℂ) : Prop :=
  (∀ m, f m ∈ SmoothTestFunctions L) ∧ ∀ w, CF fun m => dw L w (f m)
variable {M : Type} [TopologicalSpace M]
theorem Fam.comp {f : M → G → ℂ} (h : Fam L f) {M' : Type} [TopologicalSpace M'] {φ : M' → M} (hφ : Continuous φ) :
    Fam L fun m => f (φ m) := ⟨fun m => h.1 _, fun w => (h.2 w).comp hφ⟩
theorem fam_of {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : M → V} (hρ : Continuous ρ) {f : M → G → ℂ}
    (h : ∀ p : M × G, IsSmoothViaAt (fun p : M × G => (ρ p.1, L.r p.2)) (fun p => f p.1 p.2) p)
    (s : ∀ C : Set M, IsCompact C → ∃ K, IsCompact K ∧ ∀ m ∈ C, ∀ g ∉ K, f m g = 0) : Fam L f := by
  have c : Continuous fun p : M × G => (ρ p.1, L.r p.2) := hρ.prodMap L.emb.continuous
  refine ⟨fun m => ⟨fun g => (h (m, g)).pull (φ := fun g => (m, g)) (by fun_prop)
    (smAt_of_contDiffAt (F := fun v => (ρ m, v)) (by fun_prop)), let ⟨K, a, b⟩ := s _ (isCompact_singleton (x := m))
      HasCompactSupport.intro a (b m rfl)⟩, fun w => ⟨?_, fun C hC => let ⟨K, a, b⟩ := s C hC
        ⟨K, a, fun m hm => dw_eq_zero_of_notMem_closed a.isClosed w (b m hm)⟩⟩⟩
  clear s
  induction w generalizing f with
  | nil => exact continuous_iff_continuousAt.2 fun p => (h p).cont c
  | cons q w ih =>
    refine ih (f := fun m => dd L q.1 q.2 (f m)) fun p => ?_
    obtain ⟨F, a, b⟩ := h p
    exact ⟨_, contDiffAt_fderiv_apply_vectorField (v := fun x => (0, vf L q.1 q.2 x.2)) a (contDiffAt_const.prodMk (by unfold vf; fun_prop)),
      ev_gen c (φ := fun p t => (p.1, fl L q.1 q.2 p.2 t)) (v := fun x => (0, vf L q.1 q.2 x.2))
        (fun z => (continuous_const.prodMk (continuous_twoSidedFlow _ _ _)).continuousAt) (fun z => by rw [twoSidedFlow_zero])
        (fun z => (hasDerivAt_const 0 (ρ z.1)).prodMk (hasDerivAt_twoSidedFlow q.1 q.2 z.2)) a b⟩
theorem smoothTest_family_twoSided_translate (h : f ∈ SmoothTestFunctions L) : Fam L fun p : G × G => fun g => f (p.1 * g * p.2) :=
  fam_of (ρ := fun p : G × G => (L.r p.1, L.r p.2)) (L.emb.continuous.prodMap L.emb.continuous)
    (fun p => (h.1 _).pull (φ := fun p : (G × G) × G => p.1.1 * p.2 * p.1.2) (by fun_prop) (by
      simp only [map_mul]; exact smAt_of_contDiffAt (F := fun v : (A × A) × A => v.1.1 * v.2 * v.1.2) (by fun_prop)))
    (isContinuousCompactSupport_of_smoothTest h).cf.2
theorem smoothTest_family_right_translate (h : f ∈ SmoothTestFunctions L) : Fam L fun k : G => fun g => f (g * k) := by
  simpa using (smoothTest_family_twoSided_translate h).comp (φ := fun k : G => (1, k)) (by fun_prop)
theorem smoothTest_family_left_translate (h : f ∈ SmoothTestFunctions L) : Fam L fun k : G => fun g => f (k * g) := by
  simpa using (smoothTest_family_twoSided_translate h).comp (φ := fun k : G => (k, 1)) (by fun_prop)
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped NNReal ENNReal
theorem anti_on {X Y : Type} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [BorelSpace Y] [Nonempty X] {f : X → Y} {t : Set X} {K : ℝ≥0} (h : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ K * dist (f x) (f y))
    (d : ℕ) : μH[d] t ≤ K ^ (d : ℝ) * μH[d] (f '' t) := by
  have inj : InjOn f t := fun x hx y hy e => by simpa [e] using h x hx y hy
  have l : LipschitzOnWith K (Function.invFunOn f t) (f '' t) := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [inj.leftInvOn_invFunOn hx, inj.leftInvOn_invFunOn hy]; exact h x hx y hy)
  have := l.hausdorffMeasure_image_le (d := d) (Nat.cast_nonneg _)
  rwa [inj.leftInvOn_invFunOn.image_image] at this
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A)
def Psi : {d : ℕ} → (Fin d → L.g) → (Fin d → ℝ) → G
  | 0, _, _ => 1
  | _ + 1, X, t => Psi (Fin.tail X) (Fin.tail t) * L.ex (X 0) (t 0)
def Graph : Prop := ∃ (κ : A →L[ℝ] L.g) (K : ℝ≥0), ∀ᶠ p : G × G in 𝓝 (1, 1), ‖L.r p.1 - L.r p.2‖ ≤ K * ‖κ (L.r p.1 - L.r p.2)‖
variable {L}
theorem Psi_cont : ∀ {d : ℕ} (X : Fin d → L.g), Continuous (Psi L X)
  | 0, _ => continuous_const
  | _ + 1, X => ((Psi_cont _).comp (continuous_pi fun _ => continuous_apply _)).mul ((L.ex_cont _).comp (continuous_apply 0))
theorem Psi_zero : ∀ {d : ℕ} (X : Fin d → L.g), Psi L X 0 = 1
  | 0, _ => rfl
  | _ + 1, X => by
    show Psi L _ 0 * L.ex _ 0 = 1
    rw [Psi_zero, L.ex_zero, mul_one]
theorem Psi_d : ∀ {d : ℕ} (X : Fin d → L.g), ∃ D : (Fin d → ℝ) →L[ℝ] A,
    HasStrictFDerivAt (fun t => L.r (Psi L X t)) D 0 ∧ ∀ t, D t = ∑ i, t i • (X i).1
  | 0, _ => ⟨0, hasStrictFDerivAt_const (L.r 1) _, by simp⟩
  | d + 1, X => by
    obtain ⟨D, h1, h2⟩ := Psi_d (Fin.tail X)
    let T : (Fin (d + 1) → ℝ) →L[ℝ] Fin d → ℝ := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
    have a := HasStrictFDerivAt.comp 0 (by rw [map_zero]; exact h1) T.hasStrictFDerivAt
    have b := HasStrictFDerivAt.comp (0 : Fin (d + 1) → ℝ) (hasStrictDerivAt_exp_smul_const (X 0).1 (0 : ℝ)).hasStrictFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) 0).hasStrictFDerivAt
    refine ⟨_, (a.mul' b).congr_of_eventuallyEq (.of_forall fun t => ?_), fun t => ?_⟩
    · simp only [Psi, map_mul, L.r_ex]; rfl
    · simp [h2, show Psi L (Fin.tail X) (fun _ => 0) = 1 from Psi_zero _, Fin.sum_univ_succ, T, Fin.tail]
theorem exists_lintegral_cube_le_mul_lintegral (hG : Graph L) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ (d : ℕ) (X : Fin d → L.g) (ε : ℝ) (c : ℝ≥0∞), 0 < ε ∧ c < ⊤ ∧ ∀ β : G → ℝ≥0∞, Measurable β → ∀ g,
      ∫⁻ t in Set.pi univ fun _ => Icc 0 ε, β (g * Psi L X t) ≤ c * ∫⁻ x, β x ∂μ := by
  borelize A
  have := haar_inv_of_right μ
  set d := Module.finrank ℝ L.g
  let b := Module.finBasis ℝ L.g
  obtain ⟨κ, K, hK⟩ := hG
  obtain ⟨D, h1, h2⟩ := Psi_d (L := L) b
  have me : MeasurableEmbedding L.r := L.emb.measurableEmbedding (by
    rw [← image_univ, ← iUnion_compactCovering, image_iUnion]
    exact MeasurableSet.iUnion fun i => ((isCompact_compactCovering G i).image L.emb.continuous).measurableSet)
  let m0 : Measure G := (μH[d] : Measure A).comap L.r
  have hm : ∀ s, m0 s = μH[d] (L.r '' s) := me.comap_apply _
  let e : L.g ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
  obtain ⟨U, hU, fU⟩ : ∃ U ∈ 𝓝 (1 : G), m0 U < ⊤ := by
    rw [nhds_prod_eq] at hK
    obtain ⟨U, u1, u2⟩ := (eventually_prod_self_iff (r := fun x y => ‖L.r x - L.r y‖ ≤ K * ‖κ (L.r x - L.r y)‖)).1 hK
    obtain ⟨C, c1, c2⟩ := exists_compact_mem_nhds (1 : G)
    refine ⟨U ∩ C, inter_mem u1 c2, ?_⟩
    rw [hm]
    refine (anti_on (f := fun a => e (κ a)) (K := K * ‖e.symm.toContinuousLinearMap‖₊) ?_ d).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top) ?_)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm, dist_eq_norm, ← map_sub e, ← map_sub κ, NNReal.coe_mul, mul_assoc]
      refine (u2 x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
      simpa using e.symm.toContinuousLinearMap.le_opNorm (e (κ (L.r x - L.r y)))
    · have := hausdorffMeasure_pi_real (ι := Fin d)
      rw [Fintype.card_fin] at this
      rw [this]
      exact (measure_mono (image_mono (image_mono inter_subset_right))).trans_lt
        ((c1.image L.emb.continuous).image (by fun_prop)).measure_lt_top
  obtain ⟨V0, v1, v2⟩ := exists_nhds_one_split hU
  obtain ⟨V, v3, v4, v5⟩ := local_compact_nhds v1
  obtain ⟨B0, hB⟩ := v5.exists_bound_of_continuousOn (f := fun g => L.r g⁻¹) (L.emb.continuous.comp continuous_inv).continuousOn
  have vp : μ V ≠ 0 := (Measure.measure_pos_of_mem_nhds μ v3).ne'
  have av : ∀ B, MeasurableSet B → B ⊆ V → m0 B * μ V ≤ (B0.toNNReal : ℝ≥0∞) ^ (d : ℝ) * (μ B * m0 U) := fun B mB sB => by
    have : IsFiniteMeasure (m0.restrict U) := isFiniteMeasure_restrict.2 fU.ne
    have mi : Measurable fun p : G × G => B.indicator (1 : G → ℝ≥0∞) (p.1⁻¹ * p.2) :=
      (measurable_one.indicator mB).comp (by fun_prop)
    rw [← setLIntegral_const, ← setLIntegral_const]
    calc _ ≤ ∫⁻ g in V, (B0.toNNReal : ℝ≥0∞) ^ (d : ℝ) * ∫⁻ x in U, B.indicator 1 (g⁻¹ * x) ∂m0 ∂μ :=
          setLIntegral_mono' v5.measurableSet fun g hg => by
            have mb : MeasurableSet ((g⁻¹ * ·) ⁻¹' B) := mB.preimage (by fun_prop)
            have : ∫⁻ x in U, B.indicator 1 (g⁻¹ * x) ∂m0 = m0 ((g⁻¹ * ·) ⁻¹' B) := by
              rw [← Measure.restrict_eq_self m0 (s := (g⁻¹ * ·) ⁻¹' B) (t := U) fun x hx => by
                simpa using v2 g (v4 hg) _ (v4 (sB hx)), ← lintegral_indicator_one mb]; rfl
            rw [this, hm, hm]
            refine le_trans (measure_mono ?_) ((LipschitzWith.of_dist_le_mul (K := B0.toNNReal) (f := (L.r g⁻¹ * ·))
              fun x y => ?_).hausdorffMeasure_image_le (Nat.cast_nonneg _) _)
            · rintro _ ⟨x, hx, rfl⟩
              exact ⟨_, ⟨g * x, by simpa using hx, rfl⟩, by simp only [← map_mul, inv_mul_cancel_left]⟩
            · rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hB g hg).trans (Real.le_coe_toNNReal _))
                (norm_nonneg _))
      _ ≤ _ := by
        rw [lintegral_const_mul _ mi.lintegral_prod_right]
        refine mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq ?_) _
        rw [lintegral_lintegral_swap mi.aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [lintegral_inv_eq_self (fun g => B.indicator (1 : G → ℝ≥0∞) (g * x)), lintegral_mul_right_eq_self,
          lintegral_indicator_one mB]
  obtain ⟨K', k0, hK'⟩ := D.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun t ht => by
    refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent t (Subtype.ext ?_))
    simpa [h2] using ht)
  obtain ⟨s, s1, s2⟩ := h1.approximates_deriv_on_nhds (c := (2 * K')⁻¹) (Or.inr (by positivity))
  obtain ⟨ε, e0, he⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem s1 ((Psi_cont b).continuousAt.preimage_mem_nhds (by rwa [Psi_zero])))
  have hQ : (Set.pi univ fun _ => Icc 0 ε) ⊆ s ∩ Psi L b ⁻¹' V := fun t ht => he (by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg e0.le]
    exact fun i => by rw [Real.norm_of_nonneg (ht i trivial).1]; exact (ht i trivial).2)
  set Q : Set (Fin d → ℝ) := Set.pi univ fun _ => Icc 0 ε
  set c := ((2 * K' : ℝ≥0) : ℝ≥0∞) ^ (d : ℝ) * ((B0.toNNReal : ℝ≥0∞) ^ (d : ℝ) * m0 U / μ V)
  have le : (volume.restrict Q).map (Psi L b) ≤ c • μ := Measure.le_iff.2 fun B mB => by
    rw [Measure.map_apply (Psi_cont b).measurable mB, Measure.restrict_apply ((Psi_cont b).measurable mB)]
    have := hausdorffMeasure_pi_real (ι := Fin d)
    rw [Fintype.card_fin] at this
    rw [← this, Measure.smul_apply, smul_eq_mul, mul_assoc]
    refine (anti_on (f := fun t => L.r (Psi L b t)) (K := 2 * K') (fun x hx y hy => ?_) d).trans (mul_le_mul_right ?_ _)
    · have a1 := s2 x (hQ hx.2).1 y (hQ hy.2).1
      have a2 := hK'.le_mul_dist x y
      rw [dist_eq_norm, dist_eq_norm] at *
      rw [← map_sub] at a2
      have a3 := norm_sub_le_norm_sub_add_norm_sub (D (x - y)) (L.r (Psi L b x) - L.r (Psi L b y)) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at a3
      have a4 : (K' : ℝ) * ((2 * K' : ℝ≥0)⁻¹ : ℝ≥0) = 1 / 2 := by
        have : (K' : ℝ) ≠ 0 := by exact_mod_cast k0.ne'
        push_cast; field_simp
      have a5 := mul_le_mul_of_nonneg_left (a3.trans (add_le_add a1 le_rfl)) K'.2
      rw [mul_add, ← mul_assoc] at a5
      erw [a4] at a5
      change _ ≤ K' * ‖D (x - y)‖ at a2
      push_cast; simp only [NNReal.val_eq_coe] at a5; linarith
    · refine le_trans (measure_mono ?_) ((hm (B ∩ V)).symm.le.trans ?_)
      · rintro _ ⟨t, ht, rfl⟩; exact ⟨_, ⟨ht.1, (hQ ht.2).2⟩, rfl⟩
      · rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl vp) (Or.inl v5.measure_lt_top.ne),
          mul_assoc, mul_comm (m0 U)]
        exact (av _ (mB.inter v5.measurableSet) inter_subset_right).trans
          (mul_le_mul_right (mul_le_mul_left (measure_mono inter_subset_left) _) _)
  have rp : ∀ x : ℝ≥0, (x : ℝ≥0∞) ^ (d : ℝ) < ⊤ := fun x => ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  refine ⟨d, b, ε, c, e0, ENNReal.mul_lt_top (rp _) (ENNReal.div_lt_top (ENNReal.mul_lt_top (rp _) fU).ne vp), fun β hβ g => ?_⟩
  have := lintegral_mono' le (le_refl fun x => β (g * x))
  rwa [lintegral_map (f := fun x => β (g * x)) (hβ.comp (by fun_prop)) (Psi_cont b).measurable, lintegral_smul_measure, lintegral_mul_left_eq_self] at this
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open scoped NNReal ENNReal ComplexConjugate
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
def IC (Q : (G → ℂ) →ₗ[ℂ] Y) : Prop := ∀ (M : Type) [TopologicalSpace M] [LocallyCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] (f : M → G → ℂ), Fam L f → (Continuous fun m => Q (f m)) ∧
  ∀ (ν : Measure M) (c : M → ℂ) (C : Set M), Integrable c ν → IsCompact C → (∀ m ∉ C, c m = 0) →
    (fun g => ∫ m, c m * f m g ∂ν) ∈ SmoothTestFunctions L → Q (fun g => ∫ m, c m * f m g ∂ν) = ∫ m, c m • Q (f m) ∂ν
variable {L} {Q : (G → ℂ) →ₗ[ℂ] Y} {f : G → ℂ}
theorem Bd.ic (h : Bd Q) : IC L Q := fun M _ _ _ _ _ f hf =>
  ⟨h.cont (hf.2 []), fun ν c C a b e _ => (h.int (hf.2 []) a b e).2⟩
theorem translate_mem_smoothTestFunctions (h : f ∈ SmoothTestFunctions L) (a b : G) : (fun g => f (a * g * b)) ∈ SmoothTestFunctions L := (smoothTest_family_twoSided_translate h).1 (a, b)
theorem smoothTest_family_flow (h : f ∈ SmoothTestFunctions L) (X Y) : Fam L fun t g => f (fl L X Y g t) :=
  (smoothTest_family_twoSided_translate h).comp (φ := fun t => (L.ex X t, L.ex Y t)) ((L.ex_cont X).prodMk (L.ex_cont Y))
theorem IC.hd (hQ : IC L Q) (h : f ∈ SmoothTestFunctions L) (X Y t) : HasDerivAt (fun t => Q fun g => f (fl L X Y g t))
    (Q fun g => dd L X Y f (fl L X Y g t)) t := by
  obtain ⟨c, hi⟩ := hQ ℝ _ (smoothTest_family_flow (dd_mem_Tst h X Y) X Y)
  have k : ∀ a b, a ≤ b → (Q fun g => f (fl L X Y g b)) - (Q fun g => f (fl L X Y g a)) =
      ∫ t in a..b, Q fun g => dd L X Y f (fl L X Y g t) := fun a b ab => by
    have e : (fun g => ∫ m, (Icc a b).indicator (1 : ℝ → ℂ) m * dd L X Y f (fl L X Y g m)) =
        (fun g => f (fl L X Y g b)) - fun g => f (fl L X Y g a) := funext fun g => by
      rw [show (fun m => (Icc a b).indicator (1 : ℝ → ℂ) m * dd L X Y f (fl L X Y g m)) =
        (Icc a b).indicator fun m => dd L X Y f (fl L X Y g m) from funext fun m => by
          by_cases o : m ∈ Icc a b <;> simp [o], integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.1.hd X Y g t)
        (((dd_mem_Tst h X Y).1.cont.comp (continuous_twoSidedFlow X Y g)).intervalIntegrable _ _)
    have := hi volume ((Icc a b).indicator (1 : ℝ → ℂ)) _ ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne))
      isCompact_Icc (fun m hm => indicator_of_notMem hm 1) (e ▸ sub_mem ((smoothTest_family_flow h X Y).1 b) ((smoothTest_family_flow h X Y).1 a))
    rw [e, map_sub] at this
    rw [this, intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun m => ?_)
    by_cases o : m ∈ Icc a b <;> simp [o]
  have := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (t - 1) t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const (Q fun g => f (fl L X Y g (t - 1)))
  refine this.congr_of_eventuallyEq ((lt_mem_nhds (sub_one_lt t)).mono fun s hs => ?_)
  simp only [← k _ _ hs.le, sub_add_cancel]
theorem IC.hd0 (hQ : IC L Q) (h : f ∈ SmoothTestFunctions L) (X Y) : HasDerivAt (fun t => Q fun g => f (fl L X Y g t))
    (Q (dd L X Y f)) 0 := by simpa only [twoSidedFlow_zero] using hQ.hd h X Y 0
variable {E : URep G}
structure IsBoundedIntertwiner (P : (G → ℂ) →ₗ[ℂ] E.E) : Prop where
  bd : Bd P
  rt : ∀ a, IsContinuousCompactSupport₂ a → ∀ h, P (fun g => a (g * h)) = E.ρ h (P a)
variable {P P' : (G → ℂ) →ₗ[ℂ] E.E}
theorem twoSidedFlow_zero_left (Y : L.g) (g t) : fl L 0 Y g t = g * L.ex Y t := by simp [fl, L.ex_z]
theorem twoSidedFlow_zero_right (Y : L.g) (g t) : fl L Y 0 g t = L.ex Y t * g := by simp [fl, L.ex_z]
theorem IsBoundedIntertwiner.hd (hP : IsBoundedIntertwiner P) (h : f ∈ SmoothTestFunctions L) (Y t) : HasDerivAt (fun t => E.ρ (L.ex Y t) (P f))
    (E.ρ (L.ex Y t) (P (dd L 0 Y f))) t := by
  simpa only [twoSidedFlow_zero_left, hP.rt _ (isContinuousCompactSupport_of_smoothTest h), hP.rt _ (isContinuousCompactSupport_of_smoothTest (dd_mem_Tst h 0 Y))] using hP.bd.ic.hd h 0 Y t
theorem IsBoundedIntertwiner.skew (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') {f'} (h : f ∈ SmoothTestFunctions L) (h' : f' ∈ SmoothTestFunctions L) (Y) :
    ⟪P (dd L 0 Y f), P' f'⟫_ℂ = -⟪P f, P' (dd L 0 Y f')⟫_ℂ := by
  have := (hP.hd h Y 0).inner ℂ (hP'.hd h' Y 0)
  simp only [LinearIsometryEquiv.inner_map_map] at this
  exact eq_neg_of_add_eq_zero_right (this.unique (hasDerivAt_const _ _))
section adj
variable {M : Type} [TopologicalSpace M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] {ν : Measure M}
  {c : M → ℂ} {C : Set M}
theorem adj (hc : Integrable c ν) (hC : IsCompact C) (h0 : ∀ m ∉ C, c m = 0) {φ : M → G} (hφ : Continuous φ) (x y : E.E) :
    ⟪x, ∫ m, c m • E.ρ (φ m) y ∂ν⟫_ℂ = ⟪∫ m, conj (c m) • E.ρ (φ m)⁻¹ x ∂ν, y⟫_ℂ := by
  rw [← integral_inner (int_w (φ := fun m => E.ρ (φ m) y) hc hC h0 ((E.cont y).comp hφ)), ← inner_conj_symm (∫ m, _ ∂ν), ← integral_inner
    (int_w (c := fun m => conj (c m)) (φ := fun m => E.ρ (φ m)⁻¹ x) (Complex.conjCLE.toContinuousLinearMap.integrable_comp hc) hC
      (fun m hm => by simp [h0 m hm]) ((E.cont x).comp hφ.inv)), ← integral_conj]
  simp only [inner_smul_right, map_mul, inner_conj_symm, ai, inv_inv, Complex.conj_conj]
end adj
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem IsContinuousCompactSupport₂.int {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : Integrable a μ := h.1.integrable_of_hasCompactSupport h.2
theorem IsContinuousCompactSupport₂.off {a : G → ℂ} (h : IsContinuousCompactSupport₂ a) : ∀ g ∉ tsupport a, a g = 0 := fun _ => image_eq_zero_of_notMem_tsupport
theorem IsBoundedIntertwiner.cv (hP : IsBoundedIntertwiner P) {a c} (ha : IsContinuousCompactSupport₂ a) (hc : IsContinuousCompactSupport₂ c) :
    ∫ h, a h • E.ρ h⁻¹ (P c) ∂μ = ∫ k, c k • P (fun g => a (k⁻¹ * g)) ∂μ := by
  have := haar_inv_of_right μ
  rw [← (hP.bd.int (ha.cfL.comp continuous_inv) (hc.int μ) hc.2 hc.off).2]
  simp only [← hP.rt c hc]
  rw [← (hP.bd.int (hc.cfR.comp continuous_inv) (ha.int μ) ha.2 ha.off).2]
  congr 1; funext g
  rw [← integral_inv_eq_self, ← integral_mul_left_eq_self _ g⁻¹]
  simp [mul_comm]
theorem approx : ∃ (b : ℕ → G → ℝ) (K : Set G), IsCompact K ∧ (∀ n, IsContinuousCompactSupport₂ fun g => (b n g : ℂ)) ∧
    (∀ n, ∀ g ∉ K, b n g = 0) ∧ (∀ n, ∫⁻ g, ‖(b n g : ℂ)‖ₑ ∂μ = 1) ∧ ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      [CompleteSpace Y] (φ : G → Y), Continuous φ → Tendsto (fun n => ∫ g, (b n g : ℂ) • φ g ∂μ) atTop (𝓝 (φ 1)) := by
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds (1 : G)
  have : ∀ n, ∃ b : G → ℝ, Continuous b ∧ (∀ g ∉ U n ∩ K, b g = 0) ∧ (∀ g, 0 ≤ b g) ∧ ∫ g, b g ∂μ = 1 := fun n => by
    obtain ⟨β, b1, b0, b2, b3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G)))
      (isOpen_interior (s := U n ∩ K)).isClosed_compl
      (by simpa only [disjoint_singleton_left, mem_compl_iff, not_not, mem_interior_iff_mem_nhds] using inter_mem (hU.mem n) k2)
    have := β.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) b2 (fun g => (b3 g).1)
      (by simp [b1 rfl])
    exact ⟨fun g => (∫ g, β g ∂μ)⁻¹ * β g, by fun_prop, fun g hg => by
      simp [show β g = 0 from b0 fun e => hg (interior_subset e)], fun g => mul_nonneg (by positivity) (b3 g).1,
      by rw [integral_const_mul, inv_mul_cancel₀ this.ne']⟩
  choose b b1 b2 b3 b4 using this
  have z : ∀ n, ∀ g ∉ K, b n g = 0 := fun n g hg => b2 n g fun e => hg e.2
  have i : ∀ n, Integrable (b n) μ := fun n => (b1 n).integrable_of_hasCompactSupport (.intro k1 (z n))
  have cc : ∀ n, IsContinuousCompactSupport₂ fun g => (b n g : ℂ) := fun n => ⟨by fun_prop, .intro k1 fun g hg => by simp [z n g hg]⟩
  refine ⟨b, K, k1, cc, z, fun n => ?_, fun Y _ _ _ φ hφ => Metric.tendsto_nhds.2 fun ε e0 => ?_⟩
  · rw [← ofReal_integral_norm_eq_lintegral_enorm ((cc n).int μ)]
    simp [abs_of_nonneg (b3 n _), b4]
  · obtain ⟨m, hm⟩ := hU.mem_iff.1 (hφ.continuousAt (Metric.ball_mem_nhds _ (half_pos e0)))
    filter_upwards [eventually_ge_atTop m] with n hn
    have e : φ 1 = ∫ g, (b n g : ℂ) • φ 1 ∂μ := by rw [integral_smul_const, integral_complex_ofReal, b4]; simp
    rw [dist_eq_norm, e, ← integral_sub (int_w ((cc n).int μ) (cc n).2 (cc n).off hφ) (((cc n).int μ).smul_const _)]
    refine (norm_integral_le_of_norm_le ((i n).mul_const (ε / 2)) (.of_forall fun g => ?_)).trans_lt
      (by rw [integral_mul_const, b4]; linarith)
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (b3 n g)]
    by_cases o : g ∈ U n
    · exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (Metric.mem_ball.1 (hm (hU.antitone hn o))).le) (b3 n g)
    · simp [b2 n g fun e => o e.1]
def OneParameterAverage (X : L.g) (ε : ℝ) (c : ℝ → ℝ) (b : G → ℂ) (g : G) : ℂ :=
  ∫ t, (Icc 0 ε).indicator (fun t => (c t : ℂ)) t * b (g * L.ex X t)
theorem Cc_Ko_and_inner_eq_integral {ε : ℝ} {c : ℝ → ℝ} (hc : Continuous c) (hP : IsBoundedIntertwiner P) (X : L.g) {b} (hb : IsContinuousCompactSupport₂ b) : IsContinuousCompactSupport₂ (OneParameterAverage X ε c b) ∧
    ∀ y, ⟪P (OneParameterAverage X ε c b), y⟫_ℂ = ∫ t in Icc 0 ε, c t * ⟪P b, E.ρ (L.ex (-X) t) y⟫_ℂ := by
  have i : Integrable ((Icc 0 ε).indicator (fun t => (c t : ℂ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (Continuous.integrableOn_Icc (by fun_prop))
  have z : ∀ t ∉ Icc 0 ε, (Icc 0 ε).indicator (fun t => (c t : ℂ)) t = 0 := fun m hm => indicator_of_notMem hm _
  obtain ⟨h1, h2⟩ := hP.bd.int (hb.cfR.comp (L.ex_cont X)) i isCompact_Icc z
  refine ⟨h1, fun y => ?_⟩
  rw [show P (OneParameterAverage X ε c b) = _ from h2, ← inner_conj_symm, ← integral_inner (int_w i isCompact_Icc z
    (hP.bd.cont (hb.cfR.comp (L.ex_cont X)))), ← integral_conj, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases o : t ∈ Icc 0 ε
  · simp only [indicator_of_mem o, inner_conj_symm, inner_smul_left, Complex.conj_ofReal, hP.rt b hb, ai, L.ex_neg]
  · simp [o]
theorem step {ε : ℝ} (e0 : 0 < ε) (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') (X : L.g) {b} (hb : IsContinuousCompactSupport₂ b) (h : f ∈ SmoothTestFunctions L) :
    ⟪P' b, P f⟫_ℂ = ⟪P' (OneParameterAverage X ε (fun _ => ε⁻¹) b), P f⟫_ℂ +
      ⟪P' (OneParameterAverage X ε (fun t => t * ε⁻¹ - 1) b), P (dd L 0 (-X) f)⟫_ℂ := by
  rw [(Cc_Ko_and_inner_eq_integral (by fun_prop) hP' X hb).2, (Cc_Ko_and_inner_eq_integral (by fun_prop) hP' X hb).2]
  have c : ∀ y, Continuous fun t => ⟪P' b, E.ρ (L.ex (-X) t) y⟫_ℂ := fun y =>
    continuous_const.inner ((E.cont y).comp (L.ex_cont _))
  have := c (P f); have := c (P (dd L 0 (-X) f))
  rw [← integral_add (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le e0.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ((t * ε⁻¹ - 1 : ℝ) : ℂ) * ⟪P' b, E.ρ (L.ex (-X) t) (P f)⟫_ℂ)
      (fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp [e0.ne', L.ex_zero]
  · exact ((((hasDerivAt_id t).mul_const ε⁻¹).sub_const 1).ofReal_comp.mul
      ((hasDerivAt_const t (P' b)).inner ℂ (hP.hd h (-X) t))).congr_deriv (by simp)
theorem enorm_Ko_le_lintegral {ε B : ℝ} {c : ℝ → ℝ} (hc : ∀ t ∈ Icc 0 ε, |c t| ≤ B) (X : L.g) (b : G → ℂ) (g) :
    ‖OneParameterAverage X ε c b g‖ₑ ≤ ENNReal.ofReal B * ∫⁻ t in Icc 0 ε, ‖b (g * L.ex X t)‖ₑ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  by_cases o : t ∈ Icc 0 ε
  · simp only [indicator_of_mem o, enorm_mul]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (by simpa using hc t o)
  · simp [o]
theorem par {ε : ℝ} (e0 : 0 < ε) (hP : IsBoundedIntertwiner P) (hP' : IsBoundedIntertwiner P') : ∀ {d : ℕ} (X : Fin d → L.g),
    ∃ (I : Type) (_ : Fintype I) (w : I → List (L.g × L.g)) (K : I → (G → ℂ) → G → ℂ) (c : ℝ≥0∞), c < ⊤ ∧
      (∀ K0, IsCompact K0 → ∃ K1, IsCompact K1 ∧ ∀ b, (∀ g ∉ K0, b g = 0) → ∀ i, ∀ g ∉ K1, K i b g = 0) ∧
      ∀ b, IsContinuousCompactSupport₂ b → (∀ i, IsContinuousCompactSupport₂ (K i b) ∧ ∀ g, ‖K i b g‖ₑ ≤ c * ∫⁻ t in Set.pi univ fun _ => Icc 0 ε, ‖b (g * Psi L X t)‖ₑ) ∧
        ∀ f ∈ SmoothTestFunctions L, ⟪P' b, P f⟫_ℂ = ∑ i, ⟪P' (K i b), P (dw L (w i) f)⟫_ℂ
  | 0, X => ⟨Unit, inferInstance, fun _ => [], fun _ b => b, 1, by simp, fun K0 h => ⟨K0, h, fun b hb _ => hb⟩,
      fun b hb => ⟨fun _ => ⟨hb, fun g => by rw [volume_pi, Measure.restrict_pi_pi]; simp [Psi]⟩, fun f _ => by simp [dw]⟩⟩
  | d + 1, X => by
    obtain ⟨I, _, w, K, c, c0, h1, h2⟩ := par e0 hP hP' (Fin.tail X)
    let cs : Bool → ℝ → ℝ := fun j => if j then fun _ => ε⁻¹ else fun t => t * ε⁻¹ - 1
    have cc : ∀ j, Continuous (cs j) := fun j => by cases j <;> simp only [cs, if_true, Bool.false_eq_true, if_false] <;> fun_prop
    have cb : ∀ j, ∀ t ∈ Icc 0 ε, |cs j t| ≤ ε⁻¹ + 1 := fun j t ht => by
      have h0 : 0 ≤ t * ε⁻¹ := mul_nonneg ht.1 (by positivity)
      have h1 : t * ε⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ ht.2 e0.le
      have : 0 < ε⁻¹ := by positivity
      cases j <;> simp only [cs, if_true, Bool.false_eq_true, if_false, abs_le] <;> constructor <;> linarith
    refine ⟨Bool × I, inferInstance, fun p => if p.1 then w p.2 else (0, -X 0) :: w p.2,
      fun p b => K p.2 (OneParameterAverage (X 0) ε (cs p.1) b), c * ENNReal.ofReal (ε⁻¹ + 1), ENNReal.mul_lt_top c0 ENNReal.ofReal_lt_top,
      fun K0 k0 => ?_, fun b hb => ⟨fun p => ⟨((h2 _ (Cc_Ko_and_inner_eq_integral (cc _) hP _ hb).1).1 _).1, fun g => ?_⟩, fun f hf => ?_⟩⟩
    · obtain ⟨K1, a, e⟩ := h1 _ (k0.mul ((isCompact_Icc (a := 0) (b := ε)).image (L.ex_cont (X 0))).inv)
      refine ⟨K1, a, fun b hb p => e _ (fun g hg => integral_eq_zero_of_ae (.of_forall fun t => ?_)) _⟩
      by_cases o : t ∈ Icc 0 ε
      · exact mul_eq_zero_of_right _ (hb _ fun q => hg ⟨_, q, (L.ex (X 0) t)⁻¹, inv_mem_inv.2 ⟨t, o, rfl⟩, by simp⟩)
      · simp [o]
    · refine (((h2 _ (Cc_Ko_and_inner_eq_integral (cc _) hP _ hb).1).1 _).2 g).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_right ((lintegral_mono fun t => enorm_Ko_le_lintegral (cb _) _ _ _).trans_eq ?_) _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have m : Measurable fun p : ℝ × (Fin d → ℝ) => ‖b (g * Psi L (Fin.tail X) p.2 * L.ex (X 0) p.1)‖ₑ :=
        (hb.1.comp ((continuous_const.mul ((Psi_cont _).comp continuous_snd)).mul
          ((L.ex_cont _).comp continuous_fst))).enorm.measurable
      rw [volume_pi, volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi, ← lintegral_prod_symm' _ m,
        ← (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Icc 0 ε)) 0).lintegral_comp m]
      exact lintegral_congr fun t => by rw [Psi, mul_assoc]; rfl
    · rw [step e0 hP hP' (X 0) hb hf, Fintype.sum_prod_type, Fintype.sum_bool,
        (h2 _ (Cc_Ko_and_inner_eq_integral (by fun_prop) hP _ hb).1).2 _ hf, (h2 _ (Cc_Ko_and_inner_eq_integral (by fun_prop) hP _ hb).1).2 _ (dd_mem_Tst hf _ _)]
      rfl
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
def Uni {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, j ≤ i → M i j = (1 : Matrix _ _ ℂ) i j
def Anti {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, j ≠ i.rev → M i j = 0
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
structure QuasiSplitMatrixData (L : LG G A) (W : Type) (n : ℕ) where
  ρ : W → A →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ
  inj : ∀ a, (∀ w, ρ w a = 0) → a = 0
  graph : Graph L
  cl : IsClosed (L.r '' {g | ∀ w, Uni (ρ w (L.r g))})
  star : ∀ X ∈ L.g, ∃ X' ∈ L.g, ∀ w, ρ w X' = (ρ w X)ᴴ
  up : ∀ X ∈ L.g, ∃ U ∈ L.g, ∀ w i j, ρ w U i j = if i < j then ρ w X i j else 0
  H : L.g
  d : W → Fin n → ℝ
  anti : ∀ w, StrictAnti (d w)
  ρH : ∀ w, ρ w H = diagonal fun i => (d w i : ℂ)
  Y : L.g
  ρY : ∀ w (i j : Fin n), ρ w Y i j ≠ 0 ↔ (i : ℕ) = j + 1
  τ : A →ₗ[ℝ] A
  e : W → Fin n → ℂ
  e0 : ∀ w i, e w i ≠ 0
  sign_rev : ∀ w i, e w i.rev = e w i
  ρτ : ∀ w a i j, ρ w (τ a) i j = e w i * ρ w a j.rev i.rev / e w j
  τg : ∀ X ∈ L.g, τ X ∈ L.g
  τG : ∀ g, ∃ g', L.r g' = τ (L.r g)
  τY : τ Y = Y
  big : ∀ g (u s u' : W → Matrix (Fin n) (Fin n) ℂ),
    (∀ w, Uni (u w) ∧ Anti (s w) ∧ Uni (u' w) ∧ ρ w (L.r g) = u w * s w * u' w) →
    (∃ a, ∀ w, ρ w (L.r a) = u w) ∧ ∃ a, ∀ w, ρ w (L.r a) = u' w
variable {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : QuasiSplitMatrixData L W n)
def QuasiSplitMatrixData.InUnipotentRadical (g : G) : Prop := ∀ w, Uni (M.ρ w (L.r g))
def QuasiSplitMatrixData.B (a b : A) : ℝ := ∑ w, (M.ρ w a * M.ρ w b).trace.re
def QuasiSplitMatrixData.χ (u : G) : ℂ := Complex.exp (Complex.I * M.B M.Y (L.r u))
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocalHarmonicAnalysis.RealWhittakerUniqueness
open SymplecticTransfer IntertwinerWhittakerLemmas
open Matrix
variable {n : ℕ}
abbrev Mx (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Up (M : Mx n) : Prop := M.BlockTriangular id
variable {u u' v v' s M : Mx n}
theorem Uni.up (h : Uni u) : Up u := fun i j e => (h i j (le_of_lt e)).trans (one_apply_ne (ne_of_gt e))
theorem Uni.dg (h : Uni u) (i) : u i i = 1 := (h i i le_rfl).trans (one_apply_eq i)
theorem uni_of (h : Up u) (h' : ∀ i, u i i = 1) : Uni u := fun i j e => by
  rcases e.eq_or_lt with rfl | e
  · simp [h']
  · rw [h e, one_apply_ne e.ne']
theorem upperTriangular_mul_diag₄ (h : Up u) (h' : Up v) (i) : (u * v) i i = u i i * v i i := by
  rw [mul_apply, Finset.sum_eq_single i (fun b _ e => ?_) (by simp)]
  rcases lt_or_gt_of_ne e with e | e
  · rw [h e, zero_mul]
  · rw [h' e, mul_zero]
theorem uni_one : Uni (1 : Mx n) := fun _ _ _ => rfl
theorem Uni.mul (h : Uni u) (h' : Uni v) : Uni (u * v) :=
  uni_of (h.up.mul h'.up) fun i => by rw [upperTriangular_mul_diag₄ h.up h'.up, h.dg, h'.dg, one_mul]
theorem Uni.det (h : Uni u) : IsUnit u.det := by rw [det_of_upperTriangular h.up]; simp [h.dg]
theorem up_inv (h : Up u) (e : IsUnit u.det) : Up u⁻¹ := by
  have := invertibleOfIsUnitDet u e; exact blockTriangular_inv_of_blockTriangular h
theorem Uni.inv (h : Uni u) : Uni u⁻¹ := uni_of (up_inv h.up h.det) fun i => by
  have := upperTriangular_mul_diag₄ (up_inv h.up h.det) h.up i
  rwa [nonsing_inv_mul _ h.det, h.dg, mul_one, one_apply_eq, eq_comm] at this
theorem row_ne (h : IsUnit M.det) (a) : ∃ c, M a c ≠ 0 := by
  by_contra! H; exact h.ne_zero (det_eq_zero_of_row_eq_zero a H)
def Mon (s : Mx n) (σ : Equiv.Perm (Fin n)) : Prop := (∀ a b, b ≠ σ a → s a b = 0) ∧ ∀ a, s a (σ a) ≠ 0
theorem bruhat (h : IsUnit M.det) : ∃ u s u' σ, Uni u ∧ Uni u' ∧ Mon s σ ∧ M = u * s * u' := by
  have key : ∀ k : ℕ, ∃ u s u' : Mx n, Uni u ∧ Uni u' ∧ M = u * s * u' ∧ ∀ a : Fin n, n ≤ a + k →
      ∃ c, (∀ c' ≠ c, s a c' = 0) ∧ ∀ a' ≠ a, s a' c = 0 := fun k => by
    induction k with
    | zero => exact ⟨1, M, 1, uni_one, uni_one, by simp, fun a e => absurd a.2 (by omega)⟩
    | succ k ih =>
      obtain ⟨u, s, u', h1, h2, h3, h4⟩ := ih
      by_cases hk : n ≤ k
      · exact ⟨u, s, u', h1, h2, h3, fun a _ => h4 a (by omega)⟩
      let j : Fin n := ⟨n - (k + 1), by omega⟩
      have hs : IsUnit s.det := by
        rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
      obtain ⟨c, hc, cm⟩ := (wellFounded_lt (α := Fin n)).has_min {c | s j c ≠ 0} (row_ne hs j)
      have hc : s j c ≠ 0 := hc
      let r : Fin n → ℂ := fun c' => if c < c' then s j c' / s j c else 0
      let q : Fin n → ℂ := fun a => if a < j then s a c / s j c else 0
      have rc : r c = 0 := if_neg (lt_irrefl _)
      have qj : q j = 0 := if_neg (lt_irrefl _)
      let s1 : Mx n := of fun a b => s a b - s a c * r b
      let s2 : Mx n := of fun a b => s1 a b - q a * s1 j b
      have r1 : ∀ b ≠ c, s1 j b = 0 := fun b e => by
        rcases lt_or_gt_of_ne e with e | e
        · have : s j b = 0 := by_contra fun o => cm b o e
          simp [s1, r, this]
        · simp [s1, r, e]; field_simp; ring
      refine ⟨u * (1 + vecMulVec q (Pi.single j 1)), s2, (1 + vecMulVec (Pi.single c 1) r) * u', h1.mul fun a b e => ?_,
        Uni.mul (fun a b e => ?_) h2, ?_, fun a e => ?_⟩
      · by_cases o : b = j
        · subst o; simp [vecMulVec_apply, q, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · by_cases o : a = c
        · subst o; simp [vecMulVec_apply, r, not_lt.2 e]
        · simp [vecMulVec_apply, o]
      · have e1 : (1 + vecMulVec q (Pi.single j 1)) * s2 = s1 := by
          ext a b; simp [add_mul, vecMulVec_mul, vecMulVec_apply, s2, qj]
        have e2 : s1 * (1 + vecMulVec (Pi.single c 1) r) = s := by
          ext a b; simp [mul_add, mul_vecMulVec, vecMulVec_apply, s1, rc]
        rw [h3, ← e2, ← e1]; simp only [Matrix.mul_assoc]
      have old : ∀ a : Fin n, n ≤ a + k → s a c = 0 := fun a e => by
        obtain ⟨c', p1, p2⟩ := h4 a e
        exact p1 c fun o => hc (o ▸ p2 j fun o => by simp [← o, j] at e; omega)
      by_cases o : a = j
      · subst o
        refine ⟨c, fun b e => by simp [s2, r1 b e], fun a e => ?_⟩
        rcases lt_or_gt_of_ne e with e | e
        · simp [s2, s1, rc, q, e, hc]
        · simp [s2, s1, rc, q, not_lt.2 e.le, old a (by simp only [j, gt_iff_lt, Fin.lt_def] at e; omega)]
      · have e' : n ≤ a + k := by
          have : (a : ℕ) ≠ n - (k + 1) := fun x => o (Fin.ext x)
          omega
        obtain ⟨c', p1, p2⟩ := h4 a e'
        have z := p2 j (Ne.symm o)
        have qa : q a = 0 := if_neg (by simp only [j, Fin.lt_def]; omega)
        exact ⟨c', fun b e => by simp [s2, s1, qa, old a e', p1 b e], fun b e => by simp [s2, s1, r, z, p2 b e]⟩
  obtain ⟨u, s, u', h1, h2, h3, h4⟩ := key n
  choose c c1 c2 using fun a => h4 a (Nat.le_add_left _ _)
  have hs : IsUnit s.det := by
    rw [h3, det_mul, det_mul] at h; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  have c0 : ∀ a, s a (c a) ≠ 0 := fun a => by
    obtain ⟨b, hb⟩ := row_ne hs a
    rwa [← show b = c a from by_contra fun o => hb (c1 a b o)]
  have inj : Function.Injective c := fun a b e => by_contra fun o => c0 a (e ▸ c2 b a o)
  exact ⟨u, s, u', .ofBijective c (Finite.injective_iff_bijective.1 inj), h1, h2, ⟨c1, c0⟩, h3⟩
theorem Mon.col {σ} (h : Mon s σ) (X : Mx n) (a b) : (X * s) a (σ b) = X a b * s b (σ b) := by
  rw [mul_apply, Finset.sum_eq_single b (fun c _ e => by rw [h.1 c _ (σ.injective.ne e.symm), mul_zero]) (by simp)]
theorem Mon.row {σ} (h : Mon s σ) (X : Mx n) (a b) : (s * X) a b = s a (σ a) * X (σ a) b := by
  rw [mul_apply, Finset.sum_eq_single (σ a) (fun c _ e => by rw [h.1 a _ e, zero_mul]) (by simp)]
def TailDiagonalProjection (i : Fin n) : Mx n := diagonal fun a => if i ≤ a then 1 else 0
def InitialDiagonalProjection (j : Fin n) : Mx n := diagonal fun b => if b ≤ j then 1 else 0
theorem tailProjection_mul_self (i : Fin n) : TailDiagonalProjection i * TailDiagonalProjection i = TailDiagonalProjection i := by ext a b; simp only [TailDiagonalProjection, diagonal_mul, diagonal_apply]; split_ifs <;> simp
theorem E_up (h : Up u) (i) : TailDiagonalProjection i * u * TailDiagonalProjection i = TailDiagonalProjection i * u := by
  ext a b; simp only [TailDiagonalProjection, diagonal_mul, mul_diagonal]
  by_cases p : i ≤ a <;> by_cases q : i ≤ b <;> simp [p, q]
  exact (h (lt_of_lt_of_le (not_le.1 q) p)).symm
theorem up_F (h : Up u) (j) : InitialDiagonalProjection j * (u * InitialDiagonalProjection j) = u * InitialDiagonalProjection j := by
  ext a b; simp only [InitialDiagonalProjection, diagonal_mul, mul_diagonal]; split_ifs with p q <;> simp
  exact (h (lt_of_le_of_lt (by assumption) (not_le.1 p))).symm
def rk (i j : Fin n) (M : Mx n) : ℕ := (TailDiagonalProjection i * M * InitialDiagonalProjection j).rank
theorem rk_le (h : Up u) (h' : Up v) (i j) : rk i j (u * M * v) ≤ rk i j M := by
  have : TailDiagonalProjection i * (u * M * v) * InitialDiagonalProjection j = TailDiagonalProjection i * u * (TailDiagonalProjection i * M * InitialDiagonalProjection j) * (v * InitialDiagonalProjection j) := by
    conv_lhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← E_up h, Matrix.mul_assoc _ v, ← up_F h']
    simp only [Matrix.mul_assoc]
  rw [rk, this]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
theorem eventually_cornerRank_le (i j) (M : Mx n) : ∀ᶠ M' in 𝓝 M, rk i j M ≤ rk i j M' := by
  let T : Mx n →ₗ[ℂ] (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ toLin'.toLinearMap
  have c : Continuous fun X : Mx n => T (TailDiagonalProjection i * X * InitialDiagonalProjection j) := T.continuous_of_finiteDimensional.comp
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have e : ∀ X : Mx n, LinearMap.rank (T X).toLinearMap = X.rank := fun X =>
    (Module.finrank_eq_rank ℂ (LinearMap.range X.mulVecLin)).symm
  refine Eventually.mono (((isOpen_setOfPred_nat_le_rank (rk i j M)).preimage c).mem_nhds (e _).ge) fun X hX => ?_
  exact Nat.cast_le.1 (LE.le.trans_eq hX (e (TailDiagonalProjection i * X * InitialDiagonalProjection j)))
def bl (i : Fin n) (M : Mx n) : Mx n := TailDiagonalProjection i * M * TailDiagonalProjection i + (1 - TailDiagonalProjection i)
theorem bl_apply₂ (i : Fin n) (M : Mx n) (a b) : bl i M a b = if i ≤ a ∧ i ≤ b then M a b else (1 : Mx n) a b := by
  simp only [bl, TailDiagonalProjection, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, diagonal_apply, one_apply]
  by_cases e : a = b
  · subst e; by_cases p : i ≤ a <;> simp [p]
  · by_cases p : i ≤ a <;> by_cases q : i ≤ b <;> simp [p, q, e]
theorem bl_mul_Ei (i : Fin n) (M : Mx n) : bl i M * TailDiagonalProjection i = TailDiagonalProjection i * M * TailDiagonalProjection i := by
  simp [bl, add_mul, sub_mul, Matrix.mul_assoc, tailProjection_mul_self]
theorem block_mul_of_upper (h : Up u) (i) (M : Mx n) : bl i (u * M) = bl i u * bl i M := by
  have a : bl i u * (1 - TailDiagonalProjection i) = 1 - TailDiagonalProjection i := by rw [mul_sub, bl_mul_Ei, mul_one, bl, add_sub_cancel_left]
  rw [show bl i M = TailDiagonalProjection i * M * TailDiagonalProjection i + (1 - TailDiagonalProjection i) from rfl, mul_add, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bl_mul_Ei,
    E_up h, bl, Matrix.mul_assoc _ u]
theorem isUnit_det_block_of_upper (h : Up u) (e : IsUnit u.det) (i) : IsUnit (bl i u).det := by
  refine isUnit_det_of_left_inverse (B := bl i u⁻¹) ?_
  rw [← block_mul_of_upper (up_inv h e), nonsing_inv_mul _ e]; simp [bl, tailProjection_mul_self]
theorem unitriangular_block (h : Uni u) (i) : Uni (bl i u) := fun a b e => by rw [bl_apply₂, h a b e, ite_self]
def gm (i : Fin n) (M : Mx n) : Mx n := (bl i M)⁻¹ * (TailDiagonalProjection i * M)
theorem gm_up (h : Up u) (e : IsUnit u.det) (i) (M : Mx n) : gm i (u * M) = gm i M := by
  rw [gm, block_mul_of_upper h, Matrix.mul_inv_rev, ← Matrix.mul_assoc (TailDiagonalProjection i), ← E_up h, ← bl_mul_Ei, Matrix.mul_assoc, Matrix.mul_assoc (bl i u),
    nonsing_inv_mul_cancel_left _ _ (isUnit_det_block_of_upper h e i), gm]
theorem gm_zero {σ} (hs : Mon s σ) {a0 a1 : Fin n} (l : σ a0 < σ a1) (e : IsUnit (bl a1 M).det)
    (r : rk a1 (σ a0) (M * s) ≤ rk a1 (σ a0) s) : gm a1 M a1 a0 = 0 := by
  have g1 : gm a1 M * TailDiagonalProjection a1 = TailDiagonalProjection a1 := by rw [gm, Matrix.mul_assoc, ← bl_mul_Ei, nonsing_inv_mul_cancel_left _ _ e]
  let D : Mx n := diagonal fun b => if a1 ≤ σ.symm b then 1 else 0
  have d1 : s * InitialDiagonalProjection (σ a0) * D = TailDiagonalProjection a1 * s * InitialDiagonalProjection (σ a0) := by
    ext a b; simp only [D, TailDiagonalProjection, InitialDiagonalProjection, diagonal_mul, mul_diagonal]
    by_cases o : b = σ a
    · simp [o]; split_ifs <;> rfl
    · simp [hs.1 a b o]
  set R := gm a1 M * s * InitialDiagonalProjection (σ a0) with hR
  have d2 : R * D = TailDiagonalProjection a1 * s * InitialDiagonalProjection (σ a0) := by
    rw [hR, Matrix.mul_assoc _ s, Matrix.mul_assoc, d1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, g1]
  have le : LinearMap.range (TailDiagonalProjection a1 * s * InitialDiagonalProjection (σ a0)).mulVecLin ≤ LinearMap.range R.mulVecLin := by
    rw [← d2, mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have r' : R.rank ≤ rk a1 (σ a0) s := le_trans (by
    rw [hR, gm, rk]; simp only [Matrix.mul_assoc]; exact rank_mul_le_right _ _) r
  obtain ⟨y, hy⟩ := (Submodule.eq_of_le_of_finrank_le le r').ge ⟨Pi.single (σ a0) 1, rfl⟩
  have := congrFun hy a1
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_single_one, col_apply, hR, InitialDiagonalProjection, mul_diagonal, hs.col, if_pos le_rfl, mulVec,
    dotProduct, Finset.sum_eq_zero fun b _ => ?_] at this
  · simpa [hs.2] using this
  · by_cases o : b = σ a1
    · simp [o, not_le.2 l]
    · simp [TailDiagonalProjection, hs.1 a1 b o]
theorem gm_der (h : Uni u) {Y : Mx n} (hY : ∀ i j : Fin n, Y i j ≠ 0 → (i : ℕ) = j + 1) {a0 a1 : Fin n}
    (e : (a1 : ℕ) = a0 + 1) : (∀ b, (TailDiagonalProjection a1 * u) b a0 = 0) ∧ ((bl a1 u)⁻¹ * (TailDiagonalProjection a1 * (Y * u))) a1 a0 = Y a1 a0 := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [TailDiagonalProjection, diagonal_mul]; split_ifs with p
    · rw [h.up (show a0 < b by rw [Fin.le_def] at p; rw [Fin.lt_def]; omega), mul_zero]
    · simp
  rw [mul_apply, Finset.sum_eq_single a1 (fun b _ o => ?_) (by simp), (unitriangular_block h _).inv.dg, TailDiagonalProjection, diagonal_mul, mul_apply,
    Finset.sum_eq_single a0 (fun c _ o => ?_) (by simp), h.dg]
  · simp
  · by_cases p : Y a1 c = 0
    · simp [p]
    · exact absurd (Fin.ext (by have := hY _ _ p; omega)) o
  · rw [TailDiagonalProjection, diagonal_mul]; split_ifs with p
    · rw [mul_apply, Finset.sum_eq_zero fun c _ => ?_]
      · simp
      by_cases q : Y b c = 0
      · simp [q]
      · have : (b : ℕ) ≠ a1 := fun x => o (Fin.ext x)
        rw [h.up (show a0 < c by have := hY _ _ q; rw [Fin.le_def] at p; rw [Fin.lt_def]; omega), mul_zero]
    · simp
end LocalHarmonicAnalysis.RealWhittakerUniqueness
end
end
