import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {E E' E'' I J : Type} [AddCommGroup E] [Module ℂ_[p] E] [TopologicalSpace E]
  [AddCommGroup E'] [Module ℂ_[p] E'] [TopologicalSpace E'] [AddCommGroup E''] [Module ℂ_[p] E''] [TopologicalSpace E'']

variable (p E) in
class Weak : Prop where
  sep : ∀ x : E, (∀ Λ : E →L[ℂ_[p]] ℂ_[p], Λ x = 0) → x = 0
  refl : ∀ φ : Module.Dual ℂ_[p] (E →L[ℂ_[p]] ℂ_[p]), ∃ x, ∀ Λ, φ Λ = Λ x

instance : Weak p ℂ_[p] := ⟨fun _ h => h (.id _ _), fun φ => ⟨φ (.id _ _), fun Λ => by
  rw [show Λ = Λ 1 • .id _ _ by ext; simp]; simp⟩⟩

instance [h : Weak p E] : Weak p (I → E) := by
  classical
  refine ⟨fun x k => funext fun i => h.sep _ fun Λ => k (Λ.comp (.proj i)), fun φ => ?_⟩
  choose x hx using fun i : I => h.refl (φ ∘ₗ ⟨⟨fun Λ => Λ.comp (.proj i), fun _ _ => rfl⟩, fun _ _ => rfl⟩)
  refine ⟨x, fun Λ => ?_⟩
  have := (Λ.continuous.tendsto' 0 0 (map_zero _)).eventually_ne zero_ne_one
  rw [nhds_pi] at this
  obtain ⟨s, t, ht, sub⟩ := mem_pi'.1 this
  have z (y : I → E) (hy : ∀ i ∈ s, y i = 0) : Λ y = 0 := by_contra fun n =>
    @sub ((Λ y)⁻¹ • y) (fun i hi => by simpa [hy i hi] using mem_of_mem_nhds (ht i)) (by simp [n])
  have : Λ = ∑ i ∈ s, (Λ.comp (.single _ _ i)).comp (.proj i) := ContinuousLinearMap.ext fun y => by
    simpa [sub_eq_zero] using z (y - ∑ i ∈ s, Pi.single i (y i)) (by simp +contextual)
  rw [this, map_sum, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i _

instance : Weak p (Matrix I J ℂ_[p]) := inferInstanceAs (Weak p (I → J → ℂ_[p]))

variable (p) in
structure IsContinuousLinear (f : E → E') : Prop extends IsLinearMap ℂ_[p] f where
  cont : Continuous f

namespace IsContinuousLinear
variable {f g : E → E'}
def clm (h : IsContinuousLinear p f) : E →L[ℂ_[p]] E' := ⟨h.1.mk', h.cont⟩
theorem of (f : E →L[ℂ_[p]] E') : IsContinuousLinear p f := ⟨f.isLinear, f.2⟩
theorem id : IsContinuousLinear p fun x : E => x := of (.id _ _)
theorem zero : IsContinuousLinear p fun _ : E => (0 : E') := of 0
theorem comp {g : E' → E''} (k : IsContinuousLinear p g) (h : IsContinuousLinear p f) : IsContinuousLinear p fun x => g (f x) := of (k.clm.comp h.clm)
theorem app {f : E → I → E'} (h : IsContinuousLinear p f) (i : I) : IsContinuousLinear p (f · i) := (of (.proj i)).comp h
theorem pi {f : E → I → E'} (h : ∀ i, IsContinuousLinear p (f · i)) : IsContinuousLinear p f := of (.pi fun i => (h i).clm)
theorem tendsto (h : IsContinuousLinear p f) {l : Filter J} {a b : J → E} (k : Tendsto (fun j => a j - b j) l (𝓝 0)) :
    Tendsto (fun j => f (a j) - f (b j)) l (𝓝 0) := ((h.cont.tendsto' 0 0 h.1.map_zero).comp k).congr fun _ => h.1.map_sub _ _
variable [IsTopologicalAddGroup E']
theorem sum {f : I → E → E'} (h : ∀ i, IsContinuousLinear p (f i)) (s : Finset I) : IsContinuousLinear p fun x => ∑ i ∈ s, f i x := by
  convert of (∑ i ∈ s, (h i).clm); rw [ContinuousLinearMap.sum_apply]; rfl
theorem sub (h : IsContinuousLinear p f) (k : IsContinuousLinear p g) : IsContinuousLinear p fun x => f x - g x := of (h.clm - k.clm)
theorem zsmul (h : IsContinuousLinear p f) (c : ℤ) : IsContinuousLinear p fun x => c • f x := of (c • h.clm)
variable [ContinuousConstSMul ℂ_[p] E']
theorem smul (h : IsContinuousLinear p f) (c : ℂ_[p]) : IsContinuousLinear p fun x => c • f x := of (c • h.clm)
theorem comb {f : I → E → E'} (h : ∀ i, IsContinuousLinear p (f i)) (m : I →₀ ℂ_[p]) : IsContinuousLinear p fun x => Multivectors.comb m (f · x) := sum (fun i => (h i).smul _) _
end IsContinuousLinear

variable {l : Filter J} {k : J → E} {x : E}

variable (p l k x) in
def Solves : Prop := ∀ Λ : E →L[ℂ_[p]] ℂ_[p], Tendsto (fun j => Λ (k j)) l (𝓝 0) → Λ x = 0

theorem Solves.eq [IsTopologicalAddGroup E'] [w : Weak p E'] (h : Solves p l k x) {f g : E → E'} (hf : IsContinuousLinear p f) (hg : IsContinuousLinear p g)
    (t : Tendsto (fun j => f (k j) - g (k j)) l (𝓝 0)) : f x = g x :=
  sub_eq_zero.1 <| w.sep _ fun Λ => h (Λ.comp (hf.sub hg).clm) ((Λ.continuous.tendsto' 0 0 (map_zero _)).comp t)

theorem Solves.eq' [IsTopologicalAddGroup E'] [Weak p E'] (h : Solves p l k x) {f g : E → E'} (hf : IsContinuousLinear p f) (hg : IsContinuousLinear p g)
    (t : ∀ᶠ j in l, f (k j) = g (k j)) : f x = g x := h.eq hf hg (tendsto_nhds_of_eventually_eq (t.mono fun _ => sub_eq_zero.2))

theorem IsContinuousLinear.tendsto_of_solves [w : Weak p E] {Λ : E → ℂ_[p]} (hΛ : IsContinuousLinear p Λ) (h : ∀ x, Solves p l k x → Λ x = 0) :
    Tendsto (fun j => Λ (k j)) l (𝓝 0) := by
  let N : Submodule ℂ_[p] (E →L[ℂ_[p]] ℂ_[p]) :=
    { carrier := {Λ | Tendsto (fun j => Λ (k j)) l (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' a b := by simpa using Tendsto.add a b
      smul_mem' c _ a := by simpa using Tendsto.const_mul c a }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N hΛ.clm).1 fun φ hφ => ?_
  obtain ⟨x, hx⟩ := w.refl φ
  exact (hx _).trans (h x fun Λ t => (hx Λ).symm.trans ((Submodule.mem_dualAnnihilator _).1 hφ Λ t))

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (Λ : Line K N)

structure IsMove (mv : Bool → GL (Fin N) K → E → E) : Prop where
  lin : ∀ s g, IsLinearMap ℂ_[p] (mv s g)
  mul : ∀ s y g α, mv s (onSide s y g) α = mv s g (mv s y α)
  comm : ∀ g h α, mv true g (mv false h α) = mv false h (mv true g α)

theorem Line.exists_comb_mean (c : ℕ) : ∃ m : GL (Fin N) K →₀ ℂ_[p], ∀ (M : Type) [AddCommGroup M] [Module ℂ_[p] M] s (f : GL (Fin N) K → M),
    Inv s c f → Λ.mean f = comb m f := by
  obtain ⟨V, hV, -⟩ := exists_subgroup_cong (K := K) (N := N) c
  have := Periodic.of_locConst Λ.smooth
  have := (V.toSubgroup.subgroupOf Λ.J).quotient_finite_of_isOpen (V.isOpen.preimage continuous_subtype_val)
  have : (V.toSubgroup.subgroupOf Λ.J).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U := (V.toSubgroup.subgroupOf Λ.J ⊓ periods Λ.ϰ).normalCore
  have := Fintype.ofFinite (Λ.J ⧸ U)
  refine ⟨(U.index : ℂ_[p])⁻¹ • ∑ g : Λ.J ⧸ U, .single g.out.1 (Λ.ϰ g.out : ℂ_[p])⁻¹, fun M _ _ s f h => ?_⟩
  rw [Line.mean, avg_eq (U := U), comb, ← Finsupp.linearCombination_apply]
  · simp only [map_smul, map_sum, Finsupp.linearCombination_single]
  intro u hu g
  have le := Subgroup.normalCore_le _ hu
  refine congr_arg₂ (· • ·) (by rw [le.2 g]) ?_
  cases s
  · simpa using congr_fun (h _ (hV.le (hu g).1)) g
  · exact congr_fun (h _ (hV.le le.1)) g

theorem Line.exists_comb_proj (n : ℕ) (g : GL (Fin N) K) : ∃ m : GL (Fin N) K →₀ ℂ_[p], ∀ (M : Type) [AddCommGroup M] [Module ℂ_[p] M]
    (mv : Bool → GL (Fin N) K → M → M), IsMove mv → ∀ α, (∀ s, ∀ y ∈ cong K N n, mv s y α = α) → ∀ s,
    (Λ.mean fun a => mv true a (Λ.mean fun b => mv false b (mv s g α))) = comb m fun a => mv true a (comb m fun b => mv false b (mv s g α)) := by
  have cj (g : GL (Fin N) K) : ∀ᶠ y in 𝓝 1, g * y * g⁻¹ ∈ cong K N n :=
    (IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp) (hasBasis_cong.mem n)
  obtain ⟨c, hc⟩ := hasBasis_cong.mem_iff.1 ((cj 1).and ((cj g).and (cj g⁻¹)))
  obtain ⟨m, hm⟩ := Λ.exists_comb_mean c
  refine ⟨m, fun M _ _ mv h α hα s => ?_⟩
  have fix (s' y) (hy : y ∈ cong K N c) : mv s' y (mv s g α) = mv s g α := by
    obtain ⟨a, b, c⟩ := hc hy
    replace a : y ∈ cong K N n := by simpa using a
    cases s <;> cases s'
    · conv_rhs => rw [← hα false _ b]
      simp [← h.mul]
    · rw [h.comm, hα _ _ a]
    · rw [← h.comm, hα _ _ a]
    · conv_rhs => rw [← hα true _ c]
      simp [← h.mul, mul_assoc]
  rw [hm M false (fun b => mv false b (mv s g α)) fun y hy => funext fun b => by rw [Function.comp, h.mul, fix _ _ hy]]
  refine hm M true _ fun y hy => funext fun a => ?_
  rw [Function.comp, h.mul]
  exact congr_arg _ ((map_finsuppSum (h.lin true y).mk' _ _).trans (Finsupp.sum_congr fun b _ =>
    ((h.lin true y).2 _ _).trans (congr_arg _ ((h.comm _ _ _).trans (congr_arg _ (fix _ _ hy))))))

variable {ω : GL (Fin N) K → ℂ_[p]} {s : Bool} {n : ℕ}

theorem Line.tendsto_comb [Weak p E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ_[p] E] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ_[p] Y]
    {mv : J → Bool → GL (Fin N) K → Y → Y} (hmv : ∀ j, IsMove (mv j)) {km : Bool → GL (Fin N) K → E → E} (hkm : IsMove km)
    (cl : ∀ s g, IsContinuousLinear p (km s g)) (κ : J → Y →ₗ[ℂ_[p]] E)
    (near : ∀ (α : J → Y) C, (∀ j, ‖α j‖ ≤ C) → ∀ s g, (∃ C, ∀ j, ‖mv j s g (α j)‖ ≤ C) ∧
      Tendsto (fun j => κ j (mv j s g (α j)) - km s g (κ j (α j))) l (𝓝 0))
    {α : J → Y} {C : ℝ} (bd : ∀ j, ‖α j‖ ≤ C) (lev : ∀ j s, ∀ y ∈ cong K N n, mv j s y (α j) = α j) {z : E → ℂ_[p]} (hz : IsContinuousLinear p z)
    (x : GL (Fin N) K →₀ ℂ_[p]) (h : ∀ k, Solves p l (fun j => κ j (α j)) k → (∀ s, ∀ y ∈ cong K N n, km s y k = k) →
      comb x (fun g => z (Λ.mean fun a => km true a (Λ.mean fun b => km false b (km s g k)))) = 0) :
    Tendsto (fun j => comb x fun g => z (κ j (Λ.mean fun a => mv j true a (Λ.mean fun b => mv j false b (mv j s g (α j)))))) l (𝓝 0) := by
  choose m hm using Λ.exists_comb_proj n
  let Sim (α : J → Y) (k : J → E) := (∃ C, ∀ j, ‖α j‖ ≤ C) ∧ Tendsto (fun j => κ j (α j) - k j) l (𝓝 0)
  have move {α k} (s g) (h : Sim α k) : Sim (fun j => mv j s g (α j)) fun j => km s g (k j) :=
    h.1.elim fun C hC => (near α C hC s g).imp_right fun t => by simpa using t.add ((cl s g).tendsto h.2)
  have sum {α : GL (Fin N) K → J → Y} {k : GL (Fin N) K → J → E} (x : _ →₀ ℂ_[p]) (h : ∀ g, Sim (α g) (k g)) :
      Sim (fun j => comb x (α · j)) fun j => comb x (k · j) := by
    choose C hC using fun g => (h g).1
    refine ⟨⟨∑ g ∈ x.support, ‖x g‖ * C g, fun j => norm_sum_le_of_le _ fun g _ => (norm_smul_le _ _).trans (by gcongr; apply hC)⟩, ?_⟩
    simpa [comb, Finsupp.sum, smul_sub] using tendsto_finsetSum x.support fun g _ => (h g).2.const_smul (x g)
  have s0 : Sim α fun j => κ j (α j) := ⟨⟨C, bd⟩, by simpa using tendsto_const_nhds⟩
  have zc (f : GL (Fin N) K → E) : comb x (fun g => z (f g)) = z (comb x f) :=
    ((map_finsuppSum hz.clm _ _).trans (Finsupp.sum_congr fun _ _ => hz.1.2 _ _)).symm
  have a := hz.tendsto (sum x fun g => sum (m g) fun a => move true a <| sum (m g) fun b => move false b <| move s g s0).2
  have b := (hz.comp (IsContinuousLinear.comb (fun g => IsContinuousLinear.comb (fun a => (cl true a).comp (IsContinuousLinear.comb (fun b => (cl false b).comp (cl s g)) (m g))) (m g)) x)).tendsto_of_solves
    (l := l) (k := fun j => κ j (α j)) fun k hk => by
      have lv (s y) (hy : y ∈ cong K N n) : km s y k = k :=
        (hk.eq IsContinuousLinear.id (cl s y) (by simpa only [lev _ s y hy] using (near α C bd s y).2)).symm
      simpa only [hm _ E km hkm k lv, zc] using h k hk lv
  have κc (j) (f : GL (Fin N) K → Y) : comb x (fun g => κ j (f g)) = κ j (comb x f) := by simp [comb, Finsupp.sum]
  simpa only [fun j g => hm g Y _ (hmv j) _ (lev j), zc, κc, sub_add_cancel, add_zero] using a.add b

theorem Inv.isLocallyConstant {X : Type} {F : GL (Fin N) K → X} (h : Inv s n F) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  cases s
  on_goal 1 => rw [← map_mul_right_nhds_one g]
  on_goal 2 => rw [← map_mul_left_nhds_one g]
  all_goals exact eventually_map.2 (eventually_of_mem (hasBasis_cong.mem n) fun y hy => congr_fun (h y hy) g)

theorem eventually_comb_le {F : J → GL (Fin N) K → ℂ_[p]} (hF : ∀ j, Inv s n (F j)) {c : ℕ} (hω : Inv (!s) c ω)
    (h : ∀ x, Rel s ω x → Tendsto (fun j => comb x (F j)) l (𝓝 0)) (C : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ j in l, ∀ x, Rel s ω x → (∀ g ∈ x.support, ‖x g‖ ≤ C ∧ ∀ a b, ‖g a b‖ ≤ C ∧ ‖g⁻¹ a b‖ ≤ C) → ‖comb x (F j)‖ ≤ ε := by
  have := FiniteDimensional.proper ℚ_[p] K
  let Ψ (g : GL (Fin N) K) := (fun j => F j g, fun y => ω (onSide s y g))
  have lc : IsLocallyConstant Ψ := .prodMk
    (Inv.isLocallyConstant (s := s) (n := n) fun y hy => funext₂ fun g j => congr_fun (hF j y hy) g)
    (Inv.isLocallyConstant (s := !s) (n := c) fun u hu => funext₂ fun g y => by
      have := congr_fun (hω u hu) (onSide s y g)
      cases s <;> simpa [mul_assoc] using this)
  obtain ⟨r, lc, hr⟩ : ∃ r : GL (Fin N) K → GL (Fin N) K, IsLocallyConstant r ∧ ∀ g, Ψ (r g) = Ψ g :=
    ⟨_, lc.comp Ψ.invFun, fun g => Function.invFun_eq ⟨g, rfl⟩⟩
  have box := (isCompact_closedBall (0 : K) C).matrix (m := Fin N) (n := Fin N)
  obtain ⟨D, cpt, mem⟩ : ∃ D : Set (GL (Fin N) K), IsCompact D ∧ ∀ g : GL (Fin N) K, (∀ a b, ‖g a b‖ ≤ C ∧ ‖g⁻¹ a b‖ ≤ C) → g ∈ D :=
    ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (box.prod (box.image MulOpposite.continuous_op)), fun g h =>
      ⟨fun a b => mem_closedBall_zero_iff.2 (h a b).1, g⁻¹.1, fun a b => mem_closedBall_zero_iff.2 (h a b).2, rfl⟩⟩
  have := isCompact_iff_compactSpace.1 cpt
  obtain ⟨R, hR⟩ : ∃ R : Submodule ℂ_[p] (GL (Fin N) K →₀ ℂ_[p]), ∀ x, x ∈ R ↔ Rel s ω x :=
    ⟨⨅ y, LinearMap.ker (Finsupp.linearCombination _ (ω ∘ onSide s y)), fun _ => Submodule.mem_iInf _⟩
  obtain ⟨q, hq⟩ := (LinearMap.id : R →ₗ[ℂ_[p]] R).exists_extend
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt ε0 C
  filter_upwards [(lc.comp_continuous (continuous_subtype_val (p := (· ∈ D)))).range_finite.eventually_all.2 fun g _ =>
    (tendsto_norm_zero.comp (h _ ((hR _).1 (q (.single g 1)).2))).eventually_le_const δ0] with j hj x hx bd
  have e (f : GL (Fin N) K → ℂ_[p]) (k : ∀ g, f (r g) = f g) : comb (∑ g ∈ x.support, x g • Finsupp.single (r g) (1 : ℂ_[p])) f = comb x f := by
    rw [comb, ← Finsupp.linearCombination_apply]; simp [k, comb, Finsupp.sum]
  have := congr_arg Subtype.val (LinearMap.congr_fun hq ⟨_, (hR _).2 fun y => (e _ fun g => congr_arg (·.2 y) (hr g)).trans (hx y)⟩)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, LinearMap.id_apply] at this
  rw [← e _ fun g => congr_arg (·.1 j) (hr g), ← this, comb, ← Finsupp.linearCombination_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ε0.le fun g hg => ?_
  rw [map_smul]
  exact (norm_mul_le_of_le (bd g hg).1 (hj _ ⟨⟨g, mem g (bd g hg).2⟩, rfl⟩)).trans hδ.le

end ArtinSoluble.L.Multivectors
