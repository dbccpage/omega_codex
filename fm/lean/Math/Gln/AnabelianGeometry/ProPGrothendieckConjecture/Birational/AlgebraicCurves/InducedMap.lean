import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FractionMapStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Filter Topology
theorem isAlgebraic_int_map_endomorphism {T : Type} [Field T] (f : T →+* T) {z : T} (h : IsAlgebraic ℤ z) : IsAlgebraic ℤ (f z) := h.algHom f.toIntAlgHom
theorem nearOne_of_eventually_nhds_one (X : Bd) {R : X.P → Prop} (h : ∀ᶠ g in 𝓝 1, R g) : HoldsNearIdentity₂ X R := by
  obtain ⟨E, f, e⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional E.toSubalgebra.toSubmodule).2 f
  refine ⟨S, fun g o => e ((mem_fixingSubgroup_iff _ _).2 fun x m => ?_)⟩
  exact LinearMap.eqOn_span' (f := g.toLinearMap) (g := LinearMap.id) o (hS.ge m)
def inducesNearOne {X Y : Bd} (α : X.P ≃ₜ* Y.P) (μ : ConstantFixingEndomorphisms X.T) (ν : ConstantFixingEndomorphisms Y.T) : Prop :=
  ∀ᶠ g : X.P in 𝓝 1, FixesAlgebraicNumbers g → ∃ h : X.P, (∀ z, μ.1 (h z) = g (μ.1 z)) ∧ ∀ z, ν.1 (α h z) = α g (ν.1 z)
variable {X Y : Bd} {α : X.P ≃ₜ* Y.P}
theorem kw_symm (k : Kw α) : Kw α.symm := fun g => by rw [← k, α.apply_symm_apply]
theorem continuousMulEquiv_tendsto_nhds_one (α : X.P ≃ₜ* Y.P) : Tendsto α (𝓝 1) (𝓝 1) := (map_continuous α).tendsto' _ _ (map_one α)
theorem inducesNearOne_symm (k : Kw α) {μ ν} (h : inducesNearOne α μ ν) : inducesNearOne α.symm ν μ := by
  filter_upwards [(continuousMulEquiv_tendsto_nhds_one α.symm).eventually h] with g o f
  obtain ⟨h, a, b⟩ := o ((kw_symm k g).2 f)
  exact ⟨α h, by simpa using b, by simpa using a⟩
theorem inducesNearOne_unique (z1 : Z1) (gt : Y.HasOddPrimeBaseCondition) (k : Kw α) {μ ν ν'} (h : inducesNearOne α μ ν) (h' : inducesNearOne α μ ν') : ν = ν' := by
  refine z1 Y ν ν' gt (nearOne_of_eventually_nhds_one Y ?_)
  filter_upwards [inducesNearOne_symm k h, inducesNearOne_symm k h'] with g o o' f
  obtain ⟨h, a, b⟩ := o f
  obtain ⟨h', a', b'⟩ := o' f
  obtain rfl : h = h' := α.symm.injective (AlgEquiv.ext fun z => μ.1.injective ((b z).trans (b' z).symm))
  exact ⟨h, fun z => ⟨a z, a' z⟩⟩
theorem apply_eq_of_intertwines_of_isAlgebraic_int {μ : ConstantFixingEndomorphisms X.T} {g h : X.P} (a : ∀ z, μ.1 (h z) = g (μ.1 z)) (z : X.T) (m : IsAlgebraic ℤ z) : h z = g z := by
  rw [← μ.2 (h z) (isAlgebraic_int_map_endomorphism (h : X.T →+* X.T) m), a, μ.2 z m]
theorem inducesNearOne_mul (w : W0) {μ ν μ' ν'} (h : inducesNearOne α μ ν) (h' : inducesNearOne α μ' ν') : inducesNearOne α (μ * μ') (ν * ν') := by
  obtain ⟨-, U, r, c, -, e⟩ := (w X).2.2.2 μ
  have t := (c.tendsto' _ _ (map_one r)).eventually h'
  have u : map Subtype.val (𝓝 (1 : U)) = 𝓝 1 := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨1, U.one_mem⟩
  unfold inducesNearOne at h ⊢
  rw [← u, eventually_map] at h ⊢
  filter_upwards [h, t] with g o o' f
  obtain ⟨h, a, b⟩ := o f
  obtain rfl : h = r g := AlgEquiv.ext fun z => μ.1.injective ((a z).trans (e g z).symm)
  obtain ⟨h', a', b'⟩ := o' fun z m => (apply_eq_of_intertwines_of_isAlgebraic_int a z m).trans (f z m)
  exact ⟨h', fun z => (congrArg μ.1 (a' z)).trans (a _), fun z => (congrArg ν.1 (b' z)).trans (b _)⟩
theorem exists_inducesNearOne (w : W0) (p5 : P5) (gt : Y.HasOddPrimeBaseCondition) (k : Kw α) (μ : ConstantFixingEndomorphisms X.T) : ∃ ν, inducesNearOne α μ ν := by
  obtain ⟨-, U, r, c, op, e⟩ := (w X).2.2.2 μ
  let U' := U.comap (α.symm : Y.P →* X.P) (map_continuous α.symm)
  let s : U' →* U := ((α.symm : Y.P →* X.P).comp U'.toSubgroup.subtype).codRestrict U fun g => g.2
  have al : ∀ y : Y.T, IsAlgebraic ℤ y ↔ (y : Y.Ω) ∈ Y.kb := fun y =>
    (isAlgebraic_algHom_iff (algebraMap Y.T Y.Ω).toIntAlgHom (algebraMap Y.T Y.Ω).injective).symm.trans ((w Y).2.1 y).1
  obtain ⟨θ, t1, t2⟩ := p5 Y Y (RingEquiv.refl _) U' (((α : X.P →* Y.P).comp r).comp s) gt
    ((map_continuous α).comp (c.comp (((map_continuous α.symm).comp continuous_subtype_val).subtype_mk _))) (by
      convert α.toHomeomorph.isOpenMap _ op.isOpen_range using 1
      ext g
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨_, ⟨s g, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        refine ⟨⟨α g, show α.symm (α g) ∈ U by simp⟩, congrArg (fun g => α (r g)) (Subtype.ext (α.symm_apply_apply g.1))⟩) (by
      intro g a b x y hx hy hb
      obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
      have f : FixesAlgebraicNumbers ⇑((s g).1⁻¹ * r (s g)) := fun z m => (s g).1.symm_apply_eq.2 (apply_eq_of_intertwines_of_isAlgebraic_int (e (s g)) z m)
      have := (k _).2 f x ((al x).2 (hx ▸ a.2))
      rw [map_mul, map_inv, show α (s g).1 = g.1 from α.apply_symm_apply g.1] at this
      exact (congrArg Subtype.val (g.1.symm_apply_eq.1 this)).trans hb)
  refine ⟨⟨θ, fun z m => Subtype.ext (t1 ⟨z, (al z).1 m⟩ z rfl)⟩, ?_⟩
  filter_upwards [U.mem_nhds_one] with g o _
  refine ⟨r ⟨g, o⟩, e _, fun z => ?_⟩
  refine Eq.trans ?_ (t2 ⟨α g, show α.symm (α g) ∈ U by simpa using o⟩ z)
  exact congrArg (fun g => θ (α (r g) z)) (Subtype.ext (α.symm_apply_apply g).symm)
theorem inducesNearOne_apply_eq_of_eq_aut (z1 : Z1) (gt : Y.HasOddPrimeBaseCondition) (k : Kw α) {μ ν} (h : inducesNearOne α μ ν) (g : X.P) (e : ∀ z, μ.1 z = g z) (z : Y.T) : ν.1 z = α g z := by
  have f : FixesAlgebraicNumbers (α g) := (k g).2 fun z m => (e z).symm.trans (μ.2 z m)
  rw [inducesNearOne_unique z1 gt k h (ν' := ⟨α g, f⟩) (Eventually.of_forall fun d _ => ⟨g⁻¹ * d * g, fun z => by simp [e], fun z => by simp⟩)]
  rfl
theorem inducesNearOne_conj (z1 : Z1) (gt : Y.HasOddPrimeBaseCondition) (k : Kw α) {μ μ' ν ν'} (h : inducesNearOne α μ μ') (h' : inducesNearOne α ν ν') (g : X.P) (e : ∀ z, ν.1 (g z) = g (μ.1 z)) (z : Y.T) :
    ν'.1 (α g z) = α g (μ'.1 z) := by
  let n : ConstantFixingEndomorphisms Y.T := ⟨((α g : Y.T →+* Y.T).comp μ'.1).comp ((α g).symm : Y.T →+* Y.T), fun z m =>
    (congrArg (α g) (μ'.2 _ (isAlgebraic_int_map_endomorphism ((α g).symm : Y.T →+* Y.T) m))).trans ((α g).apply_symm_apply z)⟩
  have t : Tendsto (fun d : X.P => g⁻¹ * d * g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  rw [inducesNearOne_unique z1 gt k h' (ν' := n) ?_]
  · exact congrArg (fun z => α g (μ'.1 z)) ((α g).symm_apply_apply z)
  filter_upwards [t.eventually h] with d o f
  obtain ⟨h, a, b⟩ := o fun z m => g.symm_apply_eq.2 (f _ (isAlgebraic_int_map_endomorphism (g : X.T →+* X.T) m))
  refine ⟨g * h * g⁻¹, fun z => ?_, fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := g.surjective z
    simp [e, a]
  · simp [n, b]
theorem existsEndomorphismMonoidIso_of (w : W0) (p5 : P5) (z1 : Z1) : ExistsEndomorphismMonoidIso := by
  intro X Y α gx gy k
  choose b hb using exists_inducesNearOne w p5 gy k
  choose c hc using exists_inducesNearOne w p5 gx (kw_symm k)
  refine ⟨⟨⟨b, c, fun μ => inducesNearOne_unique z1 gx (kw_symm k) (hc _) (inducesNearOne_symm k (hb μ)), fun ν => inducesNearOne_unique z1 gy k (hb _) (inducesNearOne_symm (kw_symm k) (hc ν))⟩,
    fun μ ν => inducesNearOne_unique z1 gy k (hb _) (inducesNearOne_mul w (hb μ) (hb ν))⟩, fun g μ => ⟨⟨inducesNearOne_apply_eq_of_eq_aut z1 gy k (hb μ) g, fun e z => ?_⟩, fun ν => inducesNearOne_conj z1 gy k (hb μ) (hb ν) g⟩⟩
  simpa using inducesNearOne_apply_eq_of_eq_aut z1 gx (kw_symm k) (inducesNearOne_symm k (hb μ)) (α g) e z
end ProPGrothendieck.Birational₂
