import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.CupProductHeisenberg
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalModel
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.CuspExponent
open Filter Topology Weights AbsoluteGrothendieck Pointwise
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)

variable {p : ℕ} [Fact p.Prime] {σ : padicAbsGaloisGroup p} {G : Type} [Group G] [TopologicalSpace G]

variable (σ) in
def HasCyclotomicMultiplier (φ : G → G) : Prop :=
  ∀ (m u : ℕ) [NeZero m], IsExponent σ m u → ∀ B : CupProduct G (ZMod m),
    ∃ h, IsPrimitive (fun x y => B (φ x) (φ y) - u * B x y) h

theorem natCast_eq_of_isExponent {m u u' : ℕ} [NeZero m] (h : IsExponent σ m u)
    (h' : IsExponent σ m u') : (u : ZMod m) = u' :=
  (ZMod.natCast_eq_natCast_iff ..).2 (h.modEq h' (NeZero.pos m))

theorem HasCyclotomicMultiplier.intersection {φ : G →* G} (h : HasCyclotomicMultiplier σ φ)
    (hφ : Continuous φ) {m u g n : ℕ} [NeZero m] (hu : IsExponent σ m u) (B : CupProduct G (ZMod m))
    {a b : Fin g → G} {c : Fin n → G} (hw : surfaceWord a b c = 1) (hc : ∀ i, c i = 1) :
    ∑ i, (B (φ (a i)) (φ (b i)) - B (φ (b i)) (φ (a i))) =
      u * ∑ i, (B (a i) (b i) - B (b i) (a i)) := by
  obtain ⟨D, hD⟩ := (B.comap φ hφ).exists_sub B u
  obtain ⟨h, hh⟩ : ∃ h, IsPrimitive D h := funext₂ hD ▸ h m u hu B
  have := hh.residue hw (by simp [hc])
  simp only [hD, hc, hh.map_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const_zero,
    MonoidHom.comp_apply] at this ⊢
  linear_combination this

theorem isSurfacePresentation_of_preAll {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : ProfiniteSurfaceGroupLocal.PreAll a b c) : IsSurfacePresentation a b c := by
  simp only [IsSurfacePresentation, funext_iff]
  exact h

section graph
variable [IsTopologicalGroup G] {k n : ℕ} {Γ : MarkedGraphOfGroups.CuspidalGraphOfGroups G k n} {c : Fin n → G} (hS : ProfiniteNodalTheorem.HasHyperbolicVertexGroups Γ c)
  (hP : ProfiniteNodalTheorem.PresAll Γ)
include hS hP

theorem exists_isPrimitive_of_vertices {R : Type} [CommRing R] [Finite R] (B : CupProduct G R)
    (h : ∀ v, Γ.D v → R) (hh : ∀ v, IsPrimitive (B.comap (Γ.D v).subtype continuous_subtype_val) (h v))
    (edge : ∀ e, h _ (Γ.yD (.inl (e, false))) + h _ (Γ.yD (.inl (e, true))) +
      B (Γ.t e) (Γ.y (.inl (e, false))) - B (Γ.y (.inl (e, false))) (Γ.t e) +
      B (Γ.y (.inl (e, false))) (Γ.y (.inl (e, true))) = 0) : ∃ h, IsPrimitive B h := by
  have glue : Γ.Cmp (fun v => B.character.comp (Γ.D v).subtype) (B.character ∘ Γ.t) := fun e => by
    simpa [MarkedGraphOfGroups.CuspidalGraphOfGroups.yD] using congrArg B.character (hS.2.1 e)
  obtain ⟨⟨ψ, q⟩, ⟨hψ, root, vertices, paths⟩, -⟩ := hP (Heisenberg B.pairing) (fun v => (hh v).lift)
    (fun e => ⟨(B.character (Γ.t e)).toAdd, 0⟩) (fun v => (hh v).isLocallyConstant_lift) fun e =>
      Heisenberg.ext (glue e) (.trans (by simp [MarkedGraphOfGroups.CuspidalGraphOfGroups.yD]; ring) (edge e))
  let π := Heisenberg.proj B.pairing
  exact ⟨_, .of_lift hψ <| congrArg Prod.fst <|
    (hP _ _ _ (fun _ => B.isLocallyConstant.comp_continuous continuous_subtype_val) glue).unique
      (y₁ := (π.comp ψ, π ∘ q)) (y₂ := (B.character, 1))
      ⟨hψ.comp π, congrArg π root, fun v d => congrArg π (vertices v d), fun e => congrArg π (paths e)⟩
      ⟨B.isLocallyConstant, rfl, by simp, by simp⟩⟩

theorem hasCyclotomicMultiplier_of_graph (flags : ∀ v, 1 ≤ Γ.nv v) (φ : G →* G) (hφ : Continuous φ)
    (x : Fin (Γ.r + 1) → G) (hx : ∀ v, ∀ d ∈ Γ.D v, (x v)⁻¹ * φ d * x v ∈ Γ.D v)
    (edge : ∀ e, ∃ P : Bool → G, φ (Γ.t e) = P true * Γ.t e * (P false)⁻¹ ∧ ∀ s,
      (P s)⁻¹ * x (Γ.vx (.inl (e, s))) ∈ Γ.D (Γ.vx (.inl (e, s))) ∧
      IsCyclotomicPower σ (Γ.y (.inl (e, s))) ((P s)⁻¹ * φ (Γ.y (.inl (e, s))) * P s)) :
    HasCyclotomicMultiplier σ φ := by
  intro m u₀ _ hu₀ B
  obtain ⟨u, hu⟩ := exists_isExponent σ (mul_pos (NeZero.pos m) (Nat.card_pos (α := Heisenberg B.pairing)))
  rw [natCast_eq_of_isExponent hu₀ (hu.of_dvd (dvd_mul_right ..))]
  obtain ⟨D, hD⟩ := (B.comap φ hφ).exists_sub B u
  choose h hh _ using fun v => (B.comap (Γ.D v).subtype continuous_subtype_val).exists_isPrimitive
    (isSurfacePresentation_of_preAll (hS.1 v).2.2.1) ⟨0, flags v⟩
  obtain ⟨θ, hθ, θ_apply⟩ : ∃ θ : ∀ v, Γ.D v →* Γ.D v, (∀ v, Continuous (θ v)) ∧
      ∀ v d, (θ v d).1 = (x v)⁻¹ * φ d * x v :=
    ⟨fun v => .mk' (fun d => ⟨_, hx v d d.2⟩) fun _ _ => by simp [mul_assoc],
      fun v => .subtype_mk (by fun_prop) _, fun _ _ => rfl⟩
  let H (v) (d : Γ.D v) := h v (θ v d) + (B (x v) (φ d) - B (φ d) (x v)) - u * h v d
  have flag {f} {P : G} (mem : P⁻¹ * x (Γ.vx f) ∈ Γ.D (Γ.vx f))
      (power : IsCyclotomicPower σ (Γ.y f) (P⁻¹ * φ (Γ.y f) * P)) :
      (B.character (φ (Γ.y f))).toAdd = u • (B.character (Γ.y f)).toAdd ∧
      H _ (Γ.yD f) = u.choose 2 * B (Γ.y f) (Γ.y f) + u * (B P (Γ.y f) - B (Γ.y f) P) := by
    have coe : (Γ.yD f).1 = Γ.y f := rfl
    replace power : IsCyclotomicPower σ (Γ.yD f) (⟨_, mem⟩ * θ _ (Γ.yD f) * (⟨_, mem⟩ : Γ.D _)⁻¹) :=
      .of_coe (by simpa [θ_apply, coe, mul_assoc] using power)
    have := power.apply_eq (hh _).isLocallyConstant_lift Nat.card_pos pow_card_eq_one'
      (hu.of_dvd (dvd_mul_left ..))
    rw [← map_pow, IsPrimitive.lift_apply, IsPrimitive.lift_apply, (hh _).map_conj, (hh _).map_pow,
      MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv, mul_inv_cancel_comm] at this
    obtain ⟨base, centre⟩ := Heisenberg.mk.inj this
    replace base : (B.character (φ (Γ.y f))).toAdd = u • (B.character (Γ.y f)).toAdd := by
      simpa [θ_apply, coe] using base
    simp [H, θ_apply, coe, base] at centre ⊢
    linear_combination centre
  suffices ∃ h, IsPrimitive D h by rwa [funext₂ hD] at this
  refine exists_isPrimitive_of_vertices hS hP D H (fun v => ⟨?_, fun d d' => ?_⟩) fun e => ?_
  · exact (((hh v).1.comp_continuous (hθ v)).add
      ((B.isLocallyConstant.comp_continuous (hφ.comp continuous_subtype_val)).comp fun w =>
        B.pairing _ w.toAdd - B.pairing w.toAdd _)).sub ((hh v).1.comp ((u : ZMod m) * ·))
  · simp [H, hD, (hh v).map_mul, θ_apply]
    ring
  obtain ⟨P, path, ends⟩ := edge e
  obtain ⟨base₀, value₀⟩ := flag (ends false).1 (ends false).2
  obtain ⟨base₁, value₁⟩ := flag (ends true).1 (ends true).2
  have opposite : B.character (Γ.y (.inl (e, true))) = (B.character (Γ.y (.inl (e, false))))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa using congrArg B.character (hS.2.1 e))
  have binomial (u : ℕ) : (2 * u.choose 2 : ZMod m) = u * u - u := by
    induction u with
    | zero => simp
    | succ u ih => simp [Nat.choose_succ_succ]; linear_combination ih
  rw [value₀, value₁]
  simp [hD, base₀, base₁, opposite, path]
  linear_combination B (Γ.y (.inl (e, false))) (Γ.y (.inl (e, false))) * binomial u

end graph

theorem eventually_multiplier_of_nodal (hp : p ≠ 2) {A : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {π : E →* A} {g k : ℕ} {a b : Fin g → π.ker} (hπ : ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ p π a b)
    {Γ : MarkedGraphOfGroups.CuspidalGraphOfGroups π.ker k 0} (hΓ : ClosedProfiniteNodalTheorem.LeglessNodalConclusion p π g Γ) :
    ∀ᶠ e in 𝓝 1, HasCyclotomicMultiplier (π e).1 (MulAut.conjNormal (H := π.ker) e) := by
  obtain ⟨hA, hc, hs, hg, type⟩ := hπ
  obtain ⟨hk, hS, connected, genus, hP, rest⟩ := hΓ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hc).isCompact
  obtain ⟨-, flags, -, isOpen, -, -, vertex, flag, edge⟩ := ClosedProfiniteNodalTheorem.nodal_stabiliser_properties_holds p hp A E π g 0 a b _ k Γ
    ⟨hA, hc, hs, rfl, by omega, type⟩ ⟨hS, connected, ⟨genus, hk⟩, hP, rest⟩
  filter_upwards [isOpen.mem_nhds (one_mem _)] with e he
  have move {S : Subgroup E} (h : S.map π = (MarkedGraphOfGroups.E1 Γ).map π) : ∃ x : π.ker, x.1⁻¹ * e ∈ S := by
    obtain ⟨s, hs, same⟩ := h.ge ⟨e, he, rfl⟩
    exact ⟨⟨e * s⁻¹, by simp [same]⟩, by simpa using hs⟩
  have mem {v} {d : π.ker} : d ∈ Γ.D v ↔ d.1 ∈ MarkedGraphOfGroups.VertexStabiliser₂ Γ v := by
    rw [← Subgroup.mem_map_iff_mem π.ker.subtype_injective, ← (vertex v).2.2]
    exact and_iff_left d.2
  choose x hx using fun v => move (vertex v).2.1
  have ends {f} {P : π.ker} (h : P.1⁻¹ * e ∈ MarkedGraphOfGroups.St Γ f) : P⁻¹ * x (Γ.vx f) ∈ Γ.D (Γ.vx f) ∧
      IsCyclotomicPower (π e).1 (Γ.y f) (P⁻¹ * MulAut.conjNormal e (Γ.y f) * P) := by
    obtain ⟨-, le, -, -, -, power, -⟩ := flag f
    refine ⟨mem.2 (by simpa [mul_assoc] using mul_mem (le h) (inv_mem (hx _))), ?_⟩
    simpa [MonoidHom.mem_ker.1 P.2, MulAut.conjNormal_val] using IsCyclotomicPower.of_library (power _ h)
  refine hasCyclotomicMultiplier_of_graph hS hP flags (MulAut.conjNormal (H := π.ker) e).toMonoidHom
    (.subtype_mk (f := fun d : π.ker => e * d * e⁻¹) (by fun_prop) _) x (fun v d hd => mem.2 ?_) fun i => ?_
  · simpa [mul_assoc] using mul_mem (mul_mem (hx v) (mem.1 hd)) (inv_mem (hx v))
  obtain ⟨P, hP⟩ := move (flag (.inl (i, true))).2.2.1
  refine ⟨(cond · P ((MulAut.conjNormal e (Γ.t i))⁻¹ * P * Γ.t i)), by simp [mul_assoc],
    Bool.forall_bool.2 ⟨ends ?_, ends hP⟩⟩
  simpa [mul_assoc] using ((edge _ _ _ ⟨i, .inl ⟨rfl, rfl, rfl⟩⟩).2 _).1 hP

theorem exists_isPrimitive_of_affine {k R : Type} [Field k] [CharZero k] [CommRing R] [Finite R]
    (C : FieldCurve k) (affine : C.geometricCusps.Nonempty) (B : CupProduct C.geometric R)
    (hB : ∀ t : C.geometric, t.1 ∈ C.kernel → B.character t = 1) :
    ∃ h, IsPrimitive B h ∧ ∀ t : C.geometric, t.1 ∈ C.kernel → h t = 0 := by
  have : CompactSpace C.geometric := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  let N := C.kernel.subgroupOf C.geometric
  have closed : IsClosed (N : Set C.geometric) := isClosed_closure.preimage continuous_subtype_val
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ N closed
  have hq : Continuous (QuotientGroup.mk' N) := QuotientGroup.continuous_mk
  obtain ⟨g, hg⟩ := C.exists_hasGenus
  obtain ⟨n, P, hP, cusps⟩ := C.finite_geometricCusps.fin_param
  obtain ⟨_, j, -⟩ := cusps ▸ affine
  obtain ⟨a, b, c, type, -⟩ := C.exists_surfacePresentation _ hq (QuotientGroup.mk'_surjective N)
    QuotientGroup.eq_one_iff hg hP cusps
  obtain ⟨f, hf, factor⟩ := exists_factor hq (QuotientGroup.mk'_surjective N) B.isLocallyConstant
    ((QuotientGroup.ker_mk' N).trans_le hB)
  obtain ⟨h, hh, -⟩ := CupProduct.exists_isPrimitive ⟨B.V, B.pairing, f, hf⟩ type j
  exact ⟨_, factor ▸ hh.comap _ hq,
    fun t ht => (congrArg h ((QuotientGroup.eq_one_iff t).2 ht)).trans hh.map_one⟩

variable {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p}

section model
variable {k : Type} [Field k] [Algebra K k] (M : X.Model k)

def geometricMap : M.C.geometric →* X.Δ :=
  (M.f.comp M.C.geometric.subtype).codRestrict X.Δ fun s => M.map.le ⟨s, s.2, rfl⟩

@[simp] theorem coe_geometricMap (t : M.C.geometric) : (geometricMap M t).1 = M.f t := rfl

theorem continuous_geometricMap : Continuous (geometricMap M) :=
  (M.continuous.comp continuous_subtype_val).subtype_mk _

theorem mem_kernel (C : FieldCurve k) {V t} (hV : V ∈ C.places)
    (h : V.comap (algebraMap C.F C.Ω) ∉ C.cusps) (ht : t ∈ C.inertia V) : t ∈ C.kernel :=
  subset_closure (Subgroup.subset_closure ⟨V, hV, h, ht⟩)

theorem inertia_eq_one (hX : X.cuspGroups = ∅) {V t} (hV : V ∈ M.C.places) (ht : t ∈ M.C.inertia V) :
    M.f t = 1 :=
  (M.ker.ge (mem_kernel _ hV (fun h => Set.eq_empty_iff_forall_notMem.1 hX
    ((M.C.inertiaGroup V).map M.f) (M.cuspGroups.ge ⟨V, hV, h, rfl⟩)) ht)).1

theorem exists_isPrimitive_of_unramified [CharZero k] (hX : X.cuspGroups = ∅) {R : Type} [CommRing R]
    (B : CupProduct X.Δ R) (h : M.C.geometric → R)
    (hh : IsPrimitive (B.comap _ (continuous_geometricMap M)) h)
    (unramified : ∀ V ∈ M.C.places, ∀ t : M.C.geometric, t.1 ∈ M.C.inertia V → h t = 0) :
    ∃ h, IsPrimitive B h := by
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  have onto : Function.Surjective (geometricMap M) := fun x =>
    let ⟨s, hs, e⟩ := M.map.ge x.2; ⟨⟨s, hs⟩, Subtype.ext e⟩
  have le : M.C.kernel ≤ hh.lift.ker.map M.C.geometric.subtype := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (M.C.isClosed_geometric.isClosedMap_subtype_val _ (hh.isLocallyConstant_lift.isClosed_fiber 1))
    rintro t ⟨V, hV, -, ht⟩
    lift t to M.C.geometric using M.C.inertia_subset_geometric hV ht
    have : geometricMap M t = 1 := Subtype.ext (inertia_eq_one M hX hV ht)
    exact ⟨t, Heisenberg.ext (by simp [this]) (unramified V hV t ht), rfl⟩
  obtain ⟨ψ, hψ, factor⟩ := exists_factor (continuous_geometricMap M) onto hh.isLocallyConstant_lift
    fun t ht => (Subgroup.mem_map_iff_mem M.C.geometric.subtype_injective).1
      (le (M.ker.le ⟨congrArg Subtype.val (MonoidHom.mem_ker.1 ht), t.2⟩))
  exact ⟨_, .of_lift hψ ((MonoidHom.cancel_right onto).1 (congrArg (Heisenberg.proj _).comp factor))⟩

end model

theorem eventually_multiplier_of_model (N : LocalModel X ι) (hX : X.cuspGroups = ∅) :
    ∀ᶠ z : localGroup X ι in 𝓝 1, HasCyclotomicMultiplier z.1.2 (MulAut.conjNormal (H := X.Δ) z.1.1) := by
  obtain ⟨V, hV, -⟩ := N.M.C.exists_place_notMem Set.finite_empty
  obtain ⟨P, hP⟩ := (N.M.C.mem_places_iff_exists_geometric V).1 hV
  refine ((continuous_subtype_val.snd.tendsto (1 : localGroup X ι)).eventually
    (N.eventually_extends.and (N.eventually_smul_eq V))).mono fun z ⟨⟨s, hs⟩, fixed⟩ m u _ hu B => ?_
  have le : (punctured N.M.C V).kernel ≤ N.M.f.ker := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun t ⟨W, hW, _, ht⟩ => inertia_eq_one N.M hX hW ht)
    (isClosed_singleton.preimage N.M.continuous)
  obtain ⟨h, hh, zero⟩ : ∃ h, IsPrimitive (B.comap _ (continuous_geometricMap N.M)) h ∧
      ∀ t : N.M.C.geometric, t.1 ∈ (punctured N.M.C V).kernel → h t = 0 :=
    exists_isPrimitive_of_affine (punctured N.M.C V) ⟨P, mem_punctured hP rfl⟩
      (B.comap _ (continuous_geometricMap N.M))
      fun t ht => (congrArg B.character (show geometricMap N.M t = 1 from Subtype.ext (le ht))).trans
        B.character.map_one
  obtain ⟨d, hd⟩ := hs.exists_eq z.2
  have equivariant (t : N.M.C.geometric) : geometricMap N.M (MulAut.conjNormal s t) =
      d * MulAut.conjNormal z.1.1 (geometricMap N.M t) * d⁻¹ := Subtype.ext (by simp [hd, mul_assoc])
  obtain ⟨D, hD⟩ :=
    (B.comap (MulAut.conjNormal (H := X.Δ) z.1.1).toMonoidHom (continuous_conjNormal _)).exists_sub B u
  suffices ∃ h, IsPrimitive D h by rwa [funext₂ hD] at this
  refine exists_isPrimitive_of_unramified N.M hX D (fun t => h (MulAut.conjNormal s t) - u * h t)
    ⟨.sub (hh.1.comp_continuous ?_) (hh.1.comp ((u : ZMod m) * ·)), fun t t' => ?_⟩ fun W hW t ht => ?_
  · exact .subtype_mk (f := fun t : N.M.C.geometric => s * t * s⁻¹) (by fun_prop) _
  · simp [hD, hh.map_mul, equivariant]
    ring
  by_cases above : W.comap (algebraMap N.M.C.F _) = V.comap (algebraMap N.M.C.F _)
  · obtain ⟨δ, hδ, fixed⟩ := fixed s hs W hW above
    have power := (hs.mul hδ).isCyclotomicPower hW fixed ht
    lift δ to N.M.C.geometric using hδ
    replace power : IsCyclotomicPower z.1.2 t (δ * MulAut.conjNormal s t * δ⁻¹) :=
      .of_coe (by simpa [mul_assoc] using power)
    obtain ⟨u', hu', same⟩ := power m (NeZero.pos m) _ (hh.1.eventually_eq _)
    have : geometricMap N.M t = 1 := Subtype.ext (inertia_eq_one N.M hX hW ht)
    rw [natCast_eq_of_isExponent hu hu', sub_eq_zero, eq_comm]
    simpa [hh.map_pow, hh.map_conj, equivariant, this] using same
  · have mem := mem_kernel (punctured N.M.C V) hW above ht
    rw [zero t mem, zero _ ((punctured N.M.C V).normal_kernel.conj_mem _ mem s)]
    simp

theorem eventually_multiplier [NumberField K] {v : Place K} (hX : X.IsClosedSurface) (hp : p ≠ 2)
    (hv : Induces ι v) (hW : X.WeightsAt v) :
    ∀ᶠ z : localGroup X ι in 𝓝 1, HasCyclotomicMultiplier z.1.2 (MulAut.conjNormal (H := X.Δ) z.1.1) := by
  have ⟨g, hg, type⟩ := hX
  obtain ⟨a, b, hπ⟩ := localBasics.surface K X p ι g hg type
  obtain ⟨weights, one⟩ := localOfWeights K X p ι v hX hv hW
  obtain ⟨smooth, -⟩ | ⟨⟨k, Γ, nodal⟩, -⟩ := WeakMarkings.smoothXorGraphFromWeights_holds p hp _ _ _ g a b hπ weights one
  · obtain ⟨N⟩ := nonempty_localModel hX.isHyperbolic hv ⟨v.adicCompletion K, _, _, .id _, inferInstance,
      inferInstance, curveOfSmooth K X p ι v g hg type hp hv smooth⟩
    exact eventually_multiplier_of_model N hX.cuspGroups
  refine (eventually_multiplier_of_nodal hp hπ nodal).mono fun z hz m u _ hu B => ?_
  let e := localKerEquiv X ι
  obtain ⟨h, hh⟩ := hz m u hu (B.comap e.toMonoidHom e.continuous)
  exact ⟨h ∘ e.symm, hh.1.comp_continuous e.symm.continuous, fun x y => hh.map_mul (e.symm x) (e.symm y)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.CuspExponent
