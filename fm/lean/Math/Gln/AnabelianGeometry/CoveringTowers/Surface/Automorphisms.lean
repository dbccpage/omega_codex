import Gln.AnabelianGeometry.CoveringTowers.Profinite.FinitelyGenerated
import Gln.AnabelianGeometry.CoveringTowers.Surface.OuterStatement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Filter Topology Function Tower.Profinite

variable {Δ : Type} [Group Δ] [TopologicalSpace Δ] {G : ProfiniteGrp.{0}}

namespace ContinuousAut

def of (f : Δ ≃ₜ* Δ) : ContinuousAut Δ := f

def equiv (α : ContinuousAut Δ) : Δ ≃ₜ* Δ := α

@[simp]
theorem of_apply (f : Δ ≃ₜ* Δ) (x : Δ) : of f x = f x := rfl

@[simp]
theorem equiv_apply (α : ContinuousAut Δ) (x : Δ) : α.equiv x = α x := rfl

@[ext]
theorem ext {α β : ContinuousAut Δ} (h : ∀ x, α x = β x) : α = β := DFunLike.ext _ _ h

@[simp]
theorem one_apply (x : Δ) : (1 : ContinuousAut Δ) x = x := rfl

@[simp]
theorem mul_apply (α β : ContinuousAut Δ) (x : Δ) : (α * β) x = α (β x) := rfl

@[simp]
theorem apply_inv_apply (α : ContinuousAut Δ) (x : Δ) : α (α⁻¹ x) = x := α.equiv.apply_symm_apply x

@[simp]
theorem inv_apply_apply (α : ContinuousAut Δ) (x : Δ) : α⁻¹ (α x) = x := α.equiv.symm_apply_apply x

instance instMulDistribMulAction : MulDistribMulAction (ContinuousAut Δ) Δ where
  smul α := α
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one := map_one
  smul_mul := map_mul

@[simp]
theorem smul_def (α : ContinuousAut Δ) (x : Δ) : α • x = α x := rfl

theorem isEmbedding : IsEmbedding fun (α : ContinuousAut Δ) (x : Δ) => α x :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem continuous_iff {A : Type*} [TopologicalSpace A] {α : A → ContinuousAut Δ} :
    Continuous α ↔ ∀ x, Continuous fun a => α a x :=
  isEmbedding.continuous_iff.trans continuous_pi_iff

theorem continuous_eval (x : Δ) : Continuous fun α : ContinuousAut Δ => α x :=
  continuous_iff.1 continuous_id x

instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace Δ] : TotallyDisconnectedSpace (ContinuousAut Δ) :=
  isEmbedding.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace _)

def conjugation {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {N : Subgroup E}
    [N.Normal] (i : Δ ≃ₜ* N) : E →ₜ* ContinuousAut Δ :=
  have h : Continuous fun a : E × N => MulAut.conjNormal a.1 a.2 :=
    Continuous.subtype_mk (by fun_prop : Continuous fun a : E × N => a.1 * a.2 * a.1⁻¹) _
  let c (e : E) : N ≃ₜ* N := ⟨MulAut.conjNormal e, h.comp (.prodMk_right e), h.comp (.prodMk_right e⁻¹)⟩
  ⟨.mk' (fun e => of ((i.trans (c e)).trans i.symm)) fun e e' => ext fun x => by
      change i.symm (MulAut.conjNormal (e * e') (i x)) =
        i.symm (MulAut.conjNormal e (i (i.symm (MulAut.conjNormal e' (i x)))))
      simp,
    continuous_iff.2 fun x => i.symm.continuous.comp (h.comp (.prodMk_left (i x)))⟩

theorem conjugation_eq_iff {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {N : Subgroup E} [N.Normal] {i : Δ ≃ₜ* N} {e : E} {α : ContinuousAut Δ} :
    conjugation i e = α ↔ ∀ x, (i (α x) : E) = e * i x * e⁻¹ :=
  ContinuousAut.ext_iff.trans <| forall_congr' fun _ =>
    i.symm_apply_eq.trans (eq_comm.trans Subtype.ext_iff)

variable [IsTopologicalGroup Δ]

def conj : Δ →ₜ* ContinuousAut Δ :=
  conjugation (N := ⊤) ⟨Subgroup.topEquiv.symm, continuous_id.subtype_mk _, continuous_subtype_val⟩

@[simp]
theorem conj_apply (y x : Δ) : conj y x = y * x * y⁻¹ := rfl

theorem mem_inner {α : ContinuousAut Δ} : α ∈ inner Δ ↔ ∃ y, conj y = α :=
  exists_congr fun y => (ContinuousAut.ext_iff (α := α) (β := conj y)).symm.trans eq_comm

@[simp]
theorem mk_conj (y : Δ) : (conj y : OuterAut Δ) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (mem_inner.2 ⟨y, rfl⟩)

theorem conj_injective (h : Subgroup.center Δ = ⊥) : Injective (conj (Δ := Δ)) :=
  (injective_iff_map_eq_one _).2 fun _ hy => h.le <| Subgroup.mem_center_iff.2 fun x =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hy x)).symm

@[simp]
theorem conjugation_coe {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {N : Subgroup E} [N.Normal] (i : Δ ≃ₜ* N) (y : Δ) : conjugation i (i y) = conj y :=
  conjugation_eq_iff.2 fun x => by simp

variable [CompactSpace Δ] [TotallyDisconnectedSpace Δ] [IsTopologicallyFG Δ]

theorem eventually_forall_mem {s : Set Δ} (hs : s ∈ 𝓝 1) :
    ∀ᶠ x in 𝓝 1, ∀ α : ContinuousAut Δ, α x ∈ s := by
  obtain ⟨N, hN⟩ := exists_openNormal_subset hs
  have : Finite (Δ →ₜ* Δ ⧸ N.toSubgroup) := IsTopologicallyFG.finite_hom
  have h : ∀ᶠ x in 𝓝 1, ∀ f : Δ →ₜ* Δ ⧸ N.toSubgroup, f x = 1 :=
    eventually_all.2 fun f => by simpa using (map_continuous f).tendsto 1
  exact h.mono fun x hx α =>
    hN ((QuotientGroup.eq_one_iff _).1 (hx ((quotientMap _).comp (α.equiv : Δ →ₜ* Δ))))

theorem tendsto_apply {A : Type*} {l : Filter A} {α : A → ContinuousAut Δ} {x x' : A → Δ} {x₀ y : Δ}
    (hx : Tendsto x l (𝓝 x₀)) (hx' : Tendsto x' l (𝓝 x₀)) (h : Tendsto (fun a => α a (x a)) l (𝓝 y)) :
    Tendsto (fun a => α a (x' a)) l (𝓝 y) := by
  have h₁ : Tendsto (fun a => (x a)⁻¹ * x' a) l (𝓝 1) := by simpa using hx.inv.mul hx'
  have h₂ : Tendsto (fun a => α a ((x a)⁻¹ * x' a)) l (𝓝 1) := fun s hs =>
    (h₁.eventually (eventually_forall_mem hs)).mono fun a ha => ha _
  simpa using h.mul h₂

instance instContinuousSMul : ContinuousSMul (ContinuousAut Δ) Δ :=
  ⟨continuous_iff_continuousAt.2 fun a => tendsto_apply (α := Prod.fst) tendsto_const_nhds
    (continuous_snd.tendsto a) ((continuous_eval a.2).fst'.tendsto a)⟩

instance instIsTopologicalGroup : IsTopologicalGroup (ContinuousAut Δ) where
  continuous_mul := continuous_iff.2 fun x => continuous_fst.smul (continuous_eval x).snd'
  continuous_inv := continuous_iff.2 fun x => continuous_iff_continuousAt.2 fun α =>
    tendsto_apply (α := Inv.inv) (x' := fun _ => x) ((continuous_eval (α⁻¹ x)).tendsto α) (by simp)
      (by simp)

instance instCompactSpace : CompactSpace (ContinuousAut Δ) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun l _ => ?_⟩
  have lim (x : ContinuousAut Δ → Δ) : ∃ y, Tendsto x l (𝓝 y) := ⟨_, (l.map x).le_nhds_lim⟩
  choose f hf using fun x => lim fun α => α x
  let φ : Δ →* Δ := .mk' f fun x y => tendsto_nhds_unique (hf _) (by simpa using (hf x).mul (hf y))
  have hφ : Continuous φ := by
    refine continuous_of_tendsto_nhds_one φ ((closed_nhds_basis 1).tendsto_right_iff.2 fun s hs => ?_)
    exact (eventually_forall_mem hs.1).mono fun x hx => hs.2.mem_of_tendsto (hf x) (.of_forall hx)
  have hs : Surjective φ := fun y => (lim fun α => α⁻¹ y).imp fun x hx =>
    tendsto_nhds_unique (tendsto_apply (α := id) tendsto_const_nhds hx (hf x)) (by simp)
  exact ⟨of (equivOfBijective ⟨φ, hφ⟩ ⟨IsTopologicallyFG.injective_of_surjective _ hs, hs⟩), trivial,
    (isEmbedding.tendsto_nhds_iff (f := id)).2 (tendsto_pi_nhds.2 hf)⟩

instance isClosed_inner : IsClosed (inner Δ : Set (ContinuousAut Δ)) := by
  rw [show (inner Δ : Set (ContinuousAut Δ)) = Set.range conj from Set.ext fun _ => mem_inner]
  exact (isCompact_range (map_continuous _)).isClosed

end ContinuousAut

namespace Extension

open ContinuousAut

variable {X X' : Extension Δ G} {ω ω' : G →ₜ* OuterAut Δ}

theorem induces_iff : X.Induces ω ↔ ∃ i : Δ ≃ₜ* X.kernel, ∀ e, ω (X.proj e) = conjugation i e := by
  simp [Induces, ← conjugation_eq_iff]

theorem Induces.induces_iff (h : X.Induces ω) : X.Induces ω' ↔ ∃ a, ∀ γ, ω' γ = a * ω γ * a⁻¹ := by
  obtain ⟨i, hi⟩ := Extension.induces_iff.1 h
  have key (α : ContinuousAut Δ) (e) :
      conjugation (α⁻¹.equiv.trans i) e = α * conjugation i e * α⁻¹ :=
    conjugation_eq_iff.2 fun x => by simpa using (conjugation_eq_iff (i := i) (e := e)).1 rfl (α⁻¹ x)
  have hs : Surjective fun α : ContinuousAut Δ => α⁻¹.equiv.trans i := fun i' =>
    ⟨(of (i'.trans i.symm))⁻¹, ContinuousMulEquiv.ext fun x => by simp⟩
  rw [Extension.induces_iff, hs.exists, QuotientGroup.mk_surjective.exists]
  simp only [X.proj_surjective.forall, key, hi, QuotientGroup.mk_mul, QuotientGroup.mk_inv]

theorem Induces.of_isomorphic (h : X.Induces ω) (hX : X.Isomorphic X') : X'.Induces ω := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨f, hf⟩ := hX
  let f₀ : X.kernel ≃ₜ* X'.kernel :=
    .mk' (f.toHomeomorph.subtype fun e => (hf e).symm.congr_left) fun x y =>
      Subtype.ext (map_mul f x.1 y.1)
  refine ⟨i.trans f₀, f.surjective.forall.2 fun e => (hi e).imp fun α hα =>
    ⟨(congrArg ω (hf e)).trans hα.1, fun x => ?_⟩⟩
  change f (i (α x)) = f e * f (i x) * (f e)⁻¹
  simp [hα.2]

variable [IsTopologicalGroup Δ]

theorem exists_induces (X : Extension Δ G) : ∃ ω, X.Induces ω := by
  have i : Δ ≃ₜ* X.kernel := X.nonempty_equiv.some.symm
  refine ⟨descend X.proj X.proj_surjective ((quotientMap _).comp (conjugation i)) fun e he => ?_,
    induces_iff.2 ⟨i, fun e => descend_apply ..⟩⟩
  obtain ⟨y, rfl⟩ : ∃ y, (i y : X.group) = e := ⟨i.symm ⟨e, he⟩, by simp⟩
  change (conjugation i (i y) : OuterAut Δ) = 1
  simp

variable [CompactSpace Δ] [TotallyDisconnectedSpace Δ] [IsTopologicallyFG Δ]

variable (ω) in
def outerPullback : Subgroup (ContinuousAut Δ × G) :=
  (ω.toMonoidHom.comp (.snd _ _)).eqLocus ((QuotientGroup.mk' _).comp (.fst _ _))

instance instCompactSpaceSubtypeProdContinuousAutCarrierToTopTotallyDisconnectedSpaceToProfiniteMemSubgroupOuterPullback : CompactSpace (outerPullback ω) :=
  compactSpace_of_isClosed (isClosed_eq (map_continuous ω).snd' QuotientGroup.continuous_mk.fst')

theorem exists_induces_of_action (hΔ : Subgroup.center Δ = ⊥) (ω : G →ₜ* OuterAut Δ) :
    ∃ X : Extension Δ G, X.Induces ω := by
  let π : outerPullback ω →ₜ* G := (ContinuousMonoidHom.snd _ _).comp (subtypeMap _)
  let j : Δ →ₜ* π.toMonoidHom.ker :=
    ⟨.mk' (fun y => ⟨⟨(conj y, 1), (map_one ω).trans (mk_conj y).symm⟩, rfl⟩) fun x y =>
        Subtype.ext (Subtype.ext (Prod.ext (map_mul conj x y) (one_mul 1).symm)),
      (((map_continuous conj).prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  have hj : Bijective j := by
    refine ⟨fun x y h => conj_injective hΔ (congrArg (·.1.1.1) h), ?_⟩
    rintro ⟨⟨⟨α, γ⟩, h : ω γ = α⟩, rfl : γ = 1⟩
    obtain ⟨y, rfl⟩ := mem_inner.1 ((QuotientGroup.eq_one_iff α).1 (h.symm.trans (map_one ω)))
    exact ⟨y, rfl⟩
  have hπ : Surjective π := fun γ => ⟨⟨((ω γ).out, γ), (ω γ).out_eq'.symm⟩, rfl⟩
  refine ⟨⟨.of (outerPullback ω), π, hπ, ⟨(equivOfBijective j hj).symm⟩⟩, equivOfBijective j hj,
    fun ⟨(α, γ), h⟩ => ⟨α, h, fun x => Subtype.ext ?_⟩⟩
  change (conj (α x), 1) = (α * conj x * α⁻¹, γ * 1 * γ⁻¹)
  ext <;> simp

theorem Induces.exists_equiv (hΔ : Subgroup.center Δ = ⊥) (h : X.Induces ω) :
    ∃ f : X.group ≃ₜ* outerPullback ω, ∀ e, (f e).1.2 = X.proj e := by
  obtain ⟨i, hi⟩ := Extension.induces_iff.1 h
  let f : X.group →ₜ* outerPullback ω :=
    ⟨((conjugation i).prod X.proj).toMonoidHom.codRestrict _ hi,
      (map_continuous ((conjugation i).prod X.proj)).subtype_mk _⟩
  refine ⟨equivOfBijective f ⟨(injective_iff_map_eq_one _).2 fun e he => ?_, ?_⟩, fun _ => rfl⟩
  · have hk : X.proj e = 1 := congrArg (·.1.2) he
    obtain ⟨y, rfl⟩ : ∃ y, (i y : X.group) = e := ⟨i.symm ⟨e, hk⟩, by simp⟩
    have hy : conj y = 1 := (conjugation_coe i y).symm.trans (congrArg (·.1.1) he)
    simp [(map_eq_one_iff _ (conj_injective hΔ)).1 hy]
  · rintro ⟨⟨α, γ⟩, h : ω γ = α⟩
    obtain ⟨e, rfl⟩ := X.proj_surjective γ
    obtain ⟨y, hy⟩ := mem_inner.1 (QuotientGroup.eq.1 ((hi e).symm.trans h))
    refine ⟨e * i y, Subtype.ext (show (conjugation i (e * i y), X.proj (e * i y)) = _ from ?_)⟩
    simp [hy, show X.proj (i y) = 1 from (i y).2]

end Extension

theorem extensionsAreOuterActions [IsTopologicalGroup Δ] [CompactSpace Δ] [TotallyDisconnectedSpace Δ]
    [IsTopologicallyFG Δ] (hΔ : Subgroup.center Δ = ⊥) : ExtensionsAreOuterActions Δ G where
  exists_action := Extension.exists_induces
  exists_extension := Extension.exists_induces_of_action hΔ
  isomorphic_iff X X' ω ω' h h' := by
    refine ⟨fun hX => (h.of_isomorphic hX).induces_iff.1 h', fun hω => ?_⟩
    obtain ⟨f, hf⟩ := (h.induces_iff.2 hω).exists_equiv hΔ
    obtain ⟨f', hf'⟩ := h'.exists_equiv hΔ
    exact ⟨f.trans f'.symm, fun e => by simp [← hf, ← hf']⟩

end MainClauses.AnabelianReciprocity.Tower
