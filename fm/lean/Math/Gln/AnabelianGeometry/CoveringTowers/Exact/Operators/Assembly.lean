import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.FixedSpace
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Johnson
import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Steps
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Multipliers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Characters Filter Topology

def finiteClosure {k H : Type} [Field k] [AddCommGroup H] [Module k H] (R : Subalgebra k (Module.End k H)) :
    Subalgebra k (Module.End k H) where
  carrier := {f | ∀ S : Finset H, f ∈ agreeingOn R S}
  algebraMap_mem' c _ := ⟨_, R.algebraMap_mem c, fun _ _ => rfl⟩
  add_mem' h h' S := add_mem (h S) (h' S)
  mul_mem' {f f'} h h' S := by
    classical
    obtain ⟨a, ha, e⟩ := h (S.image f')
    obtain ⟨a', ha', e'⟩ := h' S
    exact ⟨a * a', mul_mem ha ha', fun t ht =>
      (congrArg a (e' t ht)).trans (e _ (Finset.mem_image_of_mem _ ht))⟩

theorem agreeingOn_finiteClosure_le {k H : Type} [Field k] [AddCommGroup H] [Module k H]
    (R : Subalgebra k (Module.End k H)) {S : Set H} (hS : S.Finite) :
    agreeingOn (finiteClosure R) S ≤ agreeingOn R S := fun _ ⟨_, ha, e⟩ =>
  have ⟨b, hb, e'⟩ := ha hS.toFinset
  ⟨b, hb, fun t ht => (e' t (by simpa)).trans (e t ht)⟩

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

instance instUniqueProdsLayerCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupSurfaceGroupKernel : UniqueProds (Layer Φ.kernel) :=
  have : UniqueSums ℤ_[p] :=
    .of_injective_addHom (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toAddHom Subtype.val_injective
      inferInstance
  (isBasis_generator Φ).equiv.toMulEquiv.uniqueProds_iff.2 inferInstance

theorem exists_layerAction_mem (hg : 0 < g) (V : Set (Layer Φ.kernel)) (hV : V ∈ 𝓝 1) :
    ∃ u ≠ 1, ∀ e, layerAction Φ e u ∈ V := by
  have := IsFree.isMulTorsionFree p (Layer Φ.kernel)
  obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) hV).exists
  exact ⟨_, mt (pow_eq_one_iff_left (NeZero.ne (p ^ n))).1 ((isBasis_generator Φ).ne_one (.inl ⟨0, hg⟩)),
    fun e => by simpa using hn _⟩

theorem finite_invariants (U : OpenSubgroup (Layer Φ.kernel)) : Finite (invariants (translation Φ) U) := by
  let V := U.comap (Layer.mk Φ.kernel).toMonoidHom (Layer.mk _).continuous
  have := finite_fixedSpace (p := p) (L := V.toSubgroup.map Φ.kernel.subtype)
    (fun x hx => ⟨⟨x, derived_kernel_le Φ 1 hx⟩,
      show Layer.mk _ _ ∈ U by rw [Layer.mk_eq_one_iff.2 hx]; exact one_mem U, rfl⟩)
    ⟨Subgroup.map_subtype_le _, by
      rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Φ.kernel.subtype_injective]
      exact V.isOpen⟩
  refine Set.Finite.subset this fun t ht => mem_fixedSpace.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact translation_mk Φ x ▸ ht _ hx

variable (Φ) in
structure DeepClass where
  depth : Finset (DualModule Φ)
  level : Subgroup Φ.group
  val : DualModule Φ
  isDeep : IsDeep Φ depth level val

namespace DeepClass

variable (i : DeepClass Φ)

def stabilizer : OpenSubgroup (Layer Φ.kernel) :=
  ⟨(i.level.subgroupOf Φ.kernel).map (Layer.mk _).toMonoidHom,
    (Layer.isOpenQuotientMap_mk Φ.kernel).isOpenMap _ i.isDeep.isOpenIn.isOpen⟩

theorem invariants_stabilizer : invariants (translationHom Φ) i.stabilizer = fixedSpace Φ i.level := by
  refine le_antisymm (fun t ht => mem_fixedSpace.2 fun x hx => ?_) ?_
  · simpa using ht (Layer.mk _ ⟨x, i.isDeep.isOpenIn.le hx⟩) ⟨_, hx, rfl⟩
  · rintro t ht _ ⟨x, hx, rfl⟩
    exact (LinearMap.congr_fun (translation_mk Φ x) t).trans (mem_fixedSpace.1 ht x hx)

theorem asAlgebraHom_eq_zero {s : DualModule Φ} (hs : s ∈ i.depth) (a : MonoidAlgebra (ZMod p) (Layer Φ.kernel))
    (ha : (translationHom Φ).asAlgebraHom a i.val = 0) : (translationHom Φ).asAlgebraHom a s = 0 :=
  i.isDeep.annihilator _ (Finsupp.mem_span_range_iff_exists_finsupp.2
    ⟨a.coeff, (MonoidAlgebra.lift_apply (translationHom Φ) a).symm⟩) ha s hs

theorem mem_stabilizer {x : Layer Φ.kernel} (hx : translation Φ x i.val - i.val ∈ i.depth) :
    x ∈ i.stabilizer := by
  obtain ⟨x, rfl⟩ := Layer.mk_surjective _ x
  exact ⟨x, i.isDeep.stabilizer x x.2 (Submodule.subset_span (by simpa using hx)), rfl⟩

end DeepClass

theorem exists_bilinear_mem (h : SpanStep Φ) {W : Subgroup Φ.group} [W.Normal]
    (hW : IsOpenIn W (derived Φ.kernel 1)) : ∃ φ : Layer Φ.kernel × Layer Φ.kernel →₀ ZMod p, φ ≠ 0 ∧
      ∀ (R : Subalgebra (ZMod p) (Module.End (ZMod p) (DualModule Φ))) (η : DualModule Φ) d,
        johnsonOperators Φ (magnusKernel Φ W) η ⊆ R → (∀ x, Commute (translation Φ x) d) →
        (∀ x, translation Φ x * d ∈ finiteClosure R) →
        ∀ e (B : DualModule Φ →ₗ[ZMod p] Module.End (ZMod p) (DualModule Φ)),
          (∀ x s t, B (translation Φ x s) (translation Φ x t) = translation Φ x (B s t)) →
          d * (φ.sum fun x a => a • (B (translation Φ (layerAction Φ e x.1) η) *
            translation Φ (layerAction Φ e x.2))) * d ∈ finiteClosure R := by
  classical
  obtain ⟨φ, hφ, h⟩ := (h W hW).2
  refine ⟨φ, hφ, fun R η d hR hd hdR e B hB S => agreeingOn_finiteClosure_le R S.finite_toSet ?_⟩
  obtain ⟨B', hB', hS⟩ := h ((B.compl₁₂ (act e) (act e)).compr₂ (act e⁻¹))
    (fun x s t => by simp [act_translation, hB]) (insert (act e⁻¹ η) (S.image fun t => act e⁻¹ (d t)))
  refine ⟨d * act e * B' (act e⁻¹ η) * act e⁻¹ * d, ?_, fun t ht => ?_⟩
  · clear hS
    induction hB' using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simpa only [LinearMap.add_apply, mul_add, add_mul] using add_mem h₁ h₂
    | smul a _ _ h₁ =>
      simpa only [LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc] using Subalgebra.smul_mem _ h₁ a
    | mem _ hB' =>
      obtain ⟨c, hc, x, y, rfl⟩ := hB'
      have hc' := Subgroup.Normal.conj_mem inferInstance c hc e
      have hj : johnson (e * c * e⁻¹) η ∈ finiteClosure R := fun _ => ⟨_, hR ⟨_, hc', rfl⟩, fun _ _ => rfl⟩
      convert mul_mem (mul_mem (hdR (layerAction Φ e x)) hj) (hdR (layerAction Φ e (x⁻¹ * y))) using 1
      rw [(hd (layerAction Φ e x)).eq]
      refine LinearMap.ext fun t => ?_
      simp [← johnson_conj (magnusKernel_mono hW.le hc), ← johnson_translation (magnusKernel_mono hW.le hc'),
        act_translation, translation_translation]
  · simp only [Module.End.mul_apply]
    rw [hS _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))]
    simp [map_finsuppSum, act_translation]

theorem isDeepFamily (h : SpanStep Φ) {W : Subgroup Φ.group} [W.Normal] (hW : IsOpenIn W (derived Φ.kernel 1))
    {J : Set (Module.End (ZMod p) (DualModule Φ))} {S₀ : Finset (DualModule Φ)}
    (hJ : ∀ f, (∀ x, Commute f (translation Φ x)) → (∀ t ∈ S₀, f t = 0) →
      f ∈ finiteClosure (Algebra.adjoin (ZMod p) J)) :
    IsDeepFamily (translationHom Φ) (fun e => (layerAction Φ e).toMonoidHom) (atTop.comap DeepClass.depth)
      (fun i => finiteClosure (Algebra.adjoin (ZMod p) (J ∪ johnsonOperators Φ (magnusKernel Φ W) i.val)))
      DeepClass.stabilizer DeepClass.val := by
  have hS (s) : ∀ᶠ i : DeepClass Φ in atTop.comap DeepClass.depth, s ∈ i.depth :=
    ((eventually_ge_atTop {s}).mono fun _ => Finset.singleton_subset_iff.1).comap _
  have hd (u x) : Commute (translation Φ x) (translation Φ u - 1) :=
    (translation_commute Φ x u).sub_right (.one_right _)
  have hlin : ∀ᶠ u in 𝓝 1, ∀ J' f, (∀ x, Commute f (translation Φ x)) →
      f * (translation Φ u - 1) ∈ finiteClosure (Algebra.adjoin (ZMod p) (J ∪ J')) := by
    filter_upwards [S₀.eventually_all.2 fun t _ => eventually_translation_eq Φ t] with u hu J' f hf S
    obtain ⟨a, ha, e⟩ := hJ _ (fun x => (hf x).mul_left (hd u x).symm) (fun t ht => by simp [hu t ht]) S
    exact ⟨a, Algebra.adjoin_mono Set.subset_union_left ha, e⟩
  obtain ⟨φ, hφ, hB⟩ := exists_bilinear_mem h hW
  exact
    { mem_invariants i := i.invariants_stabilizer ▸ i.isDeep.mem_fixedSpace
      annihilator s := (hS s).mono fun i => i.asAlgebraHom_eq_zero
      stabilizer s := (hS s).mono fun i hi x hx => i.mem_stabilizer (by rwa [← hx] at hi)
      linear := hlin.mono fun u hu i f hf => hu _ f fun x => LinearMap.ext (hf x)
      bilinear := ⟨φ, hφ, hlin.mono fun u hu i => hB _ i.val _
        (Set.subset_union_right.trans Algebra.subset_adjoin) (hd u)
        fun x => hu _ _ (translation_commute Φ x)⟩ }

theorem operatorsStep_of_isAlmostCofree (hS : SpanStep Φ) (hT : TranslationStep Φ)
    (h : IsAlmostCofree (translationHom Φ) fun e => (layerAction Φ e).toMonoidHom) : OperatorsStep Φ := by
  intro W _ hW
  filter_upwards [hT W hW] with s hs O W₁ _ hW₁
  obtain ⟨S₀, hS₀⟩ := (hs O).1
  obtain ⟨b, U, hb⟩ := exists_eventually_mem_agreeingOn h (isDeepFamily hS hW₁ hS₀)
  obtain ⟨S, hb⟩ := (eventually_comap.1 hb).exists
  refine ⟨b, Set.Finite.toFinset (s := invariants (translationHom Φ) U) (h.finite U), S, fun L η hη => ?_⟩
  have := hb ⟨S, L, η, hη⟩ rfl
  rw [DeepClass.invariants_stabilizer] at this
  obtain ⟨A, hA, hdim, hf⟩ := this
  exact ⟨A, hA, hdim, fun f h₀ hfA => agreeingOn_finiteClosure_le _ (S := (fixedSpace Φ L : Set (DualModule Φ)))
    (finite_fixedSpace hη.derived_le hη.isOpenIn)
    (hf f (fun t ht => h₀ t ((Set.Finite.mem_toFinset _).2 ht)) hfA)⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
