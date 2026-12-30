import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR TopologicalSpace Multiplicative
open scoped Pointwise Classical
theorem exists_finiteIndex_in_zero_set_of_finite_cover {Γ R ι : Type} [Group Γ] [CommRing R] [IsNoetherianRing R] [Finite ι] {Φ : Set (Γ → R)} {M : Submodule R (Γ → R)} (fg : M.FG) (le : Φ ⊆ M) (st : ∀ f ∈ Φ, ∀ g, (fun k => f (g * k)) ∈ Φ)
    (I : ι → Set (Γ → R)) (sub : ∀ s, I s ⊆ Φ) (cv : ∀ k, ∃ s, ∀ f ∈ I s, f k = 0) : ∃ (s : ι) (N : Subgroup Γ), N.index ≠ 0 ∧ ∀ k ∈ N, ∀ f ∈ I s, f k = 0 := by
  let _ : TopologicalSpace Γ := generateFrom ((fun f => {k | f k ≠ 0}) '' Φ)
  have op f (m : f ∈ Φ) : IsOpen {k | f k ≠ 0} := isOpen_generateFrom_of_mem ⟨f, m, rfl⟩
  have : NoetherianSpace Γ := noetherianSpace_iff_isCompact.2 fun s => isCompact_generateFrom rfl fun P l c => by
    obtain ⟨Ψ, a, rfl⟩ := Set.subset_image_iff.1 l
    obtain ⟨T, b, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Ψ).1 (fg.of_le (Submodule.span_le.2 (a.trans le)))
    refine ⟨_, Set.image_mono b, T.finite_toSet.image _, fun k m => by_contra fun n => ?_⟩
    obtain ⟨_, ⟨f, u, rfl⟩, w⟩ := c m
    exact w ((e.le.trans (Submodule.span_le.2 fun g q => by_contra fun o => n ⟨_, ⟨g, q, rfl⟩, o⟩) : _ ≤ LinearMap.ker (LinearMap.proj k)) (Submodule.subset_span u))
  have : ContinuousConstSMul Γ Γ := ⟨fun g => continuous_generateFrom_iff.2 (by rintro _ ⟨f, m, rfl⟩; exact op _ (st f m g))⟩
  obtain ⟨_, m, h⟩ := isIrreducible_iff_sUnion_isClosed.1 (isIrreducible_irreducibleComponent (x := (1 : Γ))) (Set.finite_range fun s => ⋂ f ∈ I s, {k | f k ≠ 0}ᶜ).toFinset (fun z m => by
    obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
    exact isClosed_biInter fun f m => (op f (sub s m)).isClosed_compl) fun k _ => let ⟨s, h⟩ := cv k; ⟨_, (Set.Finite.mem_toFinset _).2 ⟨s, rfl⟩, by simpa using h⟩
  obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
  refine ⟨s, MulAction.stabilizer Γ (irreducibleComponent (1 : Γ)), ?_, fun k m => by simpa using h (m.le ⟨1, mem_irreducibleComponent, mul_one k⟩)⟩
  rw [MulAction.index_stabilizer]
  refine Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (NoetherianSpace.finite_irreducibleComponents.subset ?_)
  rintro _ ⟨g, rfl⟩
  have := preimage_mem_irreducibleComponents (irreducibleComponent_mem_irreducibleComponents (1 : Γ)) (Homeomorph.smul g⁻¹).isOpenEmbedding ⟨1, mem_irreducibleComponent, g, inv_mul_cancel g⟩
  exact (Set.preimage_smul_inv g (irreducibleComponent (1 : Γ))).subst this
theorem fs_core {p : ℕ} [Fact p.Prime] {V Γ J : Type} [Group V] [TopologicalSpace V] [Group Γ] [Fintype J] {x : J → V} (dn : ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ j, x j ∈ D) → ∀ y, y ∈ D)
    (a : Γ → V →* V) (c : ∀ k, Continuous (a k)) (mu : ∀ g k y, a (g * k) y = a g (a k y)) {B : Set V} (sa : IsCutOutByPadicHoms p B) :
    ∃ N : Subgroup Γ, N.index ≠ 0 ∧ ∀ S : Finset V, (∀ y ∈ S, ¬ ∀ k ∈ N, a k y ∈ B) → ∃ k ∈ N, ∀ y ∈ S, a k y ∉ B := by
  let H := {l : V →* Multiplicative ℤ_[p] // Continuous l}
  let ev : V →* Multiplicative (H → ℤ_[p]) := .mk' (fun y => ofAdd fun l => (l.1 y).toAdd) fun y z => congrArg ofAdd (funext fun l => congrArg toAdd (map_mul l.1 y z))
  let T := Submodule.span ℤ_[p] (Set.range fun j => (ev (x j)).toAdd)
  have fg : T.FG := Submodule.fg_span (Set.finite_range _)
  have mT y : (ev y).toAdd ∈ T := dn (T.toAddSubgroup.toSubgroup.comap ev) ((Submodule.isCompact_of_fg fg).isClosed.preimage (f := fun y => (ev y).toAdd) (continuous_pi fun l => l.2)) (fun j => Submodule.subset_span ⟨j, rfl⟩) y
  have := isNoetherian_of_fg_of_noetherian _ fg
  let A (N : Subgroup Γ) : Submodule ℤ_[p] T := ⨅ k ∈ N, ⨅ l : H, ⨅ _ : ∀ b ∈ B, l.1 b = 1, LinearMap.ker ((LinearMap.proj (⟨l.1.comp (a k), l.2.comp (c k)⟩ : H)).comp T.subtype)
  have mA N y : ⟨_, mT y⟩ ∈ A N ↔ ∀ k ∈ N, a k y ∈ B := by
    simp only [A, Submodule.mem_iInf]
    exact forall₂_congr fun k _ => ⟨fun h => by_contra fun n => let ⟨l, u, v, w⟩ := sa _ n; v (h ⟨l, u⟩ w), fun h l w => w _ h⟩
  obtain ⟨_, ⟨N, n, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 this (A '' {N | N.index ≠ 0}) ⟨_, ⊤, by simp, rfl⟩
  refine ⟨N, n, fun S h => by_contra fun o => ?_⟩
  choose w hw using fun y => (Submodule.mem_span_range_iff_exists_fun _).1 (mT y)
  obtain ⟨s, N', n', q⟩ := exists_finiteIndex_in_zero_set_of_finite_cover (Γ := N) (Φ := {f | ∃ (l : H) (y : S), f = fun k => (l.1 (a k.1 y)).toAdd}) (Submodule.fg_span (Set.finite_range fun (z : S × J) (k : N) => w (a k z.1) z.2)) (by
    rintro _ ⟨l, y, rfl⟩
    refine Set.mem_of_eq_of_mem (y := ∑ j, (l.1 (x j)).toAdd • fun k : N => w (a k y) j) (funext fun k => ?_) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(y, j), rfl⟩))
    have := congrFun (hw (a k y)) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this.symm.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _)) (by
    rintro _ ⟨l, y, rfl⟩ g
    exact ⟨⟨l.1.comp (a g), l.2.comp (c g)⟩, y, funext fun k => congrArg (fun z => (l.1 z).toAdd) (mu _ _ _)⟩)
    (fun y : S => {f | ∃ l : H, (∀ b ∈ B, l.1 b = 1) ∧ f = fun k => (l.1 (a k.1 y)).toAdd}) (fun y _ ⟨l, _, e⟩ => ⟨l, y, e⟩) fun k => by
      obtain ⟨y, m, b⟩ : ∃ y ∈ S, a k y ∈ B := by simpa using fun u => o ⟨k, k.2, u⟩
      exact ⟨⟨y, m⟩, by rintro _ ⟨l, u, rfl⟩; exact u _ b⟩
  have le : A N ≤ A (N'.map N.subtype) := biInf_mono (Subgroup.map_subtype_le N')
  refine h s s.2 ((mA N s).1 ((le.eq_of_not_lt (mx _ ⟨_, (Subgroup.index_map_subtype N').trans_ne (mul_ne_zero n' n), rfl⟩)).ge ((mA _ s).2 ?_)))
  rintro _ ⟨k, m, rfl⟩
  exact by_contra fun n => let ⟨l, u, v, w⟩ := sa _ n; v (q k m _ ⟨⟨l, u⟩, w, rfl⟩)
theorem fs_holds : StableFlatsSuffice := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 P _ pc U i o iv H B sa ζ z
  obtain ⟨_, x, _, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.isOpenMap_subtype_val _ (z {1})) ⟨1, map_one ζ, rfl⟩
  let K : Subgroup P := ⟨⟨⟨{k | ∀ y, (k.1 y : Q ⧸ N.toSubgroup) = y}, fun u v y => (u _).trans (v y)⟩, fun _ => rfl⟩, fun {k} u y => (u _).symm.trans (congrArg _ (k.1.apply_symm_apply y))⟩
  have : Finite (P ⧸ K) := Finite.of_injective (fun q j => (q.out⁻¹.1 (Sum.elim a b j) : Q ⧸ N.toSubgroup)) fun q r e => by
    have := QuotientGroup.discreteTopology N.isOpen
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]
    exact fun y => (SurfaceGroupOuterActions.M.mk_dense h2 h3 (((QuotientGroup.mk' _).comp q.out⁻¹.1.toMonoidHom).eqLocus ((QuotientGroup.mk' _).comp r.out⁻¹.1.toMonoidHom))
      (isClosed_eq (QuotientGroup.continuous_mk.comp (pc _ q.out⁻¹.2)) (QuotientGroup.continuous_mk.comp (pc _ r.out⁻¹.2))) (congrFun e) (r.out.1 y)).trans (congrArg _ (r.out.1.symm_apply_apply y))
  have k1 (k : K) y : ∃ n : U, ζ n = 1 ∧ k.1.1 y = y * n := let ⟨n, v, w⟩ := hN (QuotientGroup.eq.1 (k.2 y).symm); ⟨n, v, by rw [w, mul_inv_cancel_left]⟩
  have k2 (k : K) y : k.1.1 y ∈ U ↔ y ∈ U := let ⟨n, _, w⟩ := k1 k y; w ▸ mul_mem_cancel_right n.2
  let α (k : K) : U →* U := (k.1.1.toMonoidHom.comp U.subtype).codRestrict U fun y => (k2 k y).2 y.2
  have ac k : Continuous (α k) := ((pc _ k.1.2).comp continuous_subtype_val).subtype_mk _
  have k3 k y : ζ (α k y) = ζ y := let ⟨n, v, w⟩ := k1 k y; by rw [show α k y = y * n from Subtype.ext w, map_mul, v, mul_one]
  obtain ⟨M, m, hM⟩ := fs_core (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv h2 u)) α ac (fun _ _ _ => rfl) sa
  obtain ⟨c, S, s, hc⟩ := H {y | ∀ k ∈ M, α k y ∈ B} ζ z ((M.map K.subtype).map P.subtype) (Subgroup.map_subtype_le _) (fun y n => by
    obtain ⟨k, v, w⟩ : ∃ k ∈ M, α k y ∉ B := by simpa using n
    obtain ⟨l, l1, l2, l3⟩ := sa _ w
    exact ⟨l.comp (α k), l1.comp (ac k), l2, fun b t => l3 _ (t k v)⟩) (by
    rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective P.subtype_injective, Subgroup.index_map_subtype]
    exact mul_ne_zero m K.index_ne_zero_of_finite) (by
    rintro _ ⟨_, ⟨k, v, rfl⟩, rfl⟩ b t
    exact ⟨α k b, fun k' v' => t (k' * k) (mul_mem v' v), rfl⟩)
  obtain ⟨k, v, w⟩ := hM S s
  refine ⟨c, S.image (α k), Finset.forall_mem_image.2 w, fun ψ l e n => ?_⟩
  have l' : ψ.comp (α k) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := ψ) (f := α k) l (ac k)
  exact (iv _ k.1.2 (k2 k) _ l' ψ fun y y' r => congrArg ψ (Subtype.ext r)).trans (hc _ l' (fun b t => (e _ (t k v)).trans (k3 k b)) fun y t => n _ (Finset.mem_image_of_mem _ t))
end ProPGrothendieck.VirtuallySolubleAction
