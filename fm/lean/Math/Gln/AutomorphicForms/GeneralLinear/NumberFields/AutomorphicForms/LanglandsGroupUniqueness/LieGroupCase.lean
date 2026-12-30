import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.NormaliserCosets

open Filter Topology Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP CosetP
namespace LieP
section
variable {P A B : Type} [Group P] [TopologicalSpace P] [CompactSpace P] [Group A] [TopologicalSpace A] [T2Space A] [Group B] [TopologicalSpace B]
theorem factor (p : P →ₜ* A) (p' : P →ₜ* B) (s : Surjective p) (k : componentMapKernel p ≤ componentMapKernel p') : ∃ e : A →ₜ* B, ∀ x, e (p x) = p' x := by
  have c : ∀ x, p.toMonoidHom.liftOfSurjective s ⟨p'.toMonoidHom, k⟩ (p x) = p' x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have q : IsQuotientMap p := (map_continuous p).isClosedMap.isQuotientMap (map_continuous p) s
  exact ⟨⟨_, q.continuous_iff.2 ((map_continuous p').congr fun x => (c x).symm)⟩, c⟩
theorem goursat [T2Space B] (p : P →ₜ* A) (p' : P →ₜ* B) (s : Surjective p) (s' : Surjective p') (k : ∀ x, p x = 1 ↔ p' x = 1) :
    ∃ e : A ≃ₜ* B, ∀ x, e (p x) = p' x := by
  obtain ⟨e, he⟩ := factor p p' s fun x => (k x).1
  obtain ⟨e', he'⟩ := factor p' p s' fun x => (k x).2
  exact ⟨⟨⟨⟨e, e', s.forall.2 fun x => by rw [he, he'], s'.forall.2 fun x => by rw [he', he]⟩, map_mul e⟩, map_continuous e, map_continuous e'⟩, he⟩
end

variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} {Φ : Subgroup (G × G')}
theorem graph_of (hS : Strong γ γ' S) (c : IsClosed (Φ : Set (G × G'))) (i : Inside Φ S) (m : ∀ p ∈ Φ, p.1 ∈ componentMapKernel γ)
    (s : ∀ x ∈ componentMapKernel γ, ∃ x', (x, x') ∈ Φ) (s' : ∀ x' ∈ componentMapKernel γ', ∃ x, (x, x') ∈ Φ) : Graph γ γ' S Φ := by
  have m' : ∀ p ∈ Φ, p.2 ∈ componentMapKernel γ' := fun p hp => (hS.2.2.1.same _ _ (i p hp)).symm.trans (m p hp)
  have := isCompact_iff_compactSpace.1 c.isCompact
  have : CompactSpace Φ := this
  let a : Φ →ₜ* componentMapKernel γ := ⟨⟨⟨fun x => ⟨x.1.1, m _ x.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  let a' : Φ →ₜ* componentMapKernel γ' := ⟨⟨⟨fun x => ⟨x.1.2, m' _ x.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  have sa : Surjective a := fun x => let ⟨_, h⟩ := s x.1 x.2; ⟨⟨_, h⟩, rfl⟩
  obtain ⟨φ, e⟩ := goursat a a' sa (fun x => let ⟨_, h⟩ := s' x.1 x.2; ⟨⟨_, h⟩, rfl⟩) fun x =>
    ⟨fun h => Subtype.ext (eq_one hS.2.2.2 (show S 1 x.1.2 from (show x.1.1 = 1 from congrArg Subtype.val h) ▸ i _ x.2)),
     fun h => Subtype.ext (eq_one hS.2.2.1 (show S x.1.1 1 from (show x.1.2 = 1 from congrArg Subtype.val h) ▸ i _ x.2))⟩
  refine ⟨i, φ, fun p => ⟨fun hp => ⟨a ⟨p, hp⟩, by rw [e]; rfl⟩, ?_⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨q, rfl⟩ := sa x
  rw [e]; exact q.2

theorem half [Finite Γ] (a : OneSidedClosedCorrespondence γ γ' S) : Half fun (x : componentMapKernel γ) (x' : componentMapKernel γ') => S x x' := by
  refine ⟨fun x => ?_, fun x x' y s => ?_, fun x x' k s => a.pow _ _ k s, fun f c => ?_⟩
  · obtain ⟨x', s⟩ := a.total x
    exact ⟨⟨x', (a.same _ _ s).symm.trans x.2⟩, s⟩
  · simpa using a.conj _ _ y 1 s (by rw [map_one]; exact y.2)
  · obtain ⟨f', c', t⟩ := a.twin ⊥ (isOpen_discrete _) _ ((chOn_ext0_of_isCh c).mono fun _ h => h)
    exact ⟨_, c'.mono (S := componentMapKernel γ') fun _ h => h, fun x x' s => (extendByZero_of_mem₆ f x.2).symm.trans (t _ _ s x.2)⟩

def res (γ : G →ₜ* Γ) (U : Subgroup Γ) : pre γ U →ₜ* U :=
  ⟨⟨⟨fun x => ⟨γ x.1, x.2⟩, Subtype.ext (map_one γ)⟩, fun a b => Subtype.ext (map_mul γ a.1 b.1)⟩, by fun_prop⟩
theorem mem_res {U : Subgroup Γ} {x} : x ∈ componentMapKernel (res γ U) ↔ x.1 ∈ componentMapKernel γ := Subtype.ext_iff
theorem ker_le_preimage (U : Subgroup Γ) : componentMapKernel γ ≤ pre γ U := fun y hy => by rw [mem_pre, mem_continuousHomKer_iff.1 hy]; exact one_mem _
theorem over_res (o : Over γ) (U : Subgroup Γ) : Over (res γ U) := by
  refine ⟨fun σ => let ⟨g, e⟩ := o.1 σ.1; ⟨⟨g, by rw [mem_pre, e]; exact σ.2⟩, Subtype.ext e⟩, ⟨1, one_mem _⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert o.2.2
  exact Set.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ mem_res.1 hy, fun h => ⟨⟨x, ker_le_preimage U h⟩, mem_res.2 h, rfl⟩⟩
theorem side_res (a : OneSidedClosedCorrespondence γ γ' S) {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) : OneSidedClosedCorrespondence (res γ U) (res γ' U) fun x x' => S x x' := by
  refine ⟨a.closed.preimage (f := fun p : pre γ U × pre γ' U => (p.1.1, p.2.1)) (by fun_prop), fun x x' s => Subtype.ext (a.same _ _ s), fun x => ?_,
    fun x x' y y' s e => a.conj _ _ _ _ s (congrArg Subtype.val e), fun x x' k s => a.pow _ _ k s, fun V oV f c => ?_⟩
  · obtain ⟨x', s⟩ := a.total x
    exact ⟨⟨x', by rw [mem_pre, ← a.same _ _ s]; exact x.2⟩, s⟩
  have l : pre γ (V.map U.subtype) ≤ pre γ U := Subgroup.comap_mono (Subgroup.map_subtype_le V)
  let i : pre γ (V.map U.subtype) →ₜ* pre (res γ U) V :=
    ⟨⟨⟨fun x => ⟨⟨x.1, l x.2⟩, (Subgroup.mem_map_iff_mem U.subtype_injective).1 x.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  let i' : pre (res γ' U) V →ₜ* pre γ' (V.map U.subtype) := ⟨⟨⟨fun x => ⟨x.1.1, Subgroup.mem_map_of_mem U.subtype x.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  obtain ⟨f', c', t⟩ := a.twin (V.map U.subtype) (o.isOpenMap_subtype_val _ oV) _ (chOn_ext0_of_isCh (IsUnitaryRepCharacter.comp c i))
  refine ⟨fun x => f' x, IsUnitaryRepCharacter.comp c' i', fun x x' s m => ?_⟩
  have m' : x.1 ∈ pre γ (V.map U.subtype) := Subgroup.mem_map_of_mem U.subtype m
  exact (extendByZero_of_mem₆ (_ ∘ i) m').symm.trans (t _ _ s m')
end LieP
open LieP

theorem s_lie (h26 : McMullenTheorem) (h35 : St_cyclic) : St_lie := by
  intro G G' Γ _ γ γ' S hS _ _ fin
  obtain ⟨o, o', a, b⟩ := id hS
  have : ConnectedSpace (componentMapKernel γ) := isConnected_iff_connectedSpace.1 o.2
  have : ConnectedSpace (componentMapKernel γ') := isConnected_iff_connectedSpace.1 o'.2
  obtain ⟨φ, hφ⟩ := h26 (G.sub _ (isClosed_continuousHomKer γ)) (G'.sub _ (isClosed_continuousHomKer γ')) _ ⟨half a, half b⟩
  let Φ := ((componentMapKernel γ).subtype.prod ((componentMapKernel γ').subtype.comp (φ : componentMapKernel γ →* componentMapKernel γ'))).range
  have h : Graph γ γ' S Φ := ⟨by rintro _ ⟨x, rfl⟩; exact hφ x, φ, fun p => exists_congr fun _ => eq_comm⟩
  refine ⟨Φ, h, fun g => ?_⟩
  clear_value Φ
  let U := Subgroup.zpowers (γ g)
  have oU : IsOpen (U : Set Γ) := isOpen_discrete _
  let i := (pre γ U).subtype.prodMap (pre γ' U).subtype
  have st : Strong (res γ U) (res γ' U) fun x x' => S x x' := ⟨over_res o U, over_res o' U, side_res a oU, side_res b oU⟩
  obtain ⟨C, l, ins, tot⟩ := h35 (G.sub _ (closed_pre γ oU)) (G'.sub _ (closed_pre γ' oU)) (Γ.sub U (isClosed_discrete _)) _ _ _ st
    inferInstance inferInstance inferInstance inferInstance (Φ.comap i)
    (graph_of (G := G.sub _ (closed_pre γ oU)) (G' := G'.sub _ (closed_pre γ' oU)) (Γ := Γ.sub U (isClosed_discrete _)) st
      ((closed_graph h).preimage (continuous_subtype_val.prodMap continuous_subtype_val)) (fun p hp => h.1 _ hp) (fun p hp => mem_res.2 (mem1 h hp))
      (fun x hx => let ⟨x', e⟩ := ex1 h (mem_res.1 hx); ⟨⟨x', ker_le_preimage U (mem2 h e)⟩, e⟩)
      (fun x hx => let ⟨x', e⟩ := ex2 h (mem_res.1 hx); ⟨⟨x', ker_le_preimage U (mem1 h e)⟩, e⟩))
  obtain ⟨g', e⟩ := tot ⟨g, Subgroup.mem_zpowers _⟩
  exact ⟨C.map i, fun p hp => ⟨(⟨p.1, ker_le_preimage U (mem1 h hp)⟩, ⟨p.2, ker_le_preimage U (mem2 h hp)⟩), l hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact ins q hq, g'.1, _, e, rfl⟩

end GeneralLinearForms.Unique
