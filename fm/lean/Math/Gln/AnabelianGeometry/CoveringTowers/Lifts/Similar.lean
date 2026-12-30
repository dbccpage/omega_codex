import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Defs
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open Function Tower.Profinite

variable {p g k : ℕ} [Fact p.Prime]

section Modules

variable {T : Type} [CommGroup T] [TopologicalSpace T] {K K' : Crowell p T}

theorem injective_of_surjective_module (f : K.module →ₗ[Iwasawa p T] K'.module) (hf : Surjective f) :
    Injective f := by
  have := K.isFree
  have h := (LinearMap.ker f).finrank_quotient_add_finrank
  rwa [(f.quotKerEquivOfSurjective hf).finrank_eq, K.finrank_module, K'.finrank_module, K.rank_eq K',
    add_eq_left, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at h

theorem exists_character_of_forall_exists_smul {H : Type} [Group H] [TopologicalSpace H]
    {α : H → T →ₜ* T} (A : K.Action α) (A' : K'.Action α) (f : K.module ≃ₗ[Iwasawa p T] K'.module)
    (h : ∀ e, ∃ c : ℤ_[p], ∀ v, f (A.rep e v) = c • A'.rep e (f v)) :
    ∃ ψ : H →ₜ* ℤ_[p], ∀ e v, f (A.rep e v) = ψ e • A'.rep e (f v) := by
  choose c hc using h
  obtain ⟨v, hv⟩ := exists_ne (0 : K.module)
  have unique (e a) : c e = a ↔ f (A.rep e v) = a • A'.rep e (f v) := by
    rw [hc, smul_left_inj]
    exact (map_ne_zero_iff _ (A'.rep.apply_bijective e).1).2 (f.map_ne_zero_iff.2 hv)
  refine ⟨⟨⟨⟨c, (unique _ _).2 (by simp)⟩, fun e e' => (unique _ _).2 ?_⟩,
    continuous_of_isClosed_graph (f := c) ?_⟩, hc⟩
  · simp only [map_mul, Module.End.mul_apply, hc, map_smul, mul_smul]
  · simp only [Function.graph, unique]
    exact isClosed_eq ((Crowell.isSemilinear_linearMap f.toLinearMap).continuous.comp
      (A.continuous v).fst') (continuous_snd.smul (A'.continuous _).fst')

end Modules

variable {G : ProfiniteGrp.{0}} {X : Level p g k G} {S S' : System X} {N : Cover X} [N.subgroup.Normal]
  {Y : ProfiniteGrp.{0}} (s : Stage S N Y) {L : Lift X}

theorem Stage.exists_addMonoidHom (hS' : S'.IsAlexander L) (r : L.level.group →ₜ* Y)
    (hr : Surjective r) (comm : ∀ y, s.proj (r y) = L.down.hom y) :
    ∃ f : (S'.complex N).module →+ (S.complex N).module, Continuous f ∧ Surjective f ∧
      ∀ e : N.normalizer, ∃ c : ℤ_[p]ˣ, (e.1 ∈ N.subgroup → c = 1) ∧
        ∀ v, f ((S'.action N).rep e v) = (c : ℤ_[p]) • (S.action N).rep e (f v) := by
  obtain ⟨q, hq, hker, hconj⟩ := hS' N
  let W := N.subgroup.comap L.down.hom.toMonoidHom
  have hW : W = (above s.proj N.subgroup).comap r.toMonoidHom := by
    ext y
    change L.down.hom y ∈ N.subgroup ↔ s.proj (r y) ∈ N.subgroup.map (QuotientGroup.mk' _)
    rw [comm, ← QuotientGroup.mk'_apply, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self]
    exact (QuotientGroup.ker_mk' _).le.trans (derived_le N.isClosed 1)
  have himage (y) : s.proj y = 1 ↔ y ∈ (derived W 1).map r.toMonoidHom := by
    rw [s.proj_eq_one, map_derived, hW, Subgroup.map_comap_eq_self_of_surjective hr]
  have hone (x : derived W 1) : s.proj (r x) = 1 := (himage _).2 ⟨x, x.2, rfl⟩
  let q' : derived W 1 →ₜ* Multiplicative (S.complex N).module :=
    ⟨.mk' (fun x => .ofAdd (s.coord (r x))) fun x y => by
      rw [Subgroup.coe_mul, map_mul, s.coord_mul _ _ (hone x) (hone y), ofAdd_add],
      s.continuousOn.comp_continuous (r.continuous.comp continuous_subtype_val) hone⟩
  have : CompactSpace (derived W 1) := compactSpace_of_isClosed (isClosed_derived_succ W 0)
  have (S : System X) : T2Space (Multiplicative (S.complex N).module) :=
    inferInstanceAs (T2Space (S.complex N).module)
  obtain ⟨f, hcont, hf⟩ : ∃ f : (S'.complex N).module →+ (S.complex N).module, Continuous f ∧
      ∀ x, f (q x).toAdd = s.coord (r x) :=
    have h (x) (hx : q x = 1) : q' x = 1 := Layer.apply_eq_one q' ((hker x).1 hx)
    ⟨AddMonoidHom.toMultiplicative.symm (descend q hq q' h).toMonoidHom,
      (descend q hq q' h).continuous, descend_apply q hq q' h⟩
  refine ⟨f, hcont, fun v => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := s.coord_surjective v
    obtain ⟨x, hx, rfl⟩ := (himage y).1 hy
    exact ⟨_, hf ⟨x, hx⟩⟩
  · obtain ⟨y, rfl⟩ := L.down.surjective e
    obtain ⟨c, hc, h⟩ := s.coord_conj (r y) ⟨_, he⟩ (comm y)
    refine ⟨c, hc, (Multiplicative.toAdd.surjective.comp hq).forall.2 fun x => ?_⟩
    rw [comp_apply, ← hconj y he x (MulAut.conjNormal y x) rfl, hf, hf, ← h _ (hone x),
      MulAut.conjNormal_apply, map_mul, map_mul, map_inv]

theorem Stage.similarAt (hS' : S'.IsAlexander L) (r : L.level.group →ₜ* Y) (hr : Surjective r)
    (comm : ∀ y, s.proj (r y) = L.down.hom y) : S.SimilarAt S' N := by
  obtain ⟨f, hcont, hf, h⟩ := s.exists_addMonoidHom hS' r hr comm
  let l : (S'.complex N).module →ₗ[Iwasawa p (Layer N.subgroup)] (S.complex N).module :=
    ⟨f, fun a v => Iwasawa.map_smul_of_equivariant f hcont ((Layer.mk_surjective _).forall.2 fun x => by
      obtain ⟨c, hc, h⟩ := h ⟨x, Subgroup.le_normalizer x.2⟩
      rw [← S.inner, ← S'.inner, h, hc x.2, Units.val_one, one_smul]) a⟩
  let i := LinearEquiv.ofBijective l ⟨injective_of_surjective_module l hf, hf⟩
  refine ⟨i.symm, exists_character_of_forall_exists_smul _ _ _ fun e => ?_⟩
  obtain ⟨c, -, hc⟩ := h e
  refine ⟨↑c⁻¹, i.surjective.forall.2 fun v => ?_⟩
  rw [i.symm_apply_apply, i.symm_apply_eq]
  exact (eq_inv_smul_iff (g := c).2 (hc v).symm).trans (l.map_smul_of_tower (↑c⁻¹ : ℤ_[p]) _).symm

end Lifts

end MainClauses.AnabelianReciprocity.Tower
