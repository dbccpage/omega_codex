import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.ClassFieldTheory

open Function Subgroup MulAction
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.OpenP
open FlatP

theorem cyc {G H : Type} [Group G] [Group H] (i : H →* G) {U₀ : Subgroup G} {u : G} (n : Normalises u U₀) :
    ∃ u', Normalises u' (U₀.comap i) ∧ (zpowers u ⊔ U₀).comap i = zpowers u' ⊔ U₀.comap i := by
  set U := zpowers u ⊔ U₀
  have nm : U ≤ normalizer (U₀ : Set G) := sup_le (zpowers_le_of_mem (mem_normalizer_iff.2 fun p => (n p).symm)) le_normalizer
  have : (U₀.subgroupOf U).Normal := ⟨fun x t g => (mem_normalizer_iff.1 (nm g.2) x).1 t⟩
  let q := QuotientGroup.mk' (U₀.subgroupOf U)
  let u₁ : U := ⟨u, mem_sup_left (mem_zpowers u)⟩
  have l : U ≤ ((zpowers (q u₁)).comap q).map U.subtype := sup_le (zpowers_le_of_mem ⟨u₁, mem_zpowers _, rfl⟩) fun v m =>
    ⟨⟨v, mem_sup_right m⟩, q.ker_le_comap _ ((QuotientGroup.eq_one_iff (N := U₀.subgroupOf U) ⟨v, mem_sup_right m⟩).2 m), rfl⟩
  have : IsCyclic (U ⧸ U₀.subgroupOf U) := ⟨q u₁, QuotientGroup.forall_mk.2 fun x => (mem_map_iff_mem U.subtype_injective).1 (l x.2)⟩
  let f : U.comap i →* U ⧸ U₀.subgroupOf U := q.comp (i.subgroupComap U)
  obtain ⟨⟨_, w, rfl⟩, t⟩ := IsCyclic.exists_generator (α := f.range)
  refine ⟨w, fun p => ?_, le_antisymm (fun h m => ?_) (sup_le (zpowers_le_of_mem w.2) (comap_mono le_sup_right))⟩
  · simp only [mem_comap, map_mul, map_inv]
    exact (mem_normalizer_iff.1 (nm w.2) _).symm
  · obtain ⟨k, e⟩ := t ⟨_, ⟨h, m⟩, rfl⟩
    have e : f (w ^ k) = f ⟨h, m⟩ := (map_zpow f w k).trans (congrArg Subtype.val e)
    have : (w.1 ^ k)⁻¹ * h ∈ U₀.comap i := by
      have := QuotientGroup.eq.1 e
      rw [mem_comap, map_mul, map_inv]; exact this
    simpa using mul_mem_sup (zpow_mem_zpowers w.1 k) this

section
variable {G H : Cpt} {A : Subgroup G} [A.Normal] {A' : Subgroup H} [A'.Normal] (i : H →ₜ* G) (e : CircleCharacters A ≃* CircleCharacters A') (mem : ∀ a : A', i a ∈ A)
  (he : ∀ χ (a : A'), e χ a = χ ⟨i a, mem a⟩)
include he

theorem act_e (h : H) (χ) : act h (e χ) = e (act (i h) χ) := MonoidHom.ext fun a => by
  rw [act_apply, he, he, act_apply]
  exact congrArg χ (Subtype.ext (by simp))

theorem piece (cov : ∀ x ∈ G0 G, ∃ y ∈ G0 H, i y = x) {Y : Subgroup (CircleCharacters A)} {Y' : Subgroup (CircleCharacters A')} (hY : ∀ y, e y ∈ Y' ↔ y ∈ Y) {U θ} (p : Piece Y U θ) :
    Piece Y' (pre i U) fun y => e (θ (e.symm y)) := by
  obtain ⟨U₀, u, o, n, rfl, h⟩ := p
  obtain ⟨u', n', q⟩ := cyc i.toMonoidHom n
  refine ⟨_, u', o.preimage i.continuous, n', q, e.surjective.forall.2 fun y m => ?_⟩
  obtain ⟨a, b, c, d, r⟩ := h y ((hY y).1 m)
  simp only [act_e i e mem he, e.symm_apply_apply, e.injective.eq_iff, e.surjective.forall, hY, ← map_mul]
  refine ⟨a, b, fun g => c _, fun g => d _, fun T l l' f => ?_⟩
  obtain ⟨k, ρ, ir, sc⟩ := r (T.map i.toMonoidHom ⊔ U₀) le_sup_right (sup_le (map_le_iff_le_comap.2 l') le_sup_right)
    fun g t => (sup_le (map_le_iff_le_comap.2 f) d : _ ≤ CharacterStabilisers.fix (θ y)) t
  refine ⟨k, ρ.comp ⟨(i.toMonoidHom.comp T.subtype).codRestrict _ fun x => mem_sup_left ⟨x, x.2, rfl⟩, (i.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨ir.1, fun M t => ir.2 M fun x g => ?_⟩, fun z x t => ?_⟩
  · obtain ⟨x, k⟩ := x
    obtain ⟨z, j, rfl⟩ := cov x g
    exact t ⟨z, l (CharacterStabilisers.G0_le (o.preimage i.continuous) j)⟩ j
  · rw [he]; exact sc _ _ (congrArg i t)
end

variable {G : Cpt} (H : Subgroup G) [CompactSpace H] (o : IsOpen (H : Set G))
include o

theorem mem_G0 {x : H} : x ∈ G0 ⟨H⟩ ↔ x.1 ∈ G0 G := by
  refine ⟨fun m => continuous_subtype_val.image_connectedComponent_subset 1 ⟨x, m, rfl⟩, fun m => ?_⟩
  refine IsPreconnected.subset_connectedComponent (s := Subtype.val ⁻¹' (G0 G : Set G)) (Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_) (one_mem (G0 G)) m
  rw [Set.image_preimage_eq_of_subset fun y k => ⟨⟨y, CharacterStabilisers.G0_le o k⟩, rfl⟩]
  exact isPreconnected_connectedComponent
theorem mem_identityComponentCentre_subgroup_iff {x : H} : x ∈ IdentityComponentCentre₂ H ↔ x.1 ∈ IdentityComponentCentre₂ G := and_congr (mem_G0 H o) ⟨fun h y m => congrArg Subtype.val (h ⟨y, CharacterStabilisers.G0_le o m⟩ ((mem_G0 H o).2 m)),
  fun h y m => Subtype.ext (h _ ((mem_G0 H o).1 m))⟩
theorem mem_Der {x : H} : x ∈ Der H ↔ x.1 ∈ Der G := by
  have e : (G0 ⟨H⟩).map (incl H).toMonoidHom = G0 G := Subgroup.ext fun y =>
    ⟨fun ⟨z, m, e⟩ => e ▸ (mem_G0 H o).1 m, fun m => ⟨⟨y, CharacterStabilisers.G0_le o m⟩, (mem_G0 H o).2 m, rfl⟩⟩
  have d : (Der H).map (incl H).toMonoidHom = Der G := by rw [IsoP.map_cl (K := ⟨H⟩), Subgroup.map_commutator, e]
  rw [← d]
  exact (mem_map_iff_mem H.subtype_injective).symm

theorem good {A : Subgroup G} [A.Normal] {A' : Subgroup H} [A'.Normal] (hA : ∀ x : H, x ∈ A' ↔ x.1 ∈ A) {X : Subgroup (CircleCharacters A)} (g : Good X) :
    ∃ X' : Subgroup (CircleCharacters (G := ⟨H⟩) A'), Good X' ∧ ∀ x : H, x ∈ ann X' ↔ x.1 ∈ ann X := by
  obtain ⟨cl, zc, ct, loc⟩ := g
  have le {x} (m : x ∈ A) : x ∈ H := CharacterStabilisers.G0_le o (zc m).1
  let c : A' ≃* A := ⟨⟨fun a => ⟨a.1.1, (hA _).1 a.2⟩, fun a => ⟨⟨a.1, le a.2⟩, (hA _).2 a.2⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  let e : CircleCharacters A ≃* CircleCharacters (G := ⟨H⟩) A' := ⟨⟨fun χ => χ.comp c, fun χ => χ.comp c.symm, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  have ae (h : H) (χ) : act (G := ⟨H⟩) h (e χ) = e (act h.1 χ) := act_e (H := ⟨H⟩) (incl H) e (fun a => (c a).2) (fun _ _ => rfl) h χ
  refine ⟨X.comap e.symm.toMonoidHom, ⟨?_, fun x m => (mem_identityComponentCentre_subgroup_iff H o).2 (zc ((hA x).1 m)), e.surjective.forall.2 fun χ m => ?_, fun s hs => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · exact (Set.ext hA : (A' : Set H) = Subtype.val ⁻¹' (A : Set G)) ▸ cl.preimage continuous_subtype_val
  · exact (ct χ m).comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  rotate_left
  · rintro ⟨a, m, rfl⟩
    exact (CharacterStabilisers.mem_ann (a := c a)).2 fun χ k => CharacterStabilisers.mem_ann.1 ⟨a, m, rfl⟩ (e χ) k
  · rintro ⟨a, m, q⟩
    obtain rfl : (c.symm a).1 = x := Subtype.ext q
    exact CharacterStabilisers.mem_ann.2 fun χ k => CharacterStabilisers.mem_ann.1 ⟨a, m, rfl⟩ (e.symm χ) k
  obtain ⟨Y, l, hY, st, n, U, θ, pc, pr⟩ := loc (s.image e.symm) (Finset.forall_mem_image.2 hs)
  have fi (k) : Finite (G ⧸ U k) := let ⟨_, _, a, _, b, _⟩ := pc k; (U k).quotient_finite_of_isOpen (isOpen_mono (b ▸ le_sup_right) a)
  have eq (k) (y) (m : y ∈ Y) : ∀ g ∈ U k, θ k (act g y) = act g (θ k y) := let ⟨_, _, _, _, _, b⟩ := pc k; (b y m).2.2.1
  let i (x : G) : H →ₜ* G := ⟨(MulAut.conj x⁻¹).toMonoidHom.comp H.subtype, show Continuous fun h : H => x⁻¹ * h * x⁻¹⁻¹ by fun_prop⟩
  let a (x : G) : CircleCharacters A ≃* CircleCharacters A := ⟨⟨act x, act x⁻¹, fun y => by rw [act_act, inv_mul_cancel, act_one], fun y => by rw [act_act, mul_inv_cancel, act_one]⟩, fun _ _ => rfl⟩
  have pp (k x) : Piece (G := ⟨H⟩) (Y.comap e.symm.toMonoidHom) (pre (i x) (U k)) fun y => e (act x (θ k (act x⁻¹ (e.symm y)))) :=
    piece (H := ⟨H⟩) (i x) ((a x).trans e) (fun b => Normal.conj_mem inferInstance _ (c b).2 _) (fun _ _ => rfl) (fun y m =>
      have := Normal.conj_mem inferInstance _ m x
      ⟨⟨_, CharacterStabilisers.G0_le o this⟩, (mem_G0 H o).2 this, show x⁻¹ * (x * y * x⁻¹) * x⁻¹⁻¹ = y by group⟩) (fun y => ⟨fun m => (a x).symm_apply_apply y ▸ st x⁻¹ _ m, st x y⟩) (pc k)
  have (k : Fin n) : Fintype (orbitRel.Quotient H (G ⧸ U k)) := .ofFinite _
  let ι := (Fintype.equivFin (Σ k, orbitRel.Quotient H (G ⧸ U k))).symm
  refine ⟨Y.comap e.symm.toMonoidHom, comap_mono l, fun χ m => hY _ (Finset.mem_image_of_mem _ m), fun h => e.surjective.forall.2 fun y m => ae h y ▸ st h.1 y m, _, _, _,
    fun j => pp (ι j).1 (ι j).2.out.out, e.surjective.forall.2 fun y m => ?_⟩
  rw [ι.prod_comp fun p => trc (G := ⟨H⟩) (pre (i p.2.out.out) (U p.1)) (fun y => e (act p.2.out.out (θ p.1 (act p.2.out.out⁻¹ (e.symm y))))) (e y), Fintype.prod_sigma]
  conv_rhs => rw [← pr y m, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have := Fintype.ofFinite (G ⧸ U k)
  have (z : G ⧸ U k) : Fintype (H ⧸ stabilizer H z) := .ofInjective _ (injective_ofQuotientStabilizer H z)
  conv_rhs => rw [trc, finprod_eq_prod_of_fintype, ← prod_orbits (G := H), map_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  dsimp only
  generalize ω.out = z
  have s : pre (i z.out) (U k) = stabilizer H z := Subgroup.ext fun h => by
    rw [mem_stabilizer_iff, eq_comm]
    conv_rhs => rw [← z.out_eq', Subgroup.smul_def, Quotient.smul_mk, QuotientGroup.eq]
    show z.out⁻¹ * h.1 * z.out⁻¹⁻¹ ∈ U k ↔ _
    rw [inv_inv, mul_assoc, smul_eq_mul]
  rw [s, trc, finprod_eq_prod_of_fintype, map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [ae, ae, e.symm_apply_apply, act_act, act_act]
  have : (ofQuotientStabilizer H z q).out⁻¹ * (q.out.1 * z.out) ∈ U k := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    conv_lhs => rw [← q.out_eq', ofQuotientStabilizer_mk]
    exact congrArg (fun w : G ⧸ U k => q.out.1 • w) (QuotientGroup.out_eq' z).symm
  have := eq k _ (st (q.out.1 * z.out)⁻¹ y m) _ this
  rw [act_act, mul_inv_cancel_right] at this
  rw [this, act_act, mul_inv_cancel_left, mul_inv_rev]
  rfl

theorem abel [(IdentityComponentCentre₂ H).Normal] (ty : Types G) : ∃ X : Subgroup (CircleCharacters (G := ⟨H⟩) (IdentityComponentCentre₂ H)), Good X ∧ ann X = IdentityComponentCentre₂ H ⊓ Der H := by
  have := (t_centre.2 G).1
  obtain ⟨X, g, a⟩ := t_abel G ty
  obtain ⟨X', g', a'⟩ := good H o (fun x => mem_identityComponentCentre_subgroup_iff H o) g
  exact ⟨X', g', Subgroup.ext fun x => (a' x).trans (by rw [a]; exact (and_congr (mem_identityComponentCentre_subgroup_iff H o) (mem_Der H o)).symm)⟩

theorem hilbert (h : Hilbert G) : Hilbert ⟨H⟩ := by
  intro V g p η v n nm pr b k
  have mem {x : H} : x.1 ∈ V.map H.subtype ↔ x ∈ V := mem_map_iff_mem H.subtype_injective
  have le {x} (m : x ∈ V.map H.subtype) : x ∈ H := map_subtype_le V m
  let r : V.map H.subtype →ₜ* V := ⟨.mk' (fun x => ⟨⟨x.1, le x.2⟩, mem.1 x.2⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let j : V →ₜ* V.map H.subtype := ⟨.mk' (fun x => ⟨x.1.1, mem.2 x.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ψ, f⟩ := h (V.map H.subtype) g.1 p (η.comp r) (o.isOpenMap_subtype_val _ v) (fun x => ⟨fun m => mem.2 ((n ⟨x, (H.mul_mem_cancel_left g.2).1 ((H.mul_mem_cancel_right (inv_mem g.2)).1 (le m))⟩).1 (mem.1 m)),
    fun m => mem.2 ((n ⟨x, le m⟩).2 (mem.1 m))⟩) (mt mem.1 nm) pr (mem.2 b)
    fun y x c => k (r y) (r x) (Subtype.ext c)
  exact ⟨ψ.comp j, fun y x c => f (j y) (j x) (congrArg Subtype.val c)⟩

end GeneralLinearForms.Unique.OpenP
