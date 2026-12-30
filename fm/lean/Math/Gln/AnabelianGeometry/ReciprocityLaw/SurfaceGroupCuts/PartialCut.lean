import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Presentations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing

def IsFlag {Edge Leg : Type} (S : Set Edge) : Edge × Bool ⊕ Leg → Prop :=
  Sum.elim (·.1 ∈ S) fun _ => True

structure PartialCut (G : Type) [Group G] [TopologicalSpace G] (Vertex Leg : Type) {Edge : Type}
    (S : Set Edge) where
  V : Set Vertex
  nonempty : V.Nonempty
  vertex : Edge × Bool ⊕ Leg → Vertex
  vertex_mem : ∀ f, vertex f ∈ V
  group : Vertex → Subgroup G
  isClosed : ∀ v, IsClosed (group v : Set G)
  loop : Edge × Bool ⊕ Leg → G
  loop_mem : ∀ f, loop f ∈ group (vertex f)
  piece : ∀ v ∈ V, ∃ (g : ℕ) (l : List _), l.Nodup ∧ (∀ f, f ∈ l ↔ IsFlag S f ∧ vertex f = v) ∧
    2 < 2 * g + l.length ∧ IsPiece (group v) g (l.map loop)
  path : Edge → G
  glue : ∀ e, path e * loop (.inl (e, false)) * (path e)⁻¹ * loop (.inl (e, true)) = 1
  exists_hom : ∀ (Q : Type) [Group Q] [Finite Q] (φ : Vertex → G → Q) (s : Edge → Q),
    (∀ v ∈ V, IsHomOn (group v) (φ v)) →
    (∀ e ∈ S, s e * φ (vertex (.inl (e, false))) (loop (.inl (e, false))) * (s e)⁻¹ *
      φ (vertex (.inl (e, true))) (loop (.inl (e, true))) = 1) →
    ∃ (F : G →* Q) (q : Vertex → Q), IsLocallyConstant F ∧
      (∀ v ∈ V, ∀ x ∈ group v, F x = q v * φ v x * (q v)⁻¹) ∧
      ∀ e ∈ S, F (path e) = q (vertex (.inl (e, true))) * s e * (q (vertex (.inl (e, false))))⁻¹
  unique : ∀ (Q : Type) [Group Q] [Finite Q] (F F' : G →* Q) (q : Vertex → Q),
    IsLocallyConstant F → IsLocallyConstant F' →
    (∀ v ∈ V, ∀ x ∈ group v, F' x = q v * F x * (q v)⁻¹) →
    (∀ e ∈ S, F' (path e) =
      q (vertex (.inl (e, true))) * F (path e) * (q (vertex (.inl (e, false))))⁻¹) →
    ∃ z, (∀ v ∈ V, q v = z) ∧ ∀ x, F' x = z * F x * z⁻¹

namespace PartialCut
variable {G Vertex Edge Leg : Type} [Group G] [TopologicalSpace G] {S : Set Edge}

def ofCut (Γ : Cut G) : PartialCut G Γ.Vertex Γ.Leg (Set.univ : Set Γ.Edge) where
  V := .univ
  nonempty := ⟨Γ.root, trivial⟩
  vertex := Γ.vertex
  vertex_mem _ := trivial
  group := Γ.group
  isClosed := Γ.isClosed
  loop := Γ.loop
  loop_mem := Γ.loop_mem
  piece v _ := by
    obtain ⟨g, n, a, b, c, i, hn, h⟩ := Γ.piece v
    refine ⟨g, .ofFn fun k => (i k).1, List.nodup_ofFn.2 (Subtype.val_injective.comp i.injective),
      fun f => List.mem_ofFn.trans ⟨?_, fun h => ⟨i.symm ⟨f, h.2⟩, by simp⟩⟩, by simpa, ?_⟩
    · exact fun ⟨k, h⟩ => ⟨by cases f <;> trivial, h ▸ (i k).2⟩
    · rw [List.map_ofFn]
      exact isPiece_ofFn.2 ⟨a, b, c, h⟩
  path := Γ.path
  glue := Γ.glue
  exists_hom Q _ _ φ s hφ hs := by
    obtain ⟨F, ⟨hF, -, hv, he⟩, -⟩ := Γ.universal Q (fun v => (hφ v trivial).toHom) s
      (fun v => (hφ v trivial).locallyConstant) fun e => hs e trivial
    exact ⟨F.1, F.2, hF, fun v _ x hx => hv v ⟨x, hx⟩, fun e _ => he e⟩
  unique Q _ _ F F' q hF hF' hv he := by
    have h := (Γ.universal Q (fun v => F.comp (Γ.group v).subtype) (fun e => F (Γ.path e))
      (fun v => hF.comp_continuous continuous_subtype_val)
      fun e => by simpa using congrArg F (Γ.glue e)).unique (y₁ := (F, 1))
      (y₂ := ((MulAut.conj (q Γ.root)⁻¹).toMonoidHom.comp F', fun v => (q Γ.root)⁻¹ * q v))
      ⟨hF, by simp⟩ ⟨hF'.comp (MulAut.conj (q Γ.root)⁻¹), by simp,
        fun v x => by simp [hv v trivial x x.2, mul_assoc],
        fun e => by simp [he e trivial, mul_assoc]⟩
    obtain ⟨rfl, hq⟩ := Prod.mk.inj h
    exact ⟨q Γ.root, fun v _ => (inv_mul_eq_one.1 (congrFun hq v).symm).symm, by simp [mul_assoc]⟩

variable (Γ : PartialCut G Vertex Leg S)

def toCut [Finite Vertex] [Finite Edge] [Finite Leg] : Cut G where
  Vertex := Γ.V
  Edge := S
  Leg := Leg
  root := ⟨_, Γ.nonempty.some_mem⟩
  vertex f := ⟨_, Γ.vertex_mem (f.map (Prod.map Subtype.val id) id)⟩
  group v := Γ.group v
  isClosed v := Γ.isClosed v
  loop f := Γ.loop (f.map (Prod.map Subtype.val id) id)
  loop_mem _ := Γ.loop_mem _
  piece v := by
    obtain ⟨g, l, hl, mem, hg, P⟩ := Γ.piece v v.2
    let j : S × Bool ⊕ Leg → Edge × Bool ⊕ Leg := .map (Prod.map Subtype.val id) id
    have hj : Function.Injective j :=
      (Subtype.val_injective.prodMap Function.injective_id).sumMap Function.injective_id
    obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map j) := by
      rw [Set.range_list_map]
      rintro (⟨e, b⟩ | k) h
      exacts [⟨.inl (⟨e, ((mem _).1 h).1⟩, b), rfl⟩, ⟨.inr k, rfl⟩]
    rw [List.map_map, ← List.ofFn_get l, List.map_ofFn] at P
    obtain ⟨a, b, c, h⟩ := isPiece_ofFn.1 P
    classical
    refine ⟨g, _, a, b, c, (hl.of_map.getEquiv l).trans (Equiv.subtypeEquivRight fun f => ?_),
      by simpa using hg, h⟩
    rw [← List.mem_map_of_injective hj, mem, Subtype.ext_iff]
    refine and_iff_right ?_
    obtain f | f := f
    exacts [f.1.2, trivial]
  path e := Γ.path e
  glue e := Γ.glue e
  universal Q _ _ φ s hφ hs := by
    choose! ψ hψ eψ using fun v hv => exists_isHomOn (φ ⟨v, hv⟩) (hφ _)
    obtain ⟨t, rfl⟩ := Subtype.val_injective.surjective_comp_right s
    obtain ⟨F, q, hF, hv, he⟩ := Γ.exists_hom Q ψ t hψ fun e he => by
      rw [eψ _ (Γ.vertex_mem _) ⟨_, Γ.loop_mem _⟩, eψ _ (Γ.vertex_mem _) ⟨_, Γ.loop_mem _⟩]
      exact hs ⟨e, he⟩
    refine existsUnique_of_exists_of_unique ?_ ?_
    · let z := (q Γ.nonempty.some)⁻¹
      exact ⟨((MulAut.conj z).toMonoidHom.comp F, fun v => z * q v), hF.comp (MulAut.conj z),
        inv_mul_cancel _, fun v x => by simp [hv v v.2 x x.2, eψ v v.2, mul_assoc],
        fun e => by simp [he e e.2, mul_assoc]⟩
    rintro ⟨F, q⟩ ⟨F', q'⟩ ⟨hF, hq, hv, he⟩ ⟨hF', hq', hv', he'⟩
    obtain ⟨q, rfl⟩ := Subtype.val_injective.surjective_comp_right q
    obtain ⟨q', rfl⟩ := Subtype.val_injective.surjective_comp_right q'
    dsimp at hq hq' hv hv' he he'
    obtain ⟨z, hz, h⟩ := Γ.unique Q F' F (fun v => q v * (q' v)⁻¹) hF' hF
      (fun v h x hx => by rw [hv ⟨v, h⟩ ⟨x, hx⟩, hv' ⟨v, h⟩ ⟨x, hx⟩]; group)
      fun e h => by rw [he ⟨e, h⟩, he' ⟨e, h⟩]; group
    obtain rfl : 1 = z := by simpa [hq, hq'] using hz _ Γ.nonempty.some_mem
    exact Prod.ext (MonoidHom.ext (by simpa using h)) (funext fun v => mul_inv_eq_one.1 (hz v v.2))

def conj [IsTopologicalGroup G] (d : Vertex → G) : PartialCut G Vertex Leg S where
  V := Γ.V
  nonempty := Γ.nonempty
  vertex := Γ.vertex
  vertex_mem := Γ.vertex_mem
  group v := (Γ.group v).comap (MulAut.conj (d v)⁻¹).toMonoidHom
  isClosed v := (Γ.isClosed v).preimage (IsTopologicalGroup.continuous_conj _)
  loop f := d (Γ.vertex f) * Γ.loop f * (d (Γ.vertex f))⁻¹
  loop_mem f := by simpa [mul_assoc] using Γ.loop_mem f
  piece v hv := by
    obtain ⟨g, l, hl, mem, hg, P⟩ := Γ.piece v hv
    refine ⟨g, l, hl, mem, hg, ?_⟩
    rw [List.map_congr_left (g := MulAut.conj (d v) ∘ Γ.loop) fun f hf => by
      simp [((mem f).1 hf).2], ← List.map_map]
    exact P.conj _ (by simp [mul_assoc])
  path e := d (Γ.vertex (.inl (e, true))) * Γ.path e * (d (Γ.vertex (.inl (e, false))))⁻¹
  glue e := by
    rw [eq_inv_of_mul_eq_one_right (Γ.glue e)]
    group
  exists_hom Q _ _ φ s hφ hs := by
    obtain ⟨F, q, hF, hv, he⟩ := Γ.exists_hom Q (fun v x => φ v (d v * x * (d v)⁻¹)) s
      (fun v h => (hφ v h).comp (MulAut.conj (d v)).toMonoidHom
        (IsTopologicalGroup.continuous_conj _) (by simp [mul_assoc])) hs
    refine ⟨F, fun v => F (d v) * q v, hF, fun v h x hx => ?_,
      fun e h => by simp [he e h, mul_assoc]⟩
    simpa [mul_assoc] using congrArg (fun y => F (d v) * y * (F (d v))⁻¹) (hv v h _ hx)
  unique Q _ _ F F' q hF hF' hv he := by
    obtain ⟨z, hz, h⟩ := Γ.unique Q F F' (fun v => (F' (d v))⁻¹ * q v * F (d v)) hF hF'
      (fun v h x hx => by
        simpa [mul_assoc] using congrArg (fun y => (F' (d v))⁻¹ * y * F' (d v))
          (hv v h (d v * x * (d v)⁻¹) (by simpa [mul_assoc])))
      fun e h => by
        simpa [mul_assoc] using congrArg (fun y => (F' (d (Γ.vertex (.inl (e, true)))))⁻¹ * y *
          F' (d (Γ.vertex (.inl (e, false))))) (he e h)
    refine ⟨z, fun v hv => ?_, h⟩
    simpa [h, mul_assoc] using congrArg (fun y => F' (d v) * y * (F (d v))⁻¹) (hz v hv)

open MulAction in
theorem exists_perm {P : Type} [Group P] [Finite P] {N : ℕ} (φ : Vertex → G → P) (T : Set Edge)
    (s : Edge → P) (hφ : ∀ v ∈ Γ.V, IsHomOn (Γ.group v) (φ v))
    (hN : ∀ f, IsFlag S f → orderOf (φ (Γ.vertex f) (Γ.loop f)) = N)
    (hs : ∀ e ∈ T, s e * φ (Γ.vertex (.inl (e, false))) (Γ.loop (.inl (e, false))) * (s e)⁻¹ *
      φ (Γ.vertex (.inl (e, true))) (Γ.loop (.inl (e, true))) = 1) :
    ∃ (F : G →* Equiv.Perm P) (q : Vertex → Equiv.Perm P), IsLocallyConstant F ∧
      (∀ v ∈ Γ.V, ∀ x ∈ Γ.group v, F x = q v * toPermHom P P (φ v x) * (q v)⁻¹) ∧
      ∀ e ∈ S, e ∈ T → F (Γ.path e) =
        q (Γ.vertex (.inl (e, true))) * toPermHom P P (s e) * (q (Γ.vertex (.inl (e, false))))⁻¹ := by
  classical
  choose! t ht using fun e (he : e ∈ S) => isConj_iff.1 (isConj_toPermHom
    ((hN (.inl (e, false)) he).trans ((orderOf_inv _).trans (hN (.inl (e, true)) he)).symm))
  obtain ⟨F, q, hF, hv, he⟩ := Γ.exists_hom _ _ (fun e => if e ∈ T then toPermHom P P (s e) else t e)
    (fun v h => (hφ v h).map (toPermHom P P)) fun e he => by
      split_ifs with h
      · simpa only [map_mul, map_inv, map_one] using congrArg (toPermHom P P) (hs e h)
      · rw [ht e he, map_inv, inv_mul_cancel]
  exact ⟨F, q, hF, hv, fun e h hT => by simpa only [hT, ↓reduceIte] using he e h⟩

theorem exists_orderOf [Finite Vertex] (orders : LoopOrders) {N : ℕ} (hN : 0 < N) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (F : G →* P),
      IsLocallyConstant F ∧ ∀ f, IsFlag S f → orderOf (F (Γ.loop f)) = N := by
  classical
  have (v : Vertex) : ∃ (P : Type) (_ : Group P) (_ : Finite P) (φ : G → P), IsHomOn (Γ.group v) φ ∧
      ∀ f, IsFlag S f ∧ Γ.vertex f = v → orderOf (φ (Γ.loop f)) = N := by
    by_cases hv : v ∈ Γ.V
    · obtain ⟨g, l, -, mem, hg, piece⟩ := Γ.piece v hv
      simpa only [List.forall_mem_map, mem] using piece.exists_orderOf orders (by simpa) hN
    · exact ⟨Unit, inferInstance, inferInstance, 1, isHomOn_one _,
        fun f h => absurd (h.2 ▸ Γ.vertex_mem f) hv⟩
  choose P _ _ φ hφ ord using this
  replace ord (f) (hf : IsFlag S f) := (orderOf_injective (MonoidHom.mulSingle P (Γ.vertex f))
    (Pi.mulSingle_injective _) _).trans (ord _ f ⟨hf, rfl⟩)
  obtain ⟨F, q, hF, hv, -⟩ := Γ.exists_perm (fun v x => MonoidHom.mulSingle P v (φ v x)) ∅ 1
    (fun v _ => (hφ v).map _) ord (by simp)
  refine ⟨_, _, inferInstance, F, hF, fun f hf => ?_⟩
  rw [hv _ (Γ.vertex_mem f) _ (Γ.loop_mem f), ← ord f hf]
  exact ((MulAut.conj _).orderOf_eq _).trans (orderOf_injective _ MulAction.toPerm_injective _)

end PartialCut
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing
