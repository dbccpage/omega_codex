import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Defs
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
open Function SurfaceGroup

variable {G H : Type} [Group G] [Group H]

theorem finiteIndex_comap (f : G →* H) (U : Subgroup H) [U.FiniteIndex] : (U.comap f).FiniteIndex :=
  ⟨U.index_comap f ▸ Subgroup.FiniteIndex.index_ne_zero⟩

theorem exists_isOpen (U : Subgroup G) [U.FiniteIndex] :
    ∃ V : Subgroup (Completion G), IsOpen (V : Set (Completion G)) ∧ V.comap η = U := by
  let _ : TopologicalSpace (G ⧸ U.normalCore) := ⊥
  have : DiscreteTopology (G ⧸ U.normalCore) := ⟨rfl⟩
  let q := QuotientGroup.mk' U.normalCore
  refine ⟨(U.map q).comap (Completion.lift q).1,
    (isOpen_discrete (U.map q : Set (G ⧸ U.normalCore))).preimage (Completion.lift q).2, ?_⟩
  rw [Subgroup.comap_comap, show (Completion.lift q).1.comp η = q from MonoidHom.ext (Completion.lift_η q)]
  exact Subgroup.comap_map_eq_self (by simpa [q] using U.normalCore_le)

theorem closure_comap {V : Subgroup (Completion G)} (hV : IsOpen (V : Set (Completion G))) :
    closure (η '' (V.comap η : Set G)) = V :=
  (closure_minimal (Set.image_preimage_subset ..) (V.isClosed_of_isOpen hV)).antisymm
    (denseRange_η.subset_closure_image_preimage_of_isOpen hV)

def completed (R : Subgroup (G × H)) : Subgroup (Completion G × Completion H) :=
  (R.map (.prodMap η η)).topologicalClosure

variable {R : Subgroup (G × H)} {x x' : Completion G} {y y' : Completion H}

theorem isClosed_completed {X : Type} [TopologicalSpace X] {f : X → Completion G × Completion H}
    (hf : Continuous f := by fun_prop) : IsClosed {p | f p ∈ completed R} :=
  (Subgroup.isClosed_topologicalClosure _).preimage hf

theorem mem_completed {x : G} {y : H} (h : (x, y) ∈ R) : (η x, η y) ∈ completed R :=
  subset_closure ⟨_, h, rfl⟩

theorem completed_induction {p : Completion G → Completion H → Prop} (h : (x, y) ∈ completed R)
    (hp : IsClosed {z : _ × _ | p z.1 z.2}) (hR : ∀ x y, (x, y) ∈ R → p (η x) (η y)) : p x y :=
  closure_minimal (Set.forall_mem_image.2 fun z => hR z.1 z.2) hp h

theorem conj_mem {x u : G} {y v : H} (hu : (u, v) ∈ R) (hx : (x, y) ∈ R) : (u * x * u⁻¹, v * y * v⁻¹) ∈ R :=
  mul_mem (mul_mem hu hx) (inv_mem hu)

theorem power_mem (h : (x, y) ∈ completed R) (m) : (power x m, power y m) ∈ completed R :=
  denseRange_η.induction_on m isClosed_completed fun k => by simpa using zpow_mem h k.toAdd

theorem isClosed_exists {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {p : X → Y → Prop} (h : IsClosed {z : X × Y | p z.1 z.2}) : IsClosed {x | ∃ y, p x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext; simp

theorem dom_completed_eq {V : Subgroup (Completion G)} (hV : IsOpen (V : Set (Completion G)))
    (h : V.comap η = dom R) : dom (completed R) = V := by
  ext x
  rw [mem_dom]
  refine ⟨fun ⟨y, hy⟩ => completed_induction (p := fun x _ => x ∈ V) hy
    ((V.isClosed_of_isOpen hV).preimage continuous_fst) fun x y hy => h.ge (mem_dom.2 ⟨y, hy⟩), fun hx => ?_⟩
  refine closure_minimal (t := {x | ∃ y, (x, y) ∈ completed R}) ?_ (isClosed_exists isClosed_completed)
    ((closure_comap hV).ge hx)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := mem_dom.1 (h.le hx)
  exact ⟨_, mem_completed hy⟩

theorem mem_closure_fibre (hR : (dom R).FiniteIndex) (h : (1, y) ∈ completed R) :
    y ∈ closure (η '' {y | (1, y) ∈ R}) := by
  refine mem_of_finite_quotients isClosed_closure fun Q _ _ _ _ q _ => ?_
  let f : R →* G := (MonoidHom.fst G H).comp R.subtype
  let k : R →* Q := q.1.comp (η.comp ((MonoidHom.snd G H).comp R.subtype))
  have : (k.ker.map f).FiniteIndex := by
    have : (k.ker ⊔ f.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
    refine ⟨?_⟩
    rw [Subgroup.index_map, MonoidHom.range_comp, R.range_subtype]
    exact mul_ne_zero this.1 hR.1
  obtain ⟨V, hV, e⟩ := exists_isOpen (k.ker.map f)
  refine completed_induction (p := fun x y => x ∈ V → q y ∈ q '' closure (η '' {y | (1, y) ∈ R})) h
    (isClosed_imp (hV.preimage continuous_fst)
      ((isClosed_discrete (q '' _)).preimage (q.2.comp continuous_snd))) (fun x y hy hx => ?_) V.one_mem
  obtain ⟨⟨⟨x, z⟩, hz⟩, hq : q (η z) = 1, rfl : x = _⟩ := e.le hx
  exact ⟨η (y * z⁻¹), subset_closure ⟨_, by simpa using mul_mem hy (inv_mem hz), rfl⟩, by simp [hq]⟩

namespace IsGraph
variable (hR : IsGraph R)
include hR

theorem unique {x : G} {y y' : H} (h : (x, y) ∈ R) (h' : (x, y') ∈ R) : y = y' :=
  mul_inv_eq_one.1 (hR.eq_one _ (by simpa using mul_mem h (inv_mem h')))

theorem isOpen_dom : IsOpen (dom (completed R) : Set (Completion G)) := by
  obtain ⟨V, hV, e⟩ := @exists_isOpen _ _ _ hR.finiteIndex
  rwa [dom_completed_eq hV e]

theorem η_mem_dom {x : G} : η x ∈ dom (completed R) ↔ x ∈ dom R := by
  obtain ⟨V, hV, e⟩ := @exists_isOpen _ _ _ hR.finiteIndex
  rw [dom_completed_eq hV e, ← e]; rfl

theorem completion : IsGraph (completed R) where
  finiteIndex :=
    have := Subgroup.quotient_finite_of_isOpen _ hR.isOpen_dom
    Subgroup.finiteIndex_of_finite_quotient
  eq_one y h := closure_minimal (t := {1}) (Set.forall_mem_image.2 fun y hy => by simp [hR.eq_one y hy])
    isClosed_singleton (mem_closure_fibre hR.finiteIndex h)
  surjective y := denseRange_η.induction_on y (isClosed_exists isClosed_completed) fun y =>
    (hR.surjective y).elim fun _ h => ⟨_, mem_completed h⟩

theorem exists_η {x : G} (h : (η x, y) ∈ completed R) : ∃ z, (x, z) ∈ R ∧ η z = y :=
  (mem_dom.1 (hR.η_mem_dom.1 (mem_dom.2 ⟨y, h⟩))).imp fun _ hz =>
    ⟨hz, hR.completion.unique (mem_completed hz) h⟩

theorem mem_closure_kernel (h : (x, 1) ∈ completed R) : x ∈ closure (η '' {x | (x, 1) ∈ R}) := by
  let S := R.comap (MulEquiv.prodComm : H × G ≃* G × H).toMonoidHom
  have : dom S = ⊤ := eq_top_iff.2 fun y _ => mem_dom.2 (hR.surjective y)
  exact mem_closure_fibre (R := S) (this ▸ inferInstance)
    (completed_induction (p := fun x y => (y, x) ∈ completed S) h isClosed_completed
      fun x y h => mem_completed (R := S) (x := y) (y := x) h)

theorem image_closure (S : Set G) : image (completed R) (closure (η '' S)) = closure (η '' image R S) := by
  refine subset_antisymm ?_ (closure_minimal ?_
    (isClosed_exists ((isClosed_closure.preimage continuous_snd).inter isClosed_completed)))
  · rintro y ⟨x, hx, h⟩
    obtain ⟨z, hz, h'⟩ := closure_minimal
      (t := {x | x ∈ dom (completed R) → ∃ z ∈ closure (η '' image R S), (x, z) ∈ completed R})
      (Set.forall_mem_image.2 fun x hx hd => (mem_dom.1 (hR.η_mem_dom.1 hd)).elim fun z hz =>
        ⟨η z, subset_closure ⟨z, ⟨x, hx, hz⟩, rfl⟩, mem_completed hz⟩)
      (isClosed_imp hR.isOpen_dom
        (isClosed_exists ((isClosed_closure.preimage continuous_snd).inter isClosed_completed)))
      hx (mem_dom.2 ⟨y, h⟩)
    rwa [hR.completion.unique h h']
  · rintro _ ⟨y, ⟨x, hx, h⟩, rfl⟩
    exact ⟨η x, subset_closure ⟨x, hx, rfl⟩, mem_completed h⟩

end IsGraph

theorem exists_continuousHom {P Q : Type} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace Q] (r : P → Q → Prop) (hc : IsClosed {z : P × Q | r z.1 z.2}) (h : ∀ x, ∃! y, r x y)
    (hm : ∀ x y x' y', r x y → r x' y' → r (x * x') (y * y')) : ∃ f : P →ₜ* Q, ∀ x y, r x y ↔ f x = y := by
  obtain ⟨f, hf⟩ := forall_existsUnique_iff.1 h
  exact ⟨⟨.mk' f fun _ _ => hf.1 (hm _ _ _ _ (hf.2 rfl) (hf.2 rfl)),
    continuous_of_isClosed_graph (f := f) (by simpa only [hf, Function.graph] using hc)⟩, fun _ _ => hf⟩

def Induces (R : Subgroup (G × H)) (β : Aut (Completion G)) (α : Aut (Completion H)) : Prop :=
  ∀ x y, (β x, α y) ∈ completed R ↔ (x, y) ∈ completed R

variable {β β' : Aut (Completion G)} {α α' : Aut (Completion H)}

theorem Induces.mul (h : Induces R β α) (h' : Induces R β' α') : Induces R (β * β') (α * α') :=
  fun x y => (h _ _).trans (h' x y)

theorem Induces.inv (h : Induces R β α) : Induces R β⁻¹ α⁻¹ := fun x y => by
  simpa using (h (β⁻¹ x) (α⁻¹ y)).symm

theorem induces_innerAut (h : (x, y) ∈ completed R) : Induces R (inn x) (inn y) := fun u v =>
  (mul_mem_cancel_right (y := (x, y) * (u, v)) (inv_mem h)).trans (mul_mem_cancel_left h)

theorem Induces.mem_dom (h : Induces R β α) : β x ∈ dom (completed R) ↔ x ∈ dom (completed R) := by
  rw [Covers.mem_dom, Covers.mem_dom, (EquivLike.surjective α).exists]
  exact exists_congr (h x)

theorem Induces.apply_eq (h : Induces R β α) (hR : IsGraph R) (hy : (x, y) ∈ completed R)
    (hy' : (β x, y') ∈ completed R) : α y = y' := hR.completion.unique ((h x y).2 hy) hy'

theorem Induces.unique (hR : IsGraph R) (h : Induces R β α) (h' : Induces R β α') : α = α' :=
  Aut.ext fun y => (hR.completion.surjective y).elim fun x hx => h.apply_eq hR hx ((h' x y).2 hx)

theorem IsGraph.induces (hR : IsGraph R) (hβ : ∀ x, β x ∈ dom (completed R) → x ∈ dom (completed R))
    (h : ∀ x y, (x, y) ∈ completed R → (β x, α y) ∈ completed R) : Induces R β α := by
  refine fun x y => ⟨fun hy => ?_, h x y⟩
  obtain ⟨z, hz⟩ := mem_dom.1 (hβ x (mem_dom.2 ⟨_, hy⟩))
  rwa [EquivLike.injective α (hR.completion.unique hy (h x z hz))]

variable [Group.FG H]

theorem isClosed_induces [Group.FG G] {X : Type} [TopologicalSpace X] {β : X → Aut (Completion G)}
    {α : X → Aut (Completion H)} (hβ : Continuous β := by fun_prop) (hα : Continuous α := by fun_prop) :
    IsClosed {p | Induces R (β p) (α p)} := by
  have : {p | Induces R (β p) (α p)} = ⋂ z ∈ completed R,
      {p | (β p z.1, α p z.2) ∈ completed R} ∩ {p | ((β p)⁻¹ z.1, (α p)⁻¹ z.2) ∈ completed R} := by
    ext p
    simp only [Set.mem_iInter]
    exact ⟨fun h z hz => ⟨(h _ _).2 hz, (Induces.inv h _ _).2 hz⟩,
      fun h x y => ⟨fun hz => by simpa using (h _ hz).2, fun hz => (h _ hz).1⟩⟩
  rw [this]
  exact isClosed_biInter fun z _ => (isClosed_completed ((hβ.eval_const _).prodMk (hα.eval_const _))).inter
    (isClosed_completed ((hβ.inv.eval_const _).prodMk (hα.inv.eval_const _)))

theorem IsGraph.exists_induces (hR : IsGraph R) (hβ : ∀ x, β x ∈ dom (completed R) ↔ x ∈ dom (completed R))
    {S : Set G} (hS : ∀ x, (x, 1) ∈ R → x ∈ Subgroup.closure S) (h : ∀ x ∈ S, (β (η x), 1) ∈ completed R) :
    ∃ α, Induces R β α := by
  have ker (x) (hx : (x, 1) ∈ completed R) : (β x, 1) ∈ completed R :=
    closure_minimal (t := {x | (β x, 1) ∈ completed R}) (Set.forall_mem_image.2 fun x hx =>
      (Subgroup.closure_le ((completed R).comap ((MonoidHom.inl _ (Completion H)).comp
        (β.hom.1.comp η)))).2 (by exact h) (hS x hx))
      isClosed_completed (hR.mem_closure_kernel hx)
  obtain ⟨f, hf⟩ := exists_continuousHom (fun y z => ∃ x, (x, y) ∈ completed R ∧ (β x, z) ∈ completed R)
    (isClosed_exists (IsClosed.and isClosed_completed isClosed_completed))
    (fun y => by
      obtain ⟨x, hx⟩ := hR.completion.surjective y
      obtain ⟨z, hz⟩ := mem_dom.1 ((hβ x).2 (mem_dom.2 ⟨y, hx⟩))
      refine ⟨z, ⟨x, hx, hz⟩, fun z' ⟨x', hx', hz'⟩ => hR.completion.unique hz' ?_⟩
      simpa using mul_mem (ker (x' * x⁻¹) (by simpa using mul_mem hx' (inv_mem hx))) hz)
    fun _ _ _ _ ⟨x, h₁, h₂⟩ ⟨x', h₁', h₂'⟩ => ⟨x * x', mul_mem h₁ h₁', by simpa using mul_mem h₂ h₂'⟩
  have onto : Surjective f := fun z => by
    obtain ⟨x, hx⟩ := (EquivLike.surjective β).exists.1 (hR.completion.surjective z)
    exact (mem_dom.1 ((hβ x).1 (mem_dom.2 ⟨z, hx⟩))).imp fun y hy => (hf _ _).1 ⟨x, hy, hx⟩
  refine ⟨.ofBijective f ⟨Completion.injective_of_surjective f onto, onto⟩,
    hR.induces (fun x => (hβ x).1) fun x y hy => ?_⟩
  obtain ⟨z, hz⟩ := mem_dom.1 ((hβ x).2 (mem_dom.2 ⟨y, hy⟩))
  rwa [← (hf y z).1 ⟨x, hy, hz⟩] at hz

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Covers
