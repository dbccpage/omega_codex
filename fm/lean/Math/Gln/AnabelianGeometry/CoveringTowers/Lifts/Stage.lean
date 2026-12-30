import Gln.AnabelianGeometry.CoveringTowers.Lifts.Magnus
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Surface.Automorphisms

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

open Function Tower.Profinite

variable {p g k : ℕ} [Fact p.Prime]

namespace Marking

variable {T H W W' W'' : Type} [CommGroup T] [TopologicalSpace T] [Group H] [TopologicalSpace H]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W']
  [Group W''] [TopologicalSpace W''] [IsTopologicalGroup W''] {K : Crowell p T} {α : H → T →ₜ* T}

structure Induces (m : Marking K W) (m' : Marking K W') (A : K.Action α) (e : H) (j : W → W') :
    Prop where
  ab : ∀ x, m'.ab (j x) = α e (m.ab x)
  coord : ∃ c : ℤ_[p]ˣ, ∀ x, m.ab x = 1 → m'.coord (j x) = (c : ℤ_[p]) • A.rep e (m.coord x)

def translate (m : Marking K W) (A : K.Action α) (e : H) : Marking K W :=
  have h (x : W) : α e (m.ab x) = 1 ↔ m.ab x = 1 := map_eq_one_iff _ (A.base_bijective e).1
  { ab := (α e).comp m.ab
    ab_surjective := (A.base_bijective e).2.comp m.ab_surjective
    ab_eq_one x := (h x).trans (m.ab_eq_one x)
    coord x := A.rep e (m.coord x)
    continuousOn :=
      (A.isSemilinear e).continuous.comp_continuousOn (m.continuousOn.mono fun x => (h x).1)
    coord_mul x y hx hy := by rw [m.coord_mul x y ((h x).1 hx) ((h y).1 hy), map_add]
    coord_surjective v := (m.coord_surjective (A.rep e⁻¹ v)).imp fun x hx =>
      ⟨(h x).2 hx.1, by rw [hx.2, Representation.self_inv_apply]⟩
    coord_conj w x hx := by rw [m.coord_conj w x ((h x).1 hx), A.semilinear, Iwasawa.map_of]; rfl }

variable {m : Marking K W} {m' : Marking K W'} {m'' : Marking K W''} {A : K.Action α} {e e' : H}

theorem induces_iff {j : W →ₜ* W'} : m.Induces m' A e j ↔ (m.translate A e).IsHom m' j :=
  have h (x : W) : α e (m.ab x) = 1 ↔ m.ab x = 1 := map_eq_one_iff _ (A.base_bijective e).1
  ⟨fun hj => ⟨hj.ab, hj.coord.imp fun _ hc x hx => hc x ((h x).1 hx)⟩,
    fun hj => ⟨hj.ab, hj.coord.imp fun _ hc x hx => hc x ((h x).2 hx)⟩⟩

theorem induces_one_iff {j : W →ₜ* W'} : m.Induces m' A 1 j ↔ m.IsHom m' j := by
  constructor <;> exact fun h => ⟨by simpa [A.base_one] using h.ab, by simpa using h.coord⟩

variable (m) in
theorem isHom_id : m.IsHom m (.id W) := ⟨fun _ => rfl, 1, by simp⟩

theorem Induces.ab_eq_one {j : W → W'} (h : m.Induces m' A e j) {x : W} :
    m'.ab (j x) = 1 ↔ m.ab x = 1 := by
  rw [h.ab, map_eq_one_iff _ (A.base_bijective e).1]

theorem Induces.comp {j : W → W'} {j' : W' → W''} (h' : m'.Induces m'' A e' j')
    (h : m.Induces m' A e j) : m.Induces m'' A (e' * e) fun x => j' (j x) := by
  obtain ⟨c, hc⟩ := h.coord
  obtain ⟨c', hc'⟩ := h'.coord
  refine ⟨fun x => by rw [h'.ab, h.ab, A.base_mul]; rfl, c' * c, fun x hx => ?_⟩
  simp [hc' _ (h.ab_eq_one.2 hx), hc x hx, mul_smul]

theorem Induces.inv {j : W → W'} {i : W' → W} (h : m.Induces m' A e j) (hi : ∀ x, j (i x) = x) :
    m'.Induces m A e⁻¹ i := by
  obtain ⟨c, hc⟩ := h.coord
  refine ⟨fun x => ?_, c⁻¹, fun x hx => ?_⟩
  · conv_rhs => rw [← hi x, h.ab]
    simpa [A.base_one] using congr($(A.base_mul e⁻¹ e) (m.ab (i x)))
  · conv_rhs => rw [← hi x, hc _ (h.ab_eq_one.1 (by rwa [hi]))]
    simp [smul_smul]

theorem isClosed_induces [T2Space T] {Z : Type} [TopologicalSpace Z] {e : Z → H} {j : Z → W → W'}
    (hα : ∀ t, Continuous fun h => α h t) (he : Continuous e) (hj : ∀ x, Continuous fun z => j z x) :
    IsClosed {z | m.Induces m' A (e z) (j z)} := by
  let C := {z | ∀ x, m'.ab (j z x) = α (e z) (m.ab x)}
  have hC : IsClosed C := by
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (m'.ab.continuous.comp (hj x)) ((hα _).comp he)
  have hD : IsClosed {z : C × ℤ_[p]ˣ |
      ∀ x, m.ab x = 1 → m'.coord (j z.1 x) = (z.2 : ℤ_[p]) • A.rep (e z.1) (m.coord x)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun hx => isClosed_eq ?_ ?_
    · exact m'.continuousOn.comp_continuous ((hj x).comp (by fun_prop)) fun z =>
        (z.1.2 x).trans (by rw [hx, map_one])
    · exact (Units.continuous_val.comp continuous_snd).smul ((A.continuous _).comp (by fun_prop))
  convert hC.isClosedMap_subtype_val _ (isClosedMap_fst_of_compactSpace _ hD)
  refine subset_antisymm (fun z ⟨hz, c, hc⟩ => ⟨⟨z, hz⟩, ⟨(⟨z, hz⟩, c), hc, rfl⟩, rfl⟩) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z.1.2, z.2, hz⟩

theorem Faithful.eq_one_of_forall_conj (h : m.Faithful) {z : W} (hz : m.ab z = 1)
    (hc : ∀ x, x = z * x * z⁻¹) : z = 1 :=
  (m.isHom_id.existsUnique_conj m.isHom_id h).unique ⟨hz, hc⟩ (by simp)

end Marking

section Layer

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (N : Subgroup E) [N.Normal]

def layerToQuotient : Layer N →ₜ* E ⧸ derived N 1 :=
  quotientLift (commutator N).topologicalClosure ((quotientMap _).comp (subtypeMap N)) fun x hx =>
    (QuotientGroup.eq_one_iff x.1).2 (Layer.mk_eq_one_iff.1 ((QuotientGroup.eq_one_iff x).2 hx))

theorem layerToQuotient_mk (u : N) : layerToQuotient N (Layer.mk N u) = u.1 := rfl

theorem layerToQuotient_injective : Injective (layerToQuotient N) :=
  (injective_iff_map_eq_one _).2 <| (Layer.mk_surjective N).forall.2 fun x hx =>
    Layer.mk_eq_one_iff.2 ((QuotientGroup.eq_one_iff x.1).1 hx)

theorem layerToQuotient_act (e : Subgroup.normalizer (N : Set E)) (t : Layer N) :
    layerToQuotient N (Layer.act N e t) = e.1 * layerToQuotient N t * (e.1 : E ⧸ derived N 1)⁻¹ := by
  obtain ⟨u, rfl⟩ := Layer.mk_surjective N t
  rfl

omit [N.Normal] in
theorem t2Space_quotient_derived : T2Space (E ⧸ derived N 1) :=
  have := isClosed_derived_succ N 0
  inferInstance

theorem exists_normalizer_eq (x : E ⧸ derived N 1) : ∃ e : Subgroup.normalizer (N : Set E), x = e.1 :=
  QuotientGroup.induction_on x fun e => ⟨⟨e, by simp [N.normalizer_eq_top]⟩, rfl⟩

end Layer

attribute [local instance] t2Space_quotient_derived

variable {G : ProfiniteGrp.{0}} {X : Level p g k G} {S : System X} {N : Cover X} [N.subgroup.Normal]
  {Y Y' : ProfiniteGrp.{0}}

namespace Stage

variable (s : Stage S N Y)

instance normal_above : (above s.proj N.subgroup).Normal :=
  (Subgroup.Normal.map ‹_› _ (QuotientGroup.mk'_surjective _)).comap _

theorem isClosed_above : IsClosed (above s.proj N.subgroup : Set Y) :=
  (isClosed_map (quotientMap _) N.isClosed).preimage s.proj.continuous

instance compactSpace_above : CompactSpace (above s.proj N.subgroup) :=
  compactSpace_of_isClosed s.isClosed_above

theorem mem_above_of_proj_eq_one {y : Y} (h : s.proj y = 1) : y ∈ above s.proj N.subgroup :=
  ⟨1, one_mem _, h.symm⟩

theorem exists_marking :
    ∃ m : Marking (S.complex N) (above s.proj N.subgroup), (∀ x, m.coord x = s.coord x) ∧
      ∀ x (u : N.subgroup), m.ab x = Layer.mk _ u ↔ s.proj x = u.1 := by
  have hi := layerToQuotient_injective N.subgroup
  have (x : above s.proj N.subgroup) : ∃ t, layerToQuotient N.subgroup t = s.proj x :=
    x.2.elim fun u hu => ⟨Layer.mk _ ⟨u, hu.1⟩, hu.2⟩
  choose a ha using this
  have hu (x) (u : N.subgroup) : a x = Layer.mk _ u ↔ s.proj x = u.1 := by
    rw [← hi.eq_iff, ha, layerToQuotient_mk]
  have h₁ {x} : a x = 1 ↔ s.proj x = 1 := hu x 1
  have hc : Continuous a := ((map_continuous _).isClosedEmbedding hi).continuous_iff.2 <|
    (s.proj.continuous.comp continuous_subtype_val).congr fun x => (ha x).symm
  refine ⟨{
    ab := ⟨.mk' a fun x y => hi (by simp [ha]), hc⟩
    ab_surjective := (Layer.mk_surjective _).forall.2 fun u =>
      (s.proj_surjective u.1).elim fun y hy => ⟨⟨y, u, u.2, hy.symm⟩, (hu _ _).2 hy⟩
    ab_eq_one x := h₁.trans ((s.proj_eq_one x).trans (mem_derived_top_iff s.isClosed_above).symm)
    coord x := s.coord x
    continuousOn := s.continuousOn.comp continuous_subtype_val.continuousOn fun _ => h₁.1
    coord_mul x y hx hy := s.coord_mul x y (h₁.1 hx) (h₁.1 hy)
    coord_surjective v := (s.coord_surjective v).elim fun x hx =>
      ⟨⟨x, s.mem_above_of_proj_eq_one hx.1⟩, h₁.2 hx.1, hx.2⟩
    coord_conj w x hx := ?_ }, fun _ => rfl, hu⟩
  obtain ⟨u, hw⟩ := Layer.mk_surjective _ (a w)
  obtain ⟨c, hc, h⟩ := s.coord_conj w ⟨u, Subgroup.le_normalizer u.2⟩ ((hu _ _).1 hw.symm)
  refine (h x (h₁.1 hx)).trans ?_
  rw [hc u.2, Units.val_one, one_smul, S.inner, hw]
  rfl

def marking : Marking (S.complex N) (above s.proj N.subgroup) := s.exists_marking.choose

theorem marking_coord (x : above s.proj N.subgroup) : s.marking.coord x = s.coord x :=
  s.exists_marking.choose_spec.1 x

theorem layerToQuotient_marking_ab (x : above s.proj N.subgroup) :
    layerToQuotient _ (s.marking.ab x) = s.proj x := by
  obtain ⟨u, hu⟩ := Layer.mk_surjective _ (s.marking.ab x)
  rw [(s.exists_marking.choose_spec.2 x u).1 hu.symm, ← hu, layerToQuotient_mk]

theorem marking_ab_eq_one {x : above s.proj N.subgroup} : s.marking.ab x = 1 ↔ s.proj x = 1 :=
  s.exists_marking.choose_spec.2 x 1

variable {s} in
theorem Faithful.marking (h : s.Faithful) : s.marking.Faithful := fun x hx h₀ =>
  Subtype.ext (h x (s.marking_ab_eq_one.1 hx) (s.marking_coord x ▸ h₀))

def conjAbove (y : Y) : above s.proj N.subgroup →ₜ* above s.proj N.subgroup :=
  Profinite.restrict (conjMap y) fun x hx => s.normal_above.conj_mem x hx y

@[simp]
theorem coe_conjAbove (y : Y) (x : above s.proj N.subgroup) : (s.conjAbove y x : Y) = y * x * y⁻¹ := rfl

theorem induces_conjAbove {y : Y} {e : N.normalizer} (h : s.proj y = e.1) :
    s.marking.Induces s.marking (S.action N) e (s.conjAbove y) where
  ab x := layerToQuotient_injective _ (by simp [layerToQuotient_act, layerToQuotient_marking_ab, h])
  coord := (s.coord_conj y e h).imp fun c hc x hx => by
    simpa only [marking_coord, coe_conjAbove] using hc.2 x (s.marking_ab_eq_one.1 hx)

variable {s} {s' : Stage S N Y'} {j : above s.proj N.subgroup →ₜ* above s'.proj N.subgroup}

variable (j) in
def intertwined : Subgroup (Y × Y') where
  carrier := {y | s'.proj y.2 = s.proj y.1 ∧
    ∀ x, j (MulAut.conjNormal y.1 x) = MulAut.conjNormal y.2 (j x)}
  one_mem' := by simp
  mul_mem' h h' := by simp [h.1, h'.1, h.2, h'.2]
  inv_mem' {y} h := ⟨by simp [h.1], fun x => (MulAut.conjNormal y.2).injective (by simp [← h.2])⟩

instance compactSpace_intertwined : CompactSpace (intertwined j) := by
  refine compactSpace_of_isClosed (IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) ?_)
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    (j.continuous.comp (.subtype_mk (by fun_prop : Continuous fun y : Y × Y' => y.1 * x * y.1⁻¹) _))
    (.subtype_mk (by fun_prop : Continuous fun y : Y × Y' => y.2 * j x * y.2⁻¹) _)

theorem bijective_fst_intertwined (hj : s.marking.IsHom s'.marking j) (h : s'.Faithful) :
    Bijective ((ContinuousMonoidHom.fst Y Y').comp (subtypeMap (intertwined j))) := by
  refine ⟨(injective_iff_map_eq_one _).2 ?_, fun y => ?_⟩
  · rintro ⟨⟨y, z⟩, hz, hc⟩ (rfl : y = 1)
    have hz : s'.proj z = 1 := hz.trans (map_one _)
    have := h.marking.eq_one_of_forall_conj (z := ⟨z, s'.mem_above_of_proj_eq_one hz⟩)
      (s'.marking_ab_eq_one.2 hz) ((hj.surjective h.marking).forall.2 fun x => .trans (by simp) (hc x))
    exact Subtype.ext (Prod.ext rfl congr($this.1))
  · obtain ⟨e, he⟩ := exists_normalizer_eq _ (s.proj y)
    obtain ⟨y', hy'⟩ := s'.proj_surjective e.1
    have hj := (Marking.induces_one_iff (A := S.action N)).2 hj
    have h₁ := (s'.induces_conjAbove hy').comp hj
    have h₂ := hj.comp (s.induces_conjAbove he)
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    obtain ⟨z, ⟨hz, hc⟩, -⟩ := Marking.IsHom.existsUnique_conj
      ((Marking.induces_iff (j := (s'.conjAbove y').comp j)).1 h₁)
      ((Marking.induces_iff (j := j.comp (s.conjAbove y))).1 h₂) h.marking
    exact ⟨⟨(y, z * y'), by simp [s'.marking_ab_eq_one.1 hz, hy', he],
      fun x => (hc x).trans (Subtype.ext (by simp [mul_assoc]))⟩, rfl⟩

theorem exists_extension (hj : s.marking.IsHom s'.marking j) (h : s'.Faithful) :
    ∃ f : Y →ₜ* Y', (∀ y, s'.proj (f y) = s.proj y) ∧ ∀ x, f x.1 = j x := by
  have hb := bijective_fst_intertwined hj h
  obtain ⟨f, hf⟩ : ∃ f : Y →ₜ* Y', ∀ y : intertwined j, f y.1.1 = y.1.2 :=
    ⟨_, descend_apply _ hb.2 ((ContinuousMonoidHom.snd Y Y').comp (subtypeMap _))
      (((MonoidHom.ker_eq_bot_iff _).2 hb.1).trans_le bot_le)⟩
  refine ⟨f, hb.2.forall.2 fun y => (congrArg _ (hf y)).trans y.2.1,
    fun x => hf ⟨(x, j x), ?_, fun w => ?_⟩⟩
  · simp only [← layerToQuotient_marking_ab, hj.ab]
  · simp [MulAut.conjNormal_val]

end Stage

theorem Stage.exists_hom (s : Stage S N Y) (s' : Stage S N Y') (h : s'.Faithful) :
    ∃ f : Y →ₜ* Y', Function.Surjective f ∧ (∀ y, s'.proj (f y) = s.proj y) ∧
      ∀ y, f y = 1 ↔ s.proj y = 1 ∧ s.coord y = 0 := by
  obtain ⟨j, hj⟩ := s.marking.exists_isHom s'.marking h.marking
  obtain ⟨f, hf, hfj⟩ := exists_extension hj h
  obtain ⟨c, hc⟩ := hj.coord
  have hc (y : Y) (hy : s.proj y = 1) : s'.coord (f y) = 0 ↔ s.coord y = 0 := by
    have := hc ⟨y, s.mem_above_of_proj_eq_one hy⟩ (s.marking_ab_eq_one.2 hy)
    rw [marking_coord, marking_coord, ← hfj] at this
    rw [this, c.isUnit.smul_eq_zero]
  refine ⟨f, fun y' => ?_, hf, fun y =>
    ⟨fun hy => ?_, fun hy => h _ ((hf y).trans hy.1) ((hc y hy.1).2 hy.2)⟩⟩
  · obtain ⟨y, hy⟩ := s.proj_surjective (s'.proj y')
    obtain ⟨x, hx⟩ := hj.surjective h.marking
      ⟨(f y)⁻¹ * y', s'.mem_above_of_proj_eq_one (by simp [hf, hy])⟩
    exact ⟨y * x, by simp [hfj, hx]⟩
  · have h₁ : s.proj y = 1 := by rw [← hf, hy, map_one]
    exact ⟨h₁, (hc y h₁).1 (by simpa [hy] using s'.coord_mul 1 1 (map_one _) (map_one _))⟩

namespace Marking

variable {W : ProfiniteGrp.{0}} (m : Marking (S.complex N) W)

omit [N.subgroup.Normal] in
theorem induces_conj {w : W} {u : N.subgroup} (h : Layer.mk _ u = m.ab w) :
    m.Induces m (S.action N) ⟨u, Subgroup.le_normalizer u.2⟩ fun x => w * x * w⁻¹ where
  ab x := by simp [Layer.act_of_mem (U := N.subgroup) (e := ⟨u, Subgroup.le_normalizer u.2⟩) u.2]
  coord := ⟨1, fun x hx => by rw [m.coord_conj w x hx, S.inner, h, Units.val_one, one_smul]⟩

def pairs : Subgroup ((X.group ⧸ derived N.subgroup 1) × ContinuousAut W) where
  carrier := {y | ∃ e : N.normalizer, y.1 = e.1 ∧ m.Induces m (S.action N) e y.2}
  one_mem' := ⟨1, rfl, induces_one_iff.2 m.isHom_id⟩
  mul_mem' := fun ⟨e, he, h⟩ ⟨e', he', h'⟩ => ⟨e * e', congr($he * $he'), h.comp h'⟩
  inv_mem' {y} := fun ⟨e, he, h⟩ => ⟨e⁻¹, congr($he⁻¹), h.inv y.2.apply_inv_apply⟩

theorem induces_of_fst_eq (y : m.pairs) {e : N.normalizer} (he : y.1.1 = e.1) :
    m.Induces m (S.action N) e y.1.2 := by
  obtain ⟨e', he', h⟩ := y.2
  have hu := QuotientGroup.eq.1 (he'.symm.trans he)
  have : m.Induces m (S.action N) (e'⁻¹ * e) fun x => 1 * x * 1⁻¹ := m.induces_conj
    (u := ⟨_, derived_le N.isClosed 1 hu⟩) ((Layer.mk_eq_one_iff.2 hu).trans (map_one _).symm)
  simpa using h.comp this

def pairsProj : m.pairs →ₜ* X.group ⧸ derived N.subgroup 1 :=
  (ContinuousMonoidHom.fst _ _).comp (subtypeMap _)

def toPairs : W →ₜ* m.pairs :=
  let f := ((layerToQuotient N.subgroup).comp m.ab).prod (ContinuousAut.conj (Δ := W))
  ⟨f.toMonoidHom.codRestrict m.pairs fun w => (Layer.mk_surjective _ (m.ab w)).elim fun u hu =>
    ⟨⟨u, Subgroup.le_normalizer u.2⟩, congrArg (layerToQuotient _) hu.symm, m.induces_conj hu⟩,
    f.continuous.subtype_mk _⟩

theorem pairsProj_toPairs (w : W) : m.pairsProj (m.toPairs w) = layerToQuotient _ (m.ab w) := rfl

theorem pairsProj_toPairs_eq_one {w : W} : m.pairsProj (m.toPairs w) = 1 ↔ m.ab w = 1 :=
  map_eq_one_iff _ (layerToQuotient_injective N.subgroup)

theorem conj_toPairs (y : m.pairs) (w : W) : y * m.toPairs w * y⁻¹ = m.toPairs (y.1.2 w) := by
  obtain ⟨e, he, h⟩ := y.2
  refine Subtype.ext (Prod.ext ?_ (ContinuousAut.ext fun x => ?_))
  · change y.1.1 * layerToQuotient _ (m.ab w) * y.1.1⁻¹ = layerToQuotient _ (m.ab (y.1.2 w))
    rw [h.ab, layerToQuotient_act, he]
  · change y.1.2 (w * y.1.2⁻¹ x * w⁻¹) = y.1.2 w * x * (y.1.2 w)⁻¹
    simp

variable {m}

theorem Faithful.toPairs_injective (h : m.Faithful) : Injective m.toPairs :=
  (injective_iff_map_eq_one _).2 fun _ hw =>
    h.eq_one_of_forall_conj (m.pairsProj_toPairs_eq_one.1 (by rw [hw, map_one]))
      fun x => congrArg (·.1.2 x) hw.symm

theorem Faithful.pairsProj_eq_one (h : m.Faithful) {y : m.pairs} :
    m.pairsProj y = 1 ↔ ∃ w, m.ab w = 1 ∧ m.toPairs w = y := by
  refine ⟨fun hy => ?_, fun ⟨w, hw, hy⟩ => hy ▸ m.pairsProj_toPairs_eq_one.2 hw⟩
  obtain ⟨z, ⟨hz, hc⟩, -⟩ := m.isHom_id.existsUnique_conj
    ((induces_one_iff (j := (y.1.2.equiv : W →ₜ* W))).1 (m.induces_of_fst_eq y (e := 1) hy)) h
  exact ⟨z, hz, Subtype.ext (Prod.ext ((m.pairsProj_toPairs_eq_one.2 hz).trans hy.symm)
    (ContinuousAut.ext fun x => (hc x).symm))⟩

theorem Faithful.above_pairsProj (h : m.Faithful) :
    above m.pairsProj N.subgroup = m.toPairs.toMonoidHom.range := by
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨u, hu, hy⟩ := mem_above.1 hy
    obtain ⟨w, hw⟩ := m.ab_surjective (Layer.mk _ ⟨u, hu⟩)
    obtain ⟨z, -, hz⟩ := (h.pairsProj_eq_one (y := (m.toPairs w)⁻¹ * y)).1
      (by simp [pairsProj_toPairs, hw, layerToQuotient_mk, hy])
    exact ⟨w * z, by simp [hz]⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := Layer.mk_surjective _ (m.ab w)
    exact ⟨u, u.2, congrArg (layerToQuotient _) hu⟩

variable [IsTopologicallyFG W]

theorem Faithful.pairsProj_surjective (h : m.Faithful) : Surjective m.pairsProj := fun x => by
  obtain ⟨e, he⟩ := exists_normalizer_eq _ x
  obtain ⟨j, hj⟩ := (m.translate (S.action N) e).exists_isHom m h
  have hs := hj.surjective h
  exact ⟨⟨(x, .of (equivOfBijective j ⟨IsTopologicallyFG.injective_of_surjective j hs, hs⟩)),
    e, he, induces_iff.2 hj⟩, rfl⟩

instance compactSpace_pairs : CompactSpace m.pairs := by
  have h : IsClosed {z : N.normalizer × ContinuousAut W | m.Induces m (S.action N) z.1 z.2} :=
    isClosed_induces Layer.continuous_act_apply continuous_fst
      fun x => (ContinuousAut.continuous_eval x).snd'
  refine (isCompact_iff_compactSpace (s := SetLike.coe m.pairs)).1 ?_
  convert h.isCompact.image
    (((quotientMap (derived N.subgroup 1)).continuous.comp continuous_subtype_val).prodMap continuous_id)
  exact subset_antisymm (fun y ⟨e, he, h⟩ => ⟨(e, y.2), h, Prod.ext he.symm rfl⟩)
    (Set.image_subset_iff.2 fun z hz => ⟨z.1, rfl, hz⟩)

end Marking

variable (S N) in
theorem exists_faithful_stage : ∃ (Y : ProfiniteGrp.{0}) (s : Stage S N Y), s.Faithful := by
  obtain ⟨W, m, h, _, hgen⟩ := exists_faithful_marking (S.complex N)
  have := IsTopologicallyFG.of_range (topologicallyGenerates_iff.2 hgen)
  have := totallyDisconnectedSpace_quotient _ (isClosed_derived_succ N.subgroup 0)
  obtain ⟨q, hq⟩ : ∃ q : m.pairs → (S.complex N).module, ∀ w, q (m.toPairs w) = m.coord w :=
    ⟨_, h.toPairs_injective.extend_apply m.coord 0⟩
  have ind {P : m.pairs → Prop} (hP : ∀ w, m.ab w = 1 → P (m.toPairs w)) (y)
      (hy : m.pairsProj y = 1) : P y :=
    (h.pairsProj_eq_one.1 hy).elim fun w hw => hw.2 ▸ hP w hw.1
  have hker (y) : m.pairsProj y = 1 ↔ y ∈ derived (above m.pairsProj N.subgroup) 1 := by
    rw [h.above_pairsProj, MonoidHom.range_eq_map, ← map_derived, h.pairsProj_eq_one]
    exact exists_congr fun w => and_congr_left' (m.ab_eq_one w)
  have hcont : ContinuousOn q {y | m.pairsProj y = 1} :=
    (((map_continuous m.toPairs).isClosedEmbedding h.toPairs_injective).continuousOn_image_iff.2
      (m.continuousOn.congr fun w _ => hq w)).mono fun _ => h.pairsProj_eq_one.1
  have hmul : ∀ x, m.pairsProj x = 1 → ∀ y, m.pairsProj y = 1 → q (x * y) = q x + q y :=
    ind fun v hv => ind fun w hw => by rw [← map_mul, hq, hq, hq, m.coord_mul v w hv hw]
  have hconj (y) (e : N.normalizer) (he : m.pairsProj y = e.1) :
      ∃ c : ℤ_[p]ˣ, (e.1 ∈ N.subgroup → c = 1) ∧
        ∀ x, m.pairsProj x = 1 → q (y * x * y⁻¹) = (c : ℤ_[p]) • (S.action N).rep e (q x) := by
    by_cases hN : e.1 ∈ N.subgroup
    · obtain ⟨w, rfl : m.toPairs w = y⟩ := h.above_pairsProj.le (mem_above.2 ⟨e, hN, he.symm⟩)
      have hw : m.ab w = Layer.mk N.subgroup ⟨e.1, hN⟩ := layerToQuotient_injective _ he
      refine ⟨1, fun _ => rfl, ind fun x hx => ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, hq, hq, m.coord_conj w x hx, hw, ← S.inner, Units.val_one,
        one_smul]
    · obtain ⟨c, hc⟩ := (m.induces_of_fst_eq y he).coord
      exact ⟨c, (absurd · hN), ind fun x hx => by rw [m.conj_toPairs, hq, hq, hc x hx]⟩
  have hfaithful : ∀ y, m.pairsProj y = 1 → q y = 0 → y = 1 :=
    ind fun w hw h₀ => by rw [h w hw (hq w ▸ h₀), map_one]
  exact ⟨.of m.pairs, ⟨m.pairsProj, h.pairsProj_surjective, hker, q, hcont, fun x y hx => hmul x hx y,
    fun v => (m.coord_surjective v).elim fun w hw =>
      ⟨m.toPairs w, m.pairsProj_toPairs_eq_one.2 hw.1, (hq w).trans hw.2⟩, hconj⟩, hfaithful⟩

end Lifts

end MainClauses.AnabelianReciprocity.Tower
