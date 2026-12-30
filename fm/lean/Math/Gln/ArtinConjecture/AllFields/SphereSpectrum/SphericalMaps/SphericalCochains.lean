import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.KanFamilyHomotopyColimit
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {V W M : Type} [AddCommGroup M] {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {B : I → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, Module (ZMod p) (B j)]
  {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]
  {D : J → Type} [∀ j, AddCommGroup (D j)] [∀ j, Mean p (D j)] [∀ j, Module (ZMod p) (D j)]
open ArtinSoluble.Z.K hiding ExactAt cob
namespace Fam
variable {E : Fam p W B} {F : Fam p V A} {w : I ⥤ J} {π : W → V} {f : ∀ i, List W → B i → A (w.obj i)}

theorem hom_comap (F : Fam p V A) (w : I ⥤ J) : (F.comap w).Hom F w id fun _ _ a => a :=
  .strict _ (fun _ _ => rfl) (by simp) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id

namespace Hom
variable (h : E.Hom F w π f)
include h

theorem mapCo : E.MapCo w F.cx 0 fun i s a => F.of _ (s.map π) (f i s a) := by
  refine ⟨⟨fun i => ⟨by simp, fun s n a ha b hb => ?_, fun s n a m z => of_null (h.null i s n a m z)⟩, fun _ _ _ _ _ => Sys.of_mem (by simp),
    fun φ s n a m => ?_⟩, fun i s n a m => ?_⟩
  · exact (of_eq (h.sub i s n _ (add_mem ha hb)) (add_mem (h.sub i s n a ha) (h.sub i s n b hb)) (h.add i s n a ha b hb)).trans
      (of_add (h.sub i s n a ha) (h.sub i s n b hb))
  · have e : (s.map π).map (F.act (w.map φ)) = (s.map (E.act φ)).map π := by simp [h.act]
    rw [push_of _ (h.sub _ s n a m), e]
    exact of_eq (h.sub _ _ (by simpa) _ (E.sub_act φ s n a m)) (e ▸ F.sub_act _ _ (by simpa) _ (h.sub _ s n a m)) (h.nat φ s n a m)
  · rw [d_of (h.sub i s n a m), cob_map]
    exact cob_congr' m (by simp) fun t n' le m' =>
      (of_eq (h.sub i t n' a m') (F.sub_anti _ (by simpa) (List.map_subset π le) (h.sub i s n a m)) (h.face i t s n' le a m)).symm

omit h in
def ch (_ : E.Hom F w π f) (i) : E.FamilyChains i →ₗ[ZMod p] F.FamilyChains (w.obj i) := (E.sys i).desc fun s a => F.of _ (s.map π) (f i s a)

theorem chainMap_of₂ {i s a} (m : a ∈ E.sub i s) : h.ch i (E.of i s a) = F.of _ (s.map π) (f i s a) := (h.mapCo.co i).desc_of m

theorem isMap : IsMap w E.cx F.cx 0 fun i => h.ch i := h.mapCo.isMap

abbrev el : E.El ⥤ F.El where
  obj x := ⟨w.obj x.j, x.l.map π, by simpa using x.ne⟩
  map φ := ⟨w.map φ.1, by simpa only [List.map_map, comp_def, h.act] using List.map_subset π φ.2⟩
  map_id _ := Subtype.ext (w.map_id _)
  map_comp _ _ := Subtype.ext (w.map_comp _ _)

theorem star : E.star.Hom F.star h.el π fun x s => f x.j (x.l ++ s) := by
  have N (x : E.El) (s) : x.l ++ s ≠ [] := by simp [x.ne]
  refine ⟨fun φ => h.act φ.1, fun x s _ => ?_, fun x s _ => ?_, fun x s _ => ?_, fun x t s _ le => ?_, fun {x y} φ s _ a m => ?_, fun x s _ => ?_⟩ <;>
    simp only [star_sub, star_null, ← List.map_append]
  · exact h.sub _ _ (N x s)
  · exact h.null _ _ (N x s)
  · exact h.add _ _ (N x s)
  · exact h.face _ _ _ (N x t) (by simp [le])
  · have le : y.l ++ s.map (E.act φ.1) ⊆ (x.l ++ s).map (E.act φ.1) := by simp [φ.2]
    have := add_mem (h.face _ _ _ (N _ _) le _ (E.sub_act φ.1 _ (N x s) a m))
      (F.null_anti _ (by simp [y.ne]) (List.map_subset π le) (h.nat φ.1 _ (N x s) a m))
    rwa [sub_add_sub_cancel] at this
  · exact h.mean _ _ (N x s)

end Hom

variable [StableData p] [Stable p]

section
variable (F)

def starLift : Lift F.star.cx := F.stalks.lift.source F.aug_isMap F.augmentation_quasiIso₂

theorem aug_sph : Sph (𝟭 _) F.starLift F.stalks.lift 0 fun x => F.aug x := StableData.Lift.sph_source _ _ _

def lift : Lift F.cx := F.isKan_inc.lift F.starLift

theorem inc_sph : Sph F.pr F.starLift F.lift 0 fun x => F.inc x := F.isKan_inc.sph_lift _

theorem exists_stalks_sph (u : F.El ⥤ I) (X : MeanDiagram p B) (f : ∀ x : F.El, A x.j → B (u.obj x))
    (add : ∀ x : F.El, ∀ a ∈ F.sub x.j x.l, ∀ b ∈ F.sub x.j x.l, f x (a + b) = f x a + f x b)
    (null : ∀ x : F.El, ∀ a ∈ F.sub x.j x.l, a ∈ F.null x.j x.l → f x a = 0)
    (nat : ∀ (x y : F.El) (φ : x ⟶ y), ∀ a ∈ F.sub x.j x.l, f y (F.map φ.1 a) = X.map (u.map φ) (f x a))
    (me : ∀ (x : F.El) (v : Fin p → A x.j), (∀ k, v k ∈ F.sub x.j x.l) → f x (mean v) = mean fun k => f x (v k)) :
    ∃ g : ∀ x, F.star.FamilyChains x →+ B (u.obj x), Sph u F.starLift X.lift 0 (fun x => g x) ∧
      ∀ x s, ∀ a ∈ F.star.sub x s, g x (F.star.of x s a) = if s.length = 1 then f x a else 0 := by
  choose g h using fun x => (F.at x).exists_desc (f x) (add x) (null x)
  refine ⟨fun x => (g x).comp (F.aug x).toAddMonoidHom,
    (F.stalks.sph X u (fun x => g x) (fun _ => map_add _) (fun {x y} φ a => ?_) fun x v => ?_).pre F.aug_sph, fun x s a m => ?_⟩
  · obtain ⟨a, m, rfl⟩ := (F.at x).surj a
    rw [F.stalks_map φ m, h _ _ m, h _ _ (F.map_mem_sub_of_hom φ m), nat _ _ φ a m]
  · obtain ⟨v, m, rfl⟩ := (F.at x).surj_fun v
    simp only [← (F.at x).germ_mean m, h _ _ ((F.at x).1.1 v m), h _ _ (m _), me x v m]
  · simp [F.aug_of m, apply_ite (g x), h _ _ (F.star_left m)]
end

theorem Hom.sph (h : E.Hom F w π f) : Sph w E.lift F.lift 0 fun i => h.ch i := by
  have S (x : E.El) {a} := h.sub x.j x.l x.ne a
  obtain ⟨g, sg, hg⟩ := E.exists_stalks_sph h.el F.stalks (fun x a => (F.at (h.el.obj x)).germ (f x.j x.l a))
    (fun x a ha b hb => by rw [← map_add, MeanPair.germ_eq _ (S x (add_mem ha hb)) (add_mem (S x ha) (S x hb))]; exact h.add _ _ x.ne a ha b hb)
    (fun x a m z => (MeanPair.germ_eq_zero _ (S x m)).2 (h.null _ _ x.ne a m z))
    (fun x y φ a m => by
      rw [F.stalks_map (h.el.map φ) (S x m), MeanPair.germ_eq _ (S y (E.map_mem_sub_of_hom φ m)) (F.map_mem_sub_of_hom (h.el.map φ) (S x m))]
      simpa using add_mem (h.face _ _ _ y.ne φ.2 _ (E.sub_act φ.1 _ x.ne a m))
        (F.null_anti _ (by simp [y.ne]) (List.map_subset π φ.2) (h.nat φ.1 _ x.ne a m)))
    fun x v m => by
      rw [← MeanPair.germ_mean _ fun k => S x (m k), MeanPair.germ_eq _ (S x ((E.at x).1.1 v m)) ((F.at (h.el.obj x)).1.1 _ fun k => S x (m k))]
      exact h.mean _ _ x.ne v m
  have k : Sph h.el E.starLift F.starLift 0 fun x => h.star.ch x := F.aug_sph.cancel_target (n := 0) F.augmentation_quasiIso₂ h.star.isMap <|
    sg.congr fun x => ext (g x) (fun z => F.aug _ (h.star.ch x z)) (by simp) (by simp) fun s n a m => by
      rw [hg x s a m, h.star.chainMap_of₂ m, F.aug_of (h.star.sub x s n a m), List.length_map]
      exact if_congr .rfl ((MeanPair.germ_eq _ (S x (E.star_left m)) (F.star_left (h.star.sub x s n a m))).2 (h.face _ _ _ x.ne (by simp) a m)) rfl
  refine E.isKan_inc.sph E.inc_sph h.isMap ((k.comp F.inc_sph).congr fun x =>
    ext (fun z => F.inc _ (h.star.ch x z)) (fun z => h.ch _ (E.inc x z)) (by simp) (by simp) fun s n a m => ?_)
  rw [h.star.chainMap_of₂ m, F.inc_of (h.star.sub x s n a m), E.inc_of m, h.chainMap_of₂ (E.star_right n m)]
  exact (of_eq (h.sub _ s n a (E.star_right n m)) (F.star_right (by simpa) (h.star.sub x s n a m)) (h.face _ _ _ n (by simp) a m)).symm

theorem comap_lift (F : Fam p V A) (w : I ⥤ J) : F.lift.comap w = (F.comap w).lift :=
  StableData.Lift.comap_eq ((F.hom_comap w).sph.congr fun i => ext _ _ (by simp) (by simp) fun s _ a m =>
    ((F.hom_comap w).chainMap_of₂ m).trans (by rw [List.map_id]))

section
variable {u : J ⥤ K} {Y : Cx p K} {b : Lift Y} {e : ℤ} {L : OrientedSphereDiagram p J} {η θ : ∀ j, List V → A j → Y.M (u.obj j)}

structure SphCo (F : Fam p V A) (L : OrientedSphereDiagram p J) (u : J ⥤ K) (b : Lift Y) (e : ℤ) (η : ∀ j, List V → A j → Y.M (u.obj j)) : Prop where
  nil : ∀ j a, η j [] a = 0
  ex : ∃ g, Sph u (L • F.lift) b e g ∧ ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, g j (F.of j s a) = η j s a

theorem sphCo_of (F : Fam p V A) (L : OrientedSphereDiagram p J) : F.SphCo L (𝟭 J) (L • F.lift) 0 F.of := ⟨by simp, _, sph_id _, fun _ _ _ _ _ => rfl⟩

namespace SphCo
variable (h : F.SphCo L u b e η)
include h

theorem mapCo : F.MapCo u Y e η := let ⟨_, s, k⟩ := h.ex; mapCo_of_isMap s.isMap h.nil k

theorem sph (g : ∀ j, F.FamilyChains j → Y.M (u.obj j)) (add : ∀ j x y, g j (x + y) = g j x + g j y)
    (k : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, g j (F.of j s a) = η j s a) : Sph u (L • F.lift) b e g :=
  let ⟨_, s, l⟩ := h.ex; s.congr fun j => ext _ _ (s.isMap.add j) (add j) fun s n a m => (l j s n a m).trans (k j s n a m).symm

theorem congr (nil : ∀ j a, θ j [] a = 0) (k : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, η j s a = θ j s a) : F.SphCo L u b e θ :=
  let ⟨g, s, l⟩ := h.ex; ⟨nil, g, s, fun j s n a m => (l j s n a m).trans (k j s n a m)⟩

theorem comp {v : K ⥤ I} {Z : Cx p I} {c : Lift Z} {e' n g} (k : Sph v b c e' g) (s : e + e' = n := by omega) :
    F.SphCo L (u ⋙ v) c n fun j s a => g _ (η j s a) :=
  let ⟨_, t, l⟩ := h.ex; ⟨fun j a => by rw [h.nil]; exact k.isMap.map_zero _, _, t.comp k s, fun j s n a m => congrArg _ (l j s n a m)⟩

theorem twist (N : OrientedSphereDiagram p K) : F.SphCo (OrientedSphereDiagram.comap u N * L) u (N • b) e η := let ⟨g, t, l⟩ := h.ex; ⟨h.nil, g, by rw [mul_smul]; exact t.twist N, l⟩

theorem pull (k : E.Hom F w π f) : E.SphCo (OrientedSphereDiagram.comap w L) (w ⋙ u) b e fun i s a => η _ (s.map π) (f i s a) :=
  let ⟨g, t, l⟩ := h.ex
  ⟨fun _ _ => h.nil _ _, _, (k.sph.twist L).comp t, fun i s n a m => (congrArg (g _) (k.chainMap_of₂ m)).trans (l _ _ (by simpa) _ (k.sub i s n a m))⟩

end SphCo
end

structure Spherical (F : Fam p V A) (X : MeanDiagram p C) (L : OrientedSphereDiagram p J) (n : ℕ) (c : ∀ j, List V → A j → C j) : Prop extends F.IsCocycle X.toDg n c where
  sph : Sph (𝟭 J) F.lift (L • X.lift) (-n) fun j => F.ev n c j

variable {X : MeanDiagram p C} {Y : MeanDiagram p D} {L L' : OrientedSphereDiagram p J} {n : ℕ} {c c' : ∀ j, List V → A j → C j}

omit [StableData p] [Stable p] in
theorem isCocycle_of_isMap {X : Dg C} {g : ∀ j, F.FamilyChains j → C j} (h : IsMap (𝟭 J) F.cx (X.cx p) (-n) g)
    (k : ∀ j s, s.length = n + 1 → ∀ a ∈ F.sub j s, g j (F.of j s a) = c j s a) : F.IsCocycle X n c ∧ ∀ j x, g j x = F.ev n c j x := by
  have co : F.IsCochain X n c := by
    refine ⟨fun j s l a ha b hb => ?_, fun j s l a m z => ?_, fun φ s l a m => ?_⟩
    · rw [← k j s l _ (add_mem ha hb), of_add ha hb, ← k j s l a ha, ← k j s l b hb]; exact h.add _ _ _
    · rw [← k j s l a m, of_null z]; exact h.map_zero _
    · rw [← k _ s l a m, ← k _ _ (by simpa) _ (F.sub_act φ s (List.ne_nil_of_length_eq_add_one l) a m), ← push_of φ m]; exact h.nat _ _
  have e (j) : ∀ x, g j x = F.ev n c j x := ext _ _ (h.add j) (by simp) fun s _ a m => by
    rw [co.ev_of m]
    split_ifs with l
    exacts [k j s l a m, (Dg.mem_complex_degree_iff.1 (h.deg j (Sys.of_mem (n := s.length - 1) (by simp)))).resolve_left (by omega)]
  exact ⟨⟨co, fun j s l a m => (((h.comm j _).trans (e j _)).trans ((co.ev_d m).trans (if_pos l))).symm⟩, e⟩

namespace Spherical

theorem of_sph {g : ∀ j, F.FamilyChains j → C j} (h : Sph (𝟭 J) F.lift (L • X.lift) (-n) g)
    (k : ∀ j s, s.length = n + 1 → ∀ a ∈ F.sub j s, g j (F.of j s a) = c j s a) : F.Spherical X L n c :=
  let ⟨a, b⟩ := isCocycle_of_isMap h.isMap k; ⟨a, h.congr b⟩

theorem of_mean (h : F.IsCocycle X.toDg 0 c)
    (me : ∀ j x (v : Fin p → A j), (∀ k, v k ∈ F.sub j [x]) → c j [x] (mean v) = mean fun k => c j [x] (v k)) : F.Spherical X 1 0 c := by
  choose v hv using fun x : F.El => List.exists_mem_of_ne_nil _ x.ne
  have S (x : F.El) : F.sub x.j x.l ≤ F.sub x.j [v x] := F.sub_anti _ (by simp) (by simp [hv])
  have E {j s a x y} (m : a ∈ F.sub j s) (hx : x ∈ s) (hy : y ∈ s) : c j [x] a = c j [y] a := by
    simpa [cob_cons, sub_eq_zero] using h.closed j [y, x] rfl a (F.sub_anti j (by simp) (by simp [hx, hy]) m)
  obtain ⟨g, sg, hg⟩ := F.exists_stalks_sph F.pr X (fun x => c x.j [v x]) (fun x a ha b hb => h.add _ _ rfl a (S x ha) b (S x hb))
    (fun x a m z => h.null _ _ rfl a (S x m) (F.null_anti _ (by simp) (by simp [hv]) z))
    (fun x y φ a m => (E (F.sub_act φ.1 _ x.ne a m) (φ.2 (hv y)) (List.mem_map_of_mem (hv x))).trans (h.nat φ.1 [v x] rfl a (S x m)))
    fun x u m => me _ _ u fun k => S x (m k)
  refine ⟨h, ?_⟩
  rw [one_smul]
  refine F.isKan_inc.sph F.inc_sph h.isMap (sg.congr fun x => ext (g x) (fun z => F.ev 0 c _ (F.inc x z)) (by simp) (by simp) fun s n a m => ?_)
  rw [hg x s a m, F.inc_of m, h.ev_of (F.star_right n m)]
  refine ite_congr rfl (fun l => ?_) fun _ => rfl
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
  exact E m (by simp [hv]) (by simp)

variable (h : F.Spherical X L n c)
include h

theorem ev_eq {j s a} (l : s.length = n + 1) (m : a ∈ F.sub j s) : F.ev n c j (F.of j s a) = c j s a := (h.ev_of m).trans (if_pos l)

theorem congr (k : ∀ j s, s.length = n + 1 → ∀ a ∈ F.sub j s, c j s a = c' j s a) : F.Spherical X L n c' :=
  of_sph h.sph fun j s l a m => (h.ev_eq l m).trans (k j s l a m)

theorem plus (k : F.Spherical X L n c') : F.Spherical X L n fun j s a => c j s a + c' j s a :=
  of_sph (h.sph.plus k.sph) fun j _ l _ m => congrArg₂ (fun x y : C j => x + y) (h.ev_eq l m) (k.ev_eq l m)

theorem smul (r : ZMod p) : F.Spherical X L n fun j s a => r • c j s a :=
  of_sph (h.sph.smul r) fun j _ l _ m => congrArg (fun x : C j => r • x) (h.ev_eq l m)

theorem post {g : ∀ j, C j → D j} (k : Sph (𝟭 J) X.lift (L' • Y.lift) 0 g) : F.Spherical Y (L * L') n fun j s a => g j (c j s a) :=
  of_sph (g := fun j x => g j (F.ev n c j x)) (by rw [mul_smul]; exact h.sph.post (k.twist' L)) fun j _ l _ m => congrArg (g j) (h.ev_eq l m)

theorem map (g : ∀ j, C j → D j) (add : ∀ j x y, g j (x + y) = g j x + g j y) (nat : ∀ {i j} (φ : i ⟶ j) x, g j (X.map φ x) = Y.map φ (g i x))
    (m : ∀ j, IsMean p (g j)) : F.Spherical Y L n fun j s a => g j (c j s a) :=
  mul_one L ▸ h.post (L' := 1) (by rw [one_smul]; exact X.sph Y (𝟭 J) g add nat m)

theorem pull (k : E.Hom F w π f) : E.Spherical (X.comap w) (OrientedSphereDiagram.comap w L) n fun i s a => c _ (s.map π) (f i s a) := by
  refine of_sph (g := fun i x => F.ev n c _ (k.ch i x)) ?_ fun i s l a m => ?_
  · rw [← X.comap_lift]
    exact X.lift.comap_smul L w ▸ sph_comap_iff.2 (k.sph.post h.sph (zero_add _))
  · rw [k.chainMap_of₂ m, h.ev_eq (by simpa) (k.sub i s (List.ne_nil_of_length_eq_add_one l) a m)]

theorem pull' {E : Fam p W D} {f : ∀ j, List W → D j → A j} (k : E.Hom F (𝟭 J) π f) : E.Spherical X L n fun j s a => c j (s.map π) (f j s a) :=
  OrientedSphereDiagram.comap_id L ▸ h.pull k

end Spherical

theorem Spherical.of_pull {E : Fam p W D} {f : ∀ j, List W → D j → A j} (k : E.Hom F (𝟭 J) π f) (q : ∀ j, IsQuasiIsomorphism (k.ch j)) (co : F.IsCocycle X.toDg n c)
    (h : E.Spherical X L n fun j s a => c j (s.map π) (f j s a)) : F.Spherical X L n c :=
  ⟨co, k.sph.cancel_source (n := -n) q co.isMap (h.sph.congr fun j => ext (M := C j) _ (fun x => F.ev n c j (k.ch j x)) (by simp)
    (F.ev n c j ∘ₗ k.ch j).map_add fun s z a m => by
    rw [h.ev_of m, k.chainMap_of₂ m]; exact ((co.ev_of (k.sub j s z a m)).trans (by rw [List.length_map]; rfl)).symm)⟩

theorem IsCochain.spherical (h : F.IsCochain X.toDg n c) : F.Spherical X L (n + 1) fun j s a => cob (c j · a) s :=
  .of_sph (g := fun j x => F.ev n c j (d x)) (Null.sph ⟨fun j => F.ev n c j, by simpa using h.isNat, fun _ _ => (zero_add _).symm⟩)
    fun _ _ l _ m => (h.ev_d m).trans (if_pos l)

theorem Spherical.of_cob {b} (h : F.Spherical X L (n + 1) c) (hb : F.IsCochain X.toDg n b)
    (k : ∀ j s, s.length = n + 2 → ∀ a ∈ F.sub j s, c' j s a - c j s a = cob (b j · a) s) : F.Spherical X L (n + 1) c' :=
  (h.plus hb.spherical).congr fun j s l a m => by rw [← k j s l a m, add_sub_cancel]

theorem bar_sph (T : Act J V) (X : MeanDiagram p C) : Sph (𝟭 J) (bar T X).lift X.lift 0 fun j => (bar T X).ev 0 (fun _ _ a => a) j :=
  one_smul (OrientedSphereDiagram p J) X.lift ▸ (Spherical.of_mean (bar_isCocycle T X) fun _ _ _ _ => rfl).sph

theorem spherical_of_sph (T : Act J V) {g : ∀ j, C j → D j} (h : Sph (𝟭 J) X.lift (L • Y.lift) 0 g) : (bar T X).Spherical Y L 0 fun j _ => g j :=
  one_mul L ▸ (Spherical.of_mean (bar_isCocycle T X) fun _ _ _ _ => rfl).post h

theorem spherical_zero_iff [v : Nonempty V] {T : Act J V} {g : ∀ j, C j → D j} :
    (bar T X).Spherical Y L 0 (fun j _ => g j) ↔ Sph (𝟭 J) X.lift (L • Y.lift) 0 g := by
  refine ⟨fun h => ?_, spherical_of_sph T⟩
  have m : IsMap (𝟭 J) X.cx Y.cx 0 g := Dg.isMap (u := 𝟭 J) g (fun j a b => h.add j [v.some] rfl a trivial b trivial) fun φ a => h.nat φ [v.some] rfl a trivial
  refine (bar_sph T X).cancel_source (n := 0) (bar_quasiIso T X) m (h.sph.congr fun j x => Eq.symm ?_)
  exact (isCocycle_of_isMap (n := 0) ((bar_sph T X).isMap.comp m) fun j s l a k => congrArg (g j) (((bar_isCocycle T X).ev_of k).trans (if_pos l))).2 j x

theorem spherical_vertices_iff [v : Nonempty W] {T : Act J V} {U : Act J W} (π : W → V) (act : ∀ {i j} (φ : i ⟶ j) x, π (U.act φ x) = T.act φ (π x))
    {c} (co : (bar T X).IsCocycle Y.toDg n c) : (bar U X).Spherical Y L n (fun j s => c j (s.map π)) ↔ (bar T X).Spherical Y L n c := by
  have k : (bar U X).Hom (bar T X) (𝟭 J) π fun _ _ a => a := .strict _ act (by simp) (by simp) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id
  have := v.map π
  refine ⟨.of_pull k (fun j => k.isMap.quasiIso_of_comp_of_quasiIso (bar_sph T X).isMap ?_ (bar_quasiIso T X j)) co, fun h => h.pull' k⟩
  have e := (isCocycle_of_isMap (n := 0) (c := fun _ _ a => a) (k.isMap.comp (bar_sph T X).isMap) fun j s l a m => by
    rw [k.chainMap_of₂ m]; exact ((bar_isCocycle T X).ev_of trivial).trans (if_pos (by simpa))).2 j
  exact (funext e).symm ▸ bar_quasiIso U X j

end Fam
end ArtinAllFields.SphereSpectrum
