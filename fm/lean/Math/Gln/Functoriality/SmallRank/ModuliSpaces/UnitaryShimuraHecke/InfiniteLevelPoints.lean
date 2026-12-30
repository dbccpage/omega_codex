import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
structure Hy : Prop where
  se : ShEx
  hm : HeckeMap
  gf : GenFib
  gs : GenSmooth
  gl : Glue
  rc : RelCalc
  ac : Act
  en : Entry
  lc : LevelStructureCalculus
  bd : PELDatumDictionary
  tc : TowerPointCalculus
  ue : UniformisationExists₂
  ui : UnIff
  um : CMPointsAlgebraic

variable (c : UnitaryAlgebraSetting) (H : Hy)
abbrev s0 : 𝓞 c.k →+* c.k := algebraMap _ _
theorem s0_inj : Function.Injective (s0 c) := FaithfulSMul.algebraMap_injective _ _
abbrev φk : c.k →+* Qb := algebraMap c.k Qb
abbrev AlgebraicInfiniteLevelPoint : Type 1 := InfiniteLevelPoint₂ c.D (sQ c.k)
def ChosenShimuraModel (i : Lev c.D) : Sh i (s0 c) := Classical.choice (HeckeMaps.nonempty_shimuraModel H.se (s0_inj c) i)
variable {c}
theorem un0 : IsUnit ((sQ c.k) c.D.dis) := HeckeMaps.isUnit_comp_discriminant (s0_inj c) (φk c)
section
include H
theorem r_refl (p : AlgebraicInfiniteLevelPoint c) : Rel 1 p p := (H.rc c.k c.D Qb (sQ c.k)).1 p
theorem r_trans {δ δ' : c.D.G} {p p' p'' : AlgebraicInfiniteLevelPoint c} (h : Rel δ p p') (h' : Rel δ' p' p'') : Rel (δ * δ') p p'' :=
  (H.rc c.k c.D Qb (sQ c.k)).2.1 _ _ _ _ _ h h'
theorem r_inv {δ : c.D.G} {p p' : AlgebraicInfiniteLevelPoint c} (h : Rel δ p p') : Rel δ⁻¹ p' p :=
  (H.rc c.k c.D Qb (sQ c.k)).2.2.1 _ _ _ h
theorem r_free (i : Lev c.D) {a : c.D.G} {p : AlgebraicInfiniteLevelPoint c} (ha : a ∈ i.K) (h : Rel a p p) : a = 1 :=
  (H.rc c.k c.D Qb (sQ c.k)).2.2.2.2.2 i a p ha h
theorem r_ex (p : AlgebraicInfiniteLevelPoint c) (δ : c.D.G) : ∃ p', Rel δ p p' := H.ac c.k c.D Qb (sQ c.k) p δ un0
theorem levelImage_iso_iff {i : Lev c.D} {p p' : AlgebraicInfiniteLevelPoint c} {u u' : NaiveModuliObject₂ i Qb} (h : IsImageAtLevel₂ i p u) (h' : IsImageAtLevel₂ i p' u') :
    u.Iso u' ↔ ∃ a ∈ i.K, Rel a p p' := (H.lc c.k c.D Qb (sQ c.k) i un0).2.2 p p' u u' h h'
theorem lift' (i : Lev c.D) (p : AlgebraicInfiniteLevelPoint c) :
    ∃ (u : NaiveModuliObject₂ i Qb) (x : Sp Qb ⟶ (ChosenShimuraModel c H i).X), IsImageAtLevel₂ i p u ∧ x ≫ (ChosenShimuraModel c H i).c = (ChosenShimuraModel c H i).pt (φk c) u :=
  HeckeMaps.lift _ (s0_inj c) H.lc H.en (φk c) p
end
def FiniteLevelPoint (p : AlgebraicInfiniteLevelPoint c) (i : Lev c.D) : UnitarySimilitudeShimura.Pts (ChosenShimuraModel c H i).f (φk c) :=
  ⟨(lift' H i p).choose_spec.choose,
    HeckeMaps.ovr _ _ _ _ (lift' H i p).choose_spec.choose_spec.2⟩
theorem finiteLevelPoint_spec (p : AlgebraicInfiniteLevelPoint c) (i : Lev c.D) :
    ∃ u : NaiveModuliObject₂ i Qb, IsImageAtLevel₂ i p u ∧ (FiniteLevelPoint H p i).1 ≫ (ChosenShimuraModel c H i).c = (ChosenShimuraModel c H i).pt (φk c) u :=
  ⟨_, (lift' H i p).choose_spec.choose_spec⟩
theorem finiteLevelPoint_eq_iff {p p' : AlgebraicInfiniteLevelPoint c} {i : Lev c.D} : FiniteLevelPoint H p i = FiniteLevelPoint H p' i ↔ ∃ a ∈ i.K, Rel a p p' := by
  obtain ⟨u, h1, h2⟩ := finiteLevelPoint_spec H p i
  obtain ⟨u', h3, h4⟩ := finiteLevelPoint_spec H p' i
  have := HeckeMaps.mono_c (ChosenShimuraModel c H i)
  rw [← levelImage_iso_iff H h1 h3, ← (ChosenShimuraModel c H i).pt_iff (φk c) u u', ← h2, ← h4]
  constructor
  · intro e; rw [e]
  · intro e; exact Subtype.ext ((cancel_mono _).1 e)
theorem eq_finiteLevelPoint {p : AlgebraicInfiniteLevelPoint c} {i : Lev c.D} {u : NaiveModuliObject₂ i Qb} {x : Sp Qb ⟶ (ChosenShimuraModel c H i).X} (hu : IsImageAtLevel₂ i p u)
    (hx : x ≫ (ChosenShimuraModel c H i).c = (ChosenShimuraModel c H i).pt (φk c) u) : x = (FiniteLevelPoint H p i).1 := by
  obtain ⟨u', h1, h2⟩ := finiteLevelPoint_spec H p i
  have := HeckeMaps.mono_c (ChosenShimuraModel c H i)
  have e : u.Iso u' := (levelImage_iso_iff H hu h1).2 ⟨1, one_mem _, r_refl H p⟩
  rw [← cancel_mono (ChosenShimuraModel c H i).c, hx, h2]
  exact ((ChosenShimuraModel c H i).pt_iff (φk c) u u').2 e

variable (c) in
def i0 : Lev c.D := ⟨3, 4, 0, 1, Fin.elim0, by norm_num, by norm_num, one_pos, fun s => s.elim0⟩
def iy (y : c.D.V) : Lev c.D :=
  ⟨3, 4, 1, (c.D.tors y).choose, fun _ => y, by norm_num, by norm_num, (c.D.tors y).choose_spec.1,
    fun _ => (c.D.tors y).choose_spec.2⟩
theorem mem_baseLevel_subgroup (y : c.D.V) {a : c.D.G} (h : a ∈ (iy y).K) : a ∈ (i0 c).K := ⟨h.1, h.2.1, fun s => s.elim0⟩

def PtT : Type := Set.range (fun (p : AlgebraicInfiniteLevelPoint c) (i : Lev c.D) => FiniteLevelPoint H p i)
def cls (p : AlgebraicInfiniteLevelPoint c) : PtT (c := c) H := ⟨fun i => FiniteLevelPoint H p i, p, rfl⟩
theorem cls_eq {p p' : AlgebraicInfiniteLevelPoint c} : cls H p = cls H p' ↔ Rel 1 p p' := by
  constructor
  · intro e
    have e' : ∀ i, FiniteLevelPoint H p i = FiniteLevelPoint H p' i := fun i => congrFun (congrArg Subtype.val e) i
    obtain ⟨a, ha, hr⟩ := (finiteLevelPoint_eq_iff H).1 (e' (i0 c))
    suffices a = 1 by rwa [this] at hr
    refine c.D.G_faith a fun y => ?_
    obtain ⟨b, hb, hr'⟩ := (finiteLevelPoint_eq_iff H).1 (e' (iy y))
    have h1 : b * a⁻¹ = 1 := r_free H (i0 c) (mul_mem (mem_baseLevel_subgroup y hb) (inv_mem ha)) (r_trans H hr' (r_inv H hr))
    have h2 : b = a := mul_inv_eq_one.1 h1
    rw [← h2]; exact hb.2.2 (show Fin (iy y).r from (0 : Fin 1))
  · intro h
    exact Subtype.ext (funext fun i => (finiteLevelPoint_eq_iff H).2 ⟨1, one_mem _, h⟩)
def rep (P : PtT (c := c) H) : AlgebraicInfiniteLevelPoint c := P.2.choose
theorem cls_rep (P : PtT (c := c) H) : cls H (rep H P) = P := Subtype.ext P.2.choose_spec
theorem cls_surj : Function.Surjective (cls (c := c) H) := fun P => ⟨_, cls_rep H P⟩
def infiniteLevelAction (P : PtT (c := c) H) (δ : c.D.G) : PtT (c := c) H := cls H (r_ex H (rep H P) δ).choose
theorem rel_iff (p p' : AlgebraicInfiniteLevelPoint c) (δ : c.D.G) : cls H p' = infiniteLevelAction H (cls H p) δ ↔ Rel δ p p' := by
  have h0 : Rel 1 p (rep H (cls H p)) := (cls_eq H).1 (cls_rep H _).symm
  have h1 := (r_ex H (rep H (cls H p)) δ).choose_spec
  set q := (r_ex H (rep H (cls H p)) δ).choose
  show cls H p' = cls H q ↔ _
  rw [cls_eq]
  constructor
  · intro h
    have := r_trans H (r_trans H h0 h1) (r_inv H h)
    simpa using this
  · intro h
    have := r_trans H (r_trans H (r_inv H h) h0) h1
    simpa using this
theorem act_cls {p q : AlgebraicInfiniteLevelPoint c} {δ : c.D.G} (h : Rel δ p q) : infiniteLevelAction H (cls H p) δ = cls H q :=
  ((rel_iff H p q δ).2 h).symm
theorem infiniteLevelAction_one (P : PtT (c := c) H) : infiniteLevelAction H P 1 = P := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  exact act_cls H (r_refl H p)
theorem infiniteLevelAction_mul (P : PtT (c := c) H) (δ δ' : c.D.G) : infiniteLevelAction H P (δ * δ') = infiniteLevelAction H (infiniteLevelAction H P δ) δ' := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  obtain ⟨q, hq⟩ := r_ex H p δ
  obtain ⟨r, hr⟩ := r_ex H q δ'
  rw [act_cls H hq, act_cls H hr, act_cls H (r_trans H hq hr)]
end Tw
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {c : UnitaryAlgebraSetting} (H : Hy)
section
include H
theorem proper' {i : Lev c.D} (S : Sh i (s0 c)) : IsProper S.f := by
  obtain ⟨m, j, hj, e⟩ := H.gf c c.k (s0 c) (s0_inj c) i S
  rw [← e]
  infer_instance
theorem hm' {i j : Lev c.D} (S : Sh i (s0 c)) (S' : Sh j (s0 c)) {δ : c.D.G}
    (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) :
    ∃ a, IsHeckeMap₂ S S' δ a ∧ IsFinite a ∧ Etale a ∧ Surjective a ∧ ∀ a', IsHeckeMap₂ S S' δ a' → a' = a :=
  H.hm c.k c.D c.k (s0 c) (s0_inj c) (fun _ S => proper' H S) i j δ S S' hc
theorem isHeckeMap_id₂ {i : Lev c.D} (S : Sh i (s0 c)) {δ : c.D.G} (hδ : δ ∈ i.K) :
    IsHeckeMap₂ S S δ (𝟙 _) := by
  refine ⟨Category.id_comp _, fun Ω _ _ _ s p p' u u' x hr hu hu' hx => ?_⟩
  have h1 : u.Iso u' := ((H.lc c.k c.D Ω (s.comp (s0 c)) i (HeckeMaps.isUnit_comp_discriminant (s0_inj c) s)).2.2 p p' u u' hu hu').2
    ⟨δ, hδ, hr⟩
  rw [Category.id_comp, hx]
  exact (S.pt_iff s u u').2 h1
theorem exists_iso_isHeckeMap₂ {i j : Lev c.D} (S : Sh i (s0 c)) (S' : Sh j (s0 c)) {δ : c.D.G}
    (c1 : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) (c2 : ∀ a ∈ j.K, δ * a * δ⁻¹ ∈ i.K) :
    ∃ e : S.X ≅ S'.X, IsHeckeMap₂ S S' δ e.hom := by
  obtain ⟨a, ha, -⟩ := hm' H S S' c1
  obtain ⟨b, hb, -⟩ := hm' H S' S (δ := δ⁻¹) (by simpa using c2)
  have h1 := HeckeMaps.comp (s0_inj c) H.en H.ac H.rc ha hb
  have h2 := HeckeMaps.comp (s0_inj c) H.en H.ac H.rc hb ha
  rw [mul_inv_cancel] at h1
  rw [inv_mul_cancel] at h2
  have e1 : a ≫ b = 𝟙 _ := HeckeMaps.uniq (s0_inj c) H.lc H.en H.ac H.gl (proper' H S) (proper' H S) h1
    (isHeckeMap_id₂ H S (one_mem _))
  have e2 : b ≫ a = 𝟙 _ := HeckeMaps.uniq (s0_inj c) H.lc H.en H.ac H.gl (proper' H S') (proper' H S') h2
    (isHeckeMap_id₂ H S' (one_mem _))
  exact ⟨⟨a, b, e1, e2⟩, ha⟩
end
def hk (i j : Lev c.D) (δ : c.D.G) (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) : (ChosenShimuraModel c H i).X ⟶ (ChosenShimuraModel c H j).X :=
  (hm' H (ChosenShimuraModel c H i) (ChosenShimuraModel c H j) hc).choose
theorem heckeMap_spec₂ (i j : Lev c.D) (δ : c.D.G) (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) :
    IsHeckeMap₂ (ChosenShimuraModel c H i) (ChosenShimuraModel c H j) δ (hk H i j δ hc) ∧ IsFinite (hk H i j δ hc) ∧ Etale (hk H i j δ hc) :=
  ⟨(hm' H _ _ hc).choose_spec.1, (hm' H _ _ hc).choose_spec.2.1, (hm' H _ _ hc).choose_spec.2.2.1⟩
theorem heckeMap_unique {i j : Lev c.D} {δ : c.D.G} (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K)
    {a : (ChosenShimuraModel c H i).X ⟶ (ChosenShimuraModel c H j).X} (h : IsHeckeMap₂ (ChosenShimuraModel c H i) (ChosenShimuraModel c H j) δ a) : a = hk H i j δ hc :=
  (hm' H _ _ hc).choose_spec.2.2.2.2 a h
theorem heckeMap_comp₂ {i j l : Lev c.D} {δ δ' δ'' : c.D.G} (e : δ * δ' = δ'')
    (h₁ : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) (h₂ : ∀ a ∈ j.K, δ'⁻¹ * a * δ' ∈ l.K)
    (h₃ : ∀ a ∈ i.K, δ''⁻¹ * a * δ'' ∈ l.K) : hk H i j δ h₁ ≫ hk H j l δ' h₂ = hk H i l δ'' h₃ := by
  subst e
  exact heckeMap_unique H h₃ (HeckeMaps.comp (s0_inj c) H.en H.ac H.rc (heckeMap_spec₂ H _ _ _ h₁).1 (heckeMap_spec₂ H _ _ _ h₂).1)
theorem hk_mem {i : Lev c.D} {δ : c.D.G} (hδ : δ ∈ i.K) (h₁ : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ i.K) :
    hk H i i δ h₁ = 𝟙 _ := (heckeMap_unique H h₁ (isHeckeMap_id₂ H _ hδ)).symm
theorem finiteLevelPoint_comp_heckeMap {i j : Lev c.D} {δ : c.D.G} (hc : ∀ a ∈ i.K, δ⁻¹ * a * δ ∈ j.K) {p q : AlgebraicInfiniteLevelPoint c} (hr : Rel δ p q) :
    (FiniteLevelPoint H p i).1 ≫ hk H i j δ hc = (FiniteLevelPoint H q j).1 := by
  obtain ⟨u, hu, hx⟩ := finiteLevelPoint_spec H p i
  obtain ⟨u', hu', -⟩ := finiteLevelPoint_spec H q j
  have := (heckeMap_spec₂ H i j δ hc).1.2 Qb (φk c) p q u u' _ hr hu hu' hx
  exact eq_finiteLevelPoint H hu' (by simpa only [Category.assoc] using this)
theorem finiteLevelPoint_surjective {i : Lev c.D} (x : UnitarySimilitudeShimura.Pts (ChosenShimuraModel c H i).f (φk c)) : ∃ p, FiniteLevelPoint H p i = x := by
  obtain ⟨u, p, hu, hp⟩ := HeckeMaps.pts (ChosenShimuraModel c H i) (s0_inj c) H.lc (φk c) x.1 x.2
  exact ⟨p, Subtype.ext (eq_finiteLevelPoint H hp hu.symm).symm⟩
end Tw
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {c : UnitaryAlgebraSetting} (H : Hy)
abbrev GG (c : UnitaryAlgebraSetting) : Type := UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C
theorem mem_levelSubgroup_iff₂ {i : Lev c.D} {x : GG c} : x ∈ c.b.K i ↔ c.b.eG.symm x ∈ i.K := Subgroup.mem_map_equiv
theorem mem_bK' {i : Lev c.D} {a : c.D.G} : c.b.eG a ∈ c.b.K i ↔ a ∈ i.K := by simp [mem_levelSubgroup_iff₂]
variable (c) in
def SmP (K : Subgroup (GG c)) : Prop := ∃ (i : Lev c.D) (h : GG c), K = cj h (c.b.K i)
theorem conjSubgroup_one₂ {G : Type} [Group G] (K : Subgroup G) : cj 1 K = K := by
  ext a; simp
theorem conjSubgroup_conjSubgroup₂ {G : Type} [Group G] (g h : G) (K : Subgroup G) : cj g (cj h K) = cj (g * h) K := by
  ext a; simp only [mem_conjSubgroup_iff₉, mul_inv_rev]
  rw [show h⁻¹ * (g⁻¹ * a * g) * h = h⁻¹ * g⁻¹ * a * (g * h) by group]
theorem small_levelSubgroup (i : Lev c.D) : SmP c (c.b.K i) := ⟨i, 1, (conjSubgroup_one₂ _).symm⟩
theorem small_conj₂ (K : Subgroup (GG c)) (g : GG c) (h : SmP c K) : SmP c (K.map (MulAut.conj g).toMonoidHom) := by
  obtain ⟨i, a, rfl⟩ := h
  exact ⟨i, g * a, conjSubgroup_conjSubgroup₂ g a _⟩
def ch (K : Subgroup (GG c)) : Lev c.D × GG c :=
  if h : SmP c K then (h.choose, h.choose_spec.choose) else (i0 c, 1)
abbrev lv (K : Subgroup (GG c)) : Lev c.D := (ch K).1
abbrev hh (K : Subgroup (GG c)) : GG c := (ch K).2
theorem eq_conjSubgroup_levelSubgroup {K : Subgroup (GG c)} (h : SmP c K) : K = cj (hh K) (c.b.K (lv K)) := by
  simp only [lv, hh, ch, dif_pos h]
  exact h.choose_spec.choose_spec
theorem mem_K {K : Subgroup (GG c)} (h : SmP c K) {a : GG c} : a ∈ K ↔ (hh K)⁻¹ * a * hh K ∈ c.b.K (lv K) :=
  (SetLike.ext_iff.1 (eq_conjSubgroup_levelSubgroup h) a).trans mem_conjSubgroup_iff₉
def dt (g : GG c) (K' K : Subgroup (GG c)) : c.D.G := c.b.eG.symm ((hh K')⁻¹ * g * hh K)
theorem eG_transitionElement (g : GG c) (K' K : Subgroup (GG c)) : c.b.eG (dt g K' K) = (hh K')⁻¹ * g * hh K := by simp [dt]
theorem transitionElement_conj_mem₂ {g : GG c} {K' K : Subgroup (GG c)} (h₁ : SmP c K') (h₂ : SmP c K)
    (h₃ : ∀ a ∈ K', g⁻¹ * a * g ∈ K) : ∀ a ∈ (lv K').K, (dt g K' K)⁻¹ * a * dt g K' K ∈ (lv K).K := by
  intro a ha
  rw [← mem_bK', map_mul, map_mul, map_inv, eG_transitionElement]
  have m1 : hh K' * c.b.eG a * (hh K')⁻¹ ∈ K' := (mem_K h₁).2 (by simpa [mul_assoc] using mem_bK'.2 ha)
  have m3 := (mem_K h₂).1 (h₃ _ m1)
  convert m3 using 1
  group
theorem transitionElement_mul₂ (g g' : GG c) (K'' K' K : Subgroup (GG c)) : dt g K'' K' * dt g' K' K = dt (g * g') K'' K := by
  apply c.b.eG.injective
  rw [map_mul, eG_transitionElement, eG_transitionElement, eG_transitionElement]
  group
theorem transitionElement_mem₂ {g : GG c} {K : Subgroup (GG c)} (h : SmP c K) (hg : g ∈ K) : dt g K K ∈ (lv K).K := by
  rw [← mem_bK', eG_transitionElement]
  exact (mem_K h).1 hg

def act (P : PtT (c := c) H) (g : GG c) : PtT (c := c) H := infiniteLevelAction H P (c.b.eG.symm g)
theorem act_one (P : PtT (c := c) H) : act H P 1 = P := by rw [act, map_one, infiniteLevelAction_one]
theorem act_mul (P : PtT (c := c) H) (g h : GG c) : act H P (g * h) = act H (act H P g) h := by
  rw [act, map_mul, infiniteLevelAction_mul]; rfl
theorem act_inv (P : PtT (c := c) H) (h : GG c) : act H (act H P h⁻¹) h = P := by
  rw [← act_mul, inv_mul_cancel, act_one]
theorem act_inv' (P : PtT (c := c) H) (h : GG c) : act H (act H P h) h⁻¹ = P := by
  rw [← act_mul, mul_inv_cancel, act_one]
def pt (K : Subgroup (GG c)) (P : PtT (c := c) H) : UnitarySimilitudeShimura.Pts (ChosenShimuraModel c H (lv K)).f (φk c) := (act H P (hh K)).1 (lv K)
theorem pt_cls {K : Subgroup (GG c)} {P : PtT (c := c) H} {p : AlgebraicInfiniteLevelPoint c} (e : cls H p = act H P (hh K)) :
    pt H K P = FiniteLevelPoint H p (lv K) := by
  rw [pt, ← e]; rfl
theorem rel_act (p p' : AlgebraicInfiniteLevelPoint c) (g : GG c) : cls H p' = act H (cls H p) g ↔ Rel (c.b.eG.symm g) p p' :=
  rel_iff H p p' _
end Tw
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {c : UnitaryAlgebraSetting} (H : Hy)

theorem tg : IsTopologicalGroup (GG c) := by
  have : IsModuleTopology (Ad c.k) (Ad c.k ⊗[c.k] c.B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing (Ad c.k) (Ad c.k ⊗[c.k] c.B)
  infer_instance
theorem conjSubgroup_isOpen {U : Subgroup (GG c)} (h : GG c) (hU : IsOpen (U : Set (GG c))) :
    IsOpen (cj h U : Set (GG c)) := by
  have := tg (c := c)
  have e : (cj h U : Set (GG c)) = (fun a => h⁻¹ * a * h) ⁻¹' (U : Set (GG c)) := by
    ext a; exact mem_conjSubgroup_iff₉
  rw [e]
  exact hU.preimage (by fun_prop)
theorem conjSubgroup_isCompact {U : Subgroup (GG c)} (h : GG c) (hU : IsCompact (U : Set (GG c))) :
    IsCompact (cj h U : Set (GG c)) := by
  have := tg (c := c)
  have e : (cj h U : Set (GG c)) = (fun a => h * a * h⁻¹) '' (U : Set (GG c)) := by
    ext a; simp [cj, MulAut.conj_apply]
  rw [e]
  exact hU.image (by fun_prop)
section
include H
theorem isOpen_and_isCompact_of_small (K : Subgroup (GG c)) (hK : SmP c K) : IsOpen (K : Set (GG c)) ∧ IsCompact (K : Set (GG c)) := by
  obtain ⟨i, h, rfl⟩ := hK
  have := (H.bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).1 i
  exact ⟨conjSubgroup_isOpen h this.1, conjSubgroup_isCompact h this.2⟩
theorem exists_small_normal_le_inf (K U : Subgroup (GG c)) (hK : SmP c K) (hU : IsOpen (U : Set (GG c))) :
    ∃ K' ≤ K ⊓ U, SmP c K' ∧ ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K' := by
  obtain ⟨i, h, rfl⟩ := hK
  obtain ⟨j, h1, h2⟩ := (H.bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.1 i (cj h⁻¹ U) (conjSubgroup_isOpen _ hU)
  refine ⟨cj h (c.b.K j), fun a ha => ?_, ⟨j, h, rfl⟩, fun a ha b hb => mem_conjSubgroup_iff₉.2 ?_⟩
  · have m := h1 (mem_conjSubgroup_iff₉.1 ha)
    refine ⟨mem_conjSubgroup_iff₉.2 m.1, ?_⟩
    have := mem_conjSubgroup_iff₉.1 m.2
    simpa [mul_assoc] using this
  · have ma := mem_levelSubgroup_iff₂.1 (mem_conjSubgroup_iff₉.1 ha)
    have mb := mem_levelSubgroup_iff₂.1 (mem_conjSubgroup_iff₉.1 hb)
    have := h2 _ ma.1 _ mb
    rw [← mem_bK'] at this
    convert this using 1
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
    group
end

theorem pt_surj' (K : Subgroup (GG c)) (x : UnitarySimilitudeShimura.Pts (ChosenShimuraModel c H (lv K)).f (φk c)) : ∃ P, pt H K P = x := by
  obtain ⟨p, hp⟩ := finiteLevelPoint_surjective H x
  exact ⟨act H (cls H p) (hh K)⁻¹, by rw [pt_cls H (act_inv H _ _).symm, hp]⟩

theorem pt_eq' (K : Subgroup (GG c)) (P P' : PtT (c := c) H) (hK : SmP c K) :
    pt H K P = pt H K P' ↔ ∃ a ∈ K, P' = act H P a := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K))
  obtain ⟨p', e'⟩ := cls_surj H (act H P' (hh K))
  rw [pt_cls H e, pt_cls H e', finiteLevelPoint_eq_iff]
  constructor
  · rintro ⟨a, ha, hr⟩
    refine ⟨hh K * c.b.eG a * (hh K)⁻¹, (mem_K hK).2 (by simpa [mul_assoc] using mem_bK'.2 ha), ?_⟩
    have h1 : cls H p' = act H (cls H p) (c.b.eG a) := (rel_act H p p' _).2 (by simpa using hr)
    rw [e, e', ← act_mul] at h1
    rw [← act_inv' H P' (hh K), h1, ← act_mul]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨c.b.eG.symm ((hh K)⁻¹ * a * hh K), mem_levelSubgroup_iff₂.1 ((mem_K hK).1 ha), ?_⟩
    refine (rel_act H p p' _).1 ?_
    rw [e, e', ← act_mul, ← act_mul]
    congr 1; group

theorem pt_free' (K : Subgroup (GG c)) (P : PtT (c := c) H) (a : GG c) (hK : SmP c K) (ha : a ∈ K)
    (hf : act H P a = P) : a = 1 := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K))
  have hr : Rel (c.b.eG.symm ((hh K)⁻¹ * a * hh K)) p p := by
    refine (rel_act H p p _).1 ?_
    rw [e, ← act_mul]
    have : hh K * ((hh K)⁻¹ * a * hh K) = a * hh K := by group
    rw [this, act_mul, hf]
  have h1 := r_free H (lv K) (mem_levelSubgroup_iff₂.1 ((mem_K hK).1 ha)) hr
  have h2 : (hh K)⁻¹ * a * hh K = 1 := by
    have := congrArg c.b.eG h1
    rwa [MulEquiv.apply_symm_apply, map_one] at this
  have h3 : a = hh K * ((hh K)⁻¹ * a * hh K) * (hh K)⁻¹ := by group
  rw [h3, h2]; group

theorem pt_t' (g : GG c) (K' K : Subgroup (GG c)) (h₁ : SmP c K') (h₂ : SmP c K)
    (h₃ : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (P : PtT (c := c) H) :
    (pt H K' P).1 ≫ hk H (lv K') (lv K) (dt g K' K) (transitionElement_conj_mem₂ h₁ h₂ h₃) = (pt H K (act H P g)).1 := by
  obtain ⟨p, e⟩ := cls_surj H (act H P (hh K'))
  obtain ⟨q, hr⟩ := r_ex H p (dt g K' K)
  have e' : cls H q = act H (act H P g) (hh K) := by
    have : cls H q = act H (cls H p) ((hh K')⁻¹ * g * hh K) := (rel_act H p q _).2 hr
    rw [this, e, ← act_mul, ← act_mul]
    congr 1; group
  rw [pt_cls H e, pt_cls H e']
  exact finiteLevelPoint_comp_heckeMap H _ hr
end Tw
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryShimuraModels
namespace Tw
variable {c : UnitaryAlgebraSetting} (H : Hy)
def UnT (P : PtT (c := c) H) (τ : UnitarySimilitudeShimura.Tri c.C c.I) : Prop :=
  ∃ (p : AlgebraicInfiniteLevelPoint c) (p' : c.ComplexInfiniteLevelPoint), cls H p = P ∧ InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
section
include H
theorem exists_complexPoint_baseChange (p : AlgebraicInfiniteLevelPoint c) : ∃ p' : c.ComplexInfiniteLevelPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' :=
  (H.tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) c.I.φ rfl un0).1 p
theorem rel_iff_rel_baseChange₂ {p q : AlgebraicInfiniteLevelPoint c} {p' q' : c.ComplexInfiniteLevelPoint} (δ : c.D.G) (h : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p') (h' : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ q q') :
    Rel δ p q ↔ Rel δ p' q' :=
  (H.tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) c.I.φ rfl un0).2.1 p q p' q' δ h h'
theorem towerUniformisation_exists (P : PtT (c := c) H) : ∃ τ, UnT H P τ := by
  obtain ⟨p, rfl⟩ := cls_surj H P
  obtain ⟨p', hp⟩ := exists_complexPoint_baseChange H p
  obtain ⟨τ, hτ⟩ := H.ue c p'
  exact ⟨τ, p, p', rfl, hp, hτ⟩
theorem towerUniformisation_iff (P : PtT (c := c) H) (τ) (P' : PtT (c := c) H) (τ') (δ : GG c) (h : UnT H P τ)
    (h' : UnT H P' τ') : P = act H P' δ ↔ ∃ γ lam, UnitarySimilitudeShimura.Tri.Hom τ τ' γ lam δ.1 := by
  obtain ⟨p, q, rfl, b, u⟩ := h
  obtain ⟨p', q', rfl, b', u'⟩ := h'
  have e := (H.ui c).1 q q' τ τ' (c.b.eG.symm δ) u u'
  rw [MulEquiv.apply_symm_apply] at e
  rw [← e, ← rel_iff_rel_baseChange₂ H _ b' b]
  exact rel_act H p' p δ
theorem towerUniformisation_hom (P : PtT (c := c) H) (τ τ') (γ lam) (h : UnT H P τ) (hh : UnitarySimilitudeShimura.Tri.Hom τ τ' γ lam 1) :
    UnT H P τ' := by
  obtain ⟨p, q, e, b, u⟩ := h
  exact ⟨p, q, e, b, (H.ui c).2.1 q τ τ' γ lam u hh⟩
theorem exists_uniformisation_of_cm₂ (τ : UnitarySimilitudeShimura.Tri c.C c.I) (γ lam δ) (h : UnitarySimilitudeShimura.Tri.Hom τ τ γ lam δ)
    (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) : ∃ P, UnT H P τ := by
  obtain ⟨p, p', b, u⟩ := H.um c τ γ lam δ h hd
  exact ⟨cls H p, p, p', rfl, b, u⟩
theorem towerUniformisation_cls_iff (p : AlgebraicInfiniteLevelPoint c) (τ) : UnT H (cls H p) τ ↔ ∃ p' : c.ComplexInfiniteLevelPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ := by
  constructor
  · rintro ⟨p₁, q, e, b, u⟩
    obtain ⟨p', hp⟩ := exists_complexPoint_baseChange H p
    exact ⟨p', hp, (H.ui c).2.2.1 q p' τ u ((rel_iff_rel_baseChange₂ H 1 b hp).1 ((cls_eq H).1 e))⟩
  · rintro ⟨p', b, u⟩
    exact ⟨p, p', rfl, b, u⟩
end

def TT : UnitarySimilitudeShimura.Tower c.C c.I where
  sm := SmP c
  small_isOpen_isCompact := isOpen_and_isCompact_of_small H
  sm_conj := small_conj₂
  small_cofinal := exists_small_normal_le_inf H
  S K := (ChosenShimuraModel c H (lv K)).X
  f K := (ChosenShimuraModel c H (lv K)).f
  sp K _ := ⟨H.gs c _ _, H.gf c c.k (s0 c) (s0_inj c) _ _⟩
  t g K' K h₁ h₂ h₃ := hk H _ _ (dt g K' K) (transitionElement_conj_mem₂ h₁ h₂ h₃)
  t_over g K' K h₁ h₂ h₃ := (heckeMap_spec₂ H _ _ _ _).1.1
  transition_finiteEtale₂ g K' K h₁ h₂ h₃ := ⟨(heckeMap_spec₂ H _ _ _ _).2.1, (heckeMap_spec₂ H _ _ _ _).2.2⟩
  t_comp g h K'' K' K h₀ h₁ h₂ h₃ h₄ h₅ := heckeMap_comp₂ H (transitionElement_mul₂ g h K'' K' K) _ _ _
  t_mem g K h₁ h₃ hg := hk_mem H (transitionElement_mem₂ h₁ hg) _
  Pt := PtT H
  act := act H
  act_one := act_one H
  act_mul := act_mul H
  pt K P := pt H K P
  pt_surj K _ := pt_surj' H K
  pt_eq K P P' hK := pt_eq' H K P P' hK
  pt_free K P a hK ha hf := pt_free' H K P a hK ha hf
  pt_t g K' K h₁ h₂ h₃ P := pt_t' H g K' K h₁ h₂ h₃ P
  Un := UnT H
  un_ex := towerUniformisation_exists H
  un_iff := towerUniformisation_iff H
  hom_property := towerUniformisation_hom H
  cmPoint_algebraic := exists_uniformisation_of_cm₂ H

theorem iso' (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)) :
    ∃ e : (TT H).S (c.b.K i) ≅ S.X, e.hom ≫ S.f = (TT H).f _ ∧ ∀ p u, IsImageAtLevel₂ i p u →
      ((TT H).pt (c.b.K i) (cls H p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u := by
  have hS := small_levelSubgroup (c := c) i
  set δ : c.D.G := c.b.eG.symm (hh (c.b.K i))⁻¹ with hδ
  have eδ : c.b.eG δ = (hh (c.b.K i))⁻¹ := by simp [hδ]
  have c1 : ∀ a ∈ (lv (c.b.K i)).K, δ⁻¹ * a * δ ∈ i.K := fun a ha => by
    rw [← mem_bK', map_mul, map_mul, map_inv, eδ, inv_inv]
    exact (mem_K hS).2 (by simpa [mul_assoc] using mem_bK'.2 ha)
  have c2 : ∀ a ∈ i.K, δ * a * δ⁻¹ ∈ (lv (c.b.K i)).K := fun a ha => by
    rw [← mem_bK', map_mul, map_mul, map_inv, eδ, inv_inv]
    exact (mem_K hS).1 (mem_bK'.2 ha)
  obtain ⟨e, he⟩ := exists_iso_isHeckeMap₂ H (ChosenShimuraModel c H (lv (c.b.K i))) S c1 c2
  refine ⟨e, he.1, fun p u hu => ?_⟩
  obtain ⟨p₁, hp₁⟩ := r_ex H p δ⁻¹
  have e' : cls H p₁ = act H (cls H p) (hh (c.b.K i)) := by
    refine (rel_act H p p₁ _).2 ?_
    have : c.b.eG.symm (hh (c.b.K i)) = δ⁻¹ := by simp [hδ]
    rwa [this]
  show (pt H (c.b.K i) (cls H p)).1 ≫ e.hom ≫ S.c = _
  rw [pt_cls H e']
  obtain ⟨u₁, a, b⟩ := finiteLevelPoint_spec H p₁ (lv (c.b.K i))
  have hr : Rel δ p₁ p := by simpa using r_inv H hp₁
  exact he.2 Qb (φk c) p₁ p u₁ u _ hr a hu b

def LL : ShimuraTowerIdentification₂ c (TT H) where
  cls := cls H
  surj := cls_surj H
  rel p p' δ := (rel_act H p p' _).trans (by simp)
  sm _ := Iff.rfl
  iso := iso' H
  un := towerUniformisation_cls_iff H
end Tw

theorem tower_exists (se : ShEx) (hm : HeckeMap) (gf : GenFib) (gs : GenSmooth) (gl : Glue) (rc : RelCalc)
    (ac : Act) (en : Entry) (lc : LevelStructureCalculus) (bd : PELDatumDictionary) (tc : TowerPointCalculus) (ue : UniformisationExists₂) (ui : UnIff) (um : CMPointsAlgebraic) :
    TowerEx := fun c =>
  have H : Tw.Hy := ⟨se, hm, gf, gs, gl, rc, ac, en, lc, bd, tc, ue, ui, um⟩
  ⟨Tw.TT H, ⟨Tw.LL H⟩⟩
end UnitaryShimuraModels
end
end
