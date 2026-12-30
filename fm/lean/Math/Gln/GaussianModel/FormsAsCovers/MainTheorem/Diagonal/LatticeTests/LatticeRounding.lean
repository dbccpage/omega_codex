import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.SpannedComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large GenericFibreTheory.Rational Rate.Roof Transport.Frame
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {ρ : B →+* Module.End R V}
  {ρ' : B →+* Module.End R W} {a : G}

variable (𝒜 ρ) in
abbrev amb : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun _ => .of R V) (fun _ _ x _ => ModuleCat.ofHom (ρ x)) (fun _ _ _ _ _ _ => by ext; simp)
  (fun _ _ => by ext; simp) fun _ _ _ _ _ _ _ _ => by ext; simp

variable (ρ ρ') in
def Commutes (φ : V →ₗ[R] W) : Prop := ∀ x v, φ (ρ x v) = ρ' x (φ v)

variable (𝒜) in
def Commutes.hom {φ} (h : Commutes ρ ρ' φ) : amb 𝒜 ρ ⟶ amb 𝒜 ρ' :=
  GrMod.homMk (fun _ => ModuleCat.ofHom φ) fun _ _ x m => by rw [GrMod.mk'_act m, GrMod.mk'_act m]; ext v; exact h x v

variable (𝔸 ρ) in
structure IsAmbient : Prop where
  good (a : G) : 𝔸.Good (amb 𝒜 ρ) a

theorem IsAmbient.of_form (y : Form 𝒜) (i : ∃ n : ℕ, y.x ^ n ∈ Ideal.span (.range 𝔸.x)) (b : Function.Bijective (ρ y.x)) : IsAmbient 𝔸 ρ := .mk fun a =>
  good_of_inverts y i (fun _ _ e => by
    rw [GrMod.mk'_act (by rw [← e, add_sub_cancel_right]; exact y.mem)]; exact (ConcreteCategory.isIso_iff_bijective _).2 b) a

variable (𝒜 ρ) in
def Keeps (N : G → Submodule R V) : Prop := ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → ∀ v ∈ N a, ρ x v ∈ N b

abbrev Keeps.mod {N} (h : Keeps 𝒜 ρ N) : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of R (N a)) (fun _ _ x m => ModuleCat.ofHom ((ρ x).restrict (h m)))
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ _ _ _ _ _ _ => by ext; simp

def Keeps.ι {N} (h : Keeps 𝒜 ρ N) : h.mod ⟶ amb 𝒜 ρ :=
  GrMod.homMk (fun a => ModuleCat.ofHom (N a).subtype) fun _ _ x m => by rw [GrMod.mk'_act m, GrMod.mk'_act m]; rfl

variable [BigLength R] {X Y Z : 𝔸.Large R}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem erank_eq {M N : ModuleCat.{0} R} (f : M ⟶ N) : erank f = 𝔤 f.hom.range ⊥ := (Grand.ParametrisedFamilies.gauge_bot _).symm

variable (𝔸 R) in
def Sec (a : G) : 𝔸.Large R ⥤ ModuleCat.{0} R := Row 𝔸 R a 0 ⋙ points R

instance : (Sec 𝔸 R a).Additive := by unfold Sec; infer_instance

def rng (f : X ⟶ Y) (a : G) := ((Sec 𝔸 R a).map f).hom.range

theorem rng_comp (f : X ⟶ Y) (g : Y ⟶ Z) : rng (f ≫ g) a = (rng f a).map ((Sec 𝔸 R a).map g).hom := by
  rw [rng, Functor.map_comp]; exact LinearMap.range_comp ..

theorem rng_comp_le (f : X ⟶ Y) (g : Y ⟶ Z) : rng (f ≫ g) a ≤ rng g a := (rng_comp f g).trans_le LinearMap.map_le_range

theorem rng_desc (f : X ⟶ Z) (g : Y ⟶ Z) : rng (biprod.desc f g) a ≤ rng f a ⊔ rng g a := by
  rw [biprod.desc_eq, rng, Functor.map_add]; exact (LinearMap.range_add_le ..).trans (sup_le_sup (rng_comp_le ..) (rng_comp_le ..))

theorem gauge_rng (f : X ⟶ Y) : 𝔤 (rng f a) ⊥ = hrank f a 0 := by
  rw [rng, ← erank_eq, hrank_eq, ← serreQuotientRank_map]; exact (serreQuotientRank_natIso (pointsIso R) _).symm

variable (𝔸 R) in
def toSec (a : G) : GrMod.eval 𝒜 _ a ⟶ 𝔸.of R ⋙ Sec 𝔸 R a := 𝔸.toH₀ R a ≫ Functor.whiskerLeft (HomologicalComplex.single _ (.up ℤ) 0)
  (Functor.whiskerLeft (𝔸.ComplexHypercohomology R a 0) (toPoints R) ≫ Functor.whiskerRight (rowIso 𝔸 R a 0).hom (points R))

variable (𝔸 ρ) in
def up (a : G) : V →ₗ[R] (Sec 𝔸 R a).obj ((𝔸.of R).obj (amb 𝒜 ρ)) := ((toSec 𝔸 R a).app (amb 𝒜 ρ)).hom

theorem null_of_isIso {M N : ModuleCat.{0} R} (f : M ⟶ N) (h : IsIso ((toQuot R).map f)) : 𝔤 f.hom.ker ⊥ = 0 ∧ 𝔤 ⊤ f.hom.range = 0 := by
  obtain ⟨k, c⟩ := (Serre.isIso_q _ f).1 h
  exact ⟨(Grand.ParametrisedFamilies.gauge_bot _).trans ((objectLength_congr (ModuleCat.kernelIsoKer f)).symm.trans k), by
    rw [← QuaternionForms.Gauge.top_bot_quotient, Grand.ParametrisedFamilies.gauge_bot]
    exact (objectLength_congr (Submodule.topEquiv.toModuleIso ≪≫ (ModuleCat.cokernelIsoRangeQuotient f).symm)).trans c⟩

theorem IsAmbient.null (h : IsAmbient 𝔸 ρ) (a) : 𝔤 (up 𝔸 ρ a).ker ⊥ = 0 ∧ 𝔤 ⊤ (up 𝔸 ρ a).range = 0 := null_of_isIso _ <| by
  have := (good_iff.1 (h.good a)).1
  simp only [toSec, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.map_comp]; infer_instance

theorem gauge_map {φ : V →ₗ[R] W} (z : 𝔤 φ.ker ⊥ = 0) (M N : Submodule R V) : 𝔤 (M.map φ) (N.map φ) = 𝔤 M N :=
  ((𝔤).map_le ..).antisymm <| by grw [(𝔤).map_map, (𝔤).triangle M (N ⊔ φ.ker) N, (𝔤).self_sup, (𝔤).anti_right (X := φ.ker) bot_le, z, add_zero]

theorem IsAmbient.gauge (h : IsAmbient 𝔸 ρ) (M N : Submodule R V) : 𝔤 (M.map (up 𝔸 ρ a)) (N.map (up 𝔸 ρ a)) = 𝔤 M N := gauge_map (h.null a).1 M N

theorem IsAmbient.gauge_bot (h : IsAmbient 𝔸 ρ) (M : Submodule R V) : 𝔤 (M.map (up 𝔸 ρ a)) ⊥ = 𝔤 M ⊥ := by rw [← h.gauge (a := a), Submodule.map_bot]

theorem Commutes.up {φ} (h : Commutes ρ ρ' φ) (N : Submodule R V) :
    (N.map (up 𝔸 ρ a)).map ((Sec 𝔸 R a).map ((𝔸.of R).map (h.hom 𝒜))).hom = (N.map φ).map (up 𝔸 ρ' a) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]; exact congr(N.map $((toSec 𝔸 R a).naturality (h.hom 𝒜)).hom).symm

structure Rounds (b : ℕ) (N : G → Submodule R V) (η : ℝ≥0) (E : 𝔸.Mod R) (f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)) : Prop where
  ambient : IsAmbient 𝔸 ρ
  high (a : G) ⦃j : ℤ⦄ : r + 1 < j → E.obj.hl a j = 0
  neg ⦃n : ℕ⦄ : n ≤ b → ∀ j < 0, E.obj.hl (n • 𝔸.h) j = 0
  pos ⦃n : ℕ⦄ : n ≤ b → ∀ j > 0, E.obj.hl (n • 𝔸.h) j ≤ η
  inj ⦃n : ℕ⦄ : n ≤ b → E.obj.hl (n • 𝔸.h) 0 ≤ hrank f (n • 𝔸.h) 0
  le ⦃n : ℕ⦄ : n ≤ b → 𝔤 (rng f (n • 𝔸.h)) ((N (n • 𝔸.h)).map (up 𝔸 ρ _)) ≤ η
  ge ⦃n : ℕ⦄ : n ≤ b → 𝔤 ((N (n • 𝔸.h)).map (up 𝔸 ρ _)) (rng f (n • 𝔸.h)) ≤ η

namespace Rounds

variable {b b' n : ℕ} {N N' : G → Submodule R V} {η δ : ℝ≥0} {E : 𝔸.Mod R} {f : E.obj ⟶ (𝔸.of R).obj (amb 𝒜 ρ)} (h : Rounds b N η E f)
include h

theorem mono (l : b' ≤ b) (k : η ≤ δ) : Rounds b' N δ E f :=
  have k := ENNReal.coe_le_coe.2 k
  ⟨h.1, h.2, fun _ m => h.neg (m.trans l), fun _ m j p => (h.pos (m.trans l) j p).trans k, fun _ m => h.inj (m.trans l),
    fun _ m => (h.le (m.trans l)).trans k, fun _ m => (h.ge (m.trans l)).trans k⟩

theorem near (k : ∀ n ≤ b, 𝔤 (N (n • 𝔸.h)) (N' (n • 𝔸.h)) ≤ δ ∧ 𝔤 (N' (n • 𝔸.h)) (N (n • 𝔸.h)) ≤ δ) : Rounds b N' (η + δ) E f := { h.mono le_rfl le_self_add with
  le n l := ((𝔤).triangle ..).trans (add_le_add (h.le l) ((h.1.gauge ..).trans_le (k n l).1))
  ge n l := (((𝔤).triangle ..).trans (add_le_add ((h.1.gauge ..).trans_le (k n l).2) (h.ge l))).trans_eq (add_comm ..) }

theorem hrank_le (l : n ≤ b) (z : X ⟶ E.obj) : hrank z (n • 𝔸.h) 0 ≤ hrank (z ≫ f) (n • 𝔸.h) 0 := by
  obtain ⟨K, k, t⟩ := IsTri.cocone f
  have : hrank k (n • 𝔸.h) 0 ≤ 0 := ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ E.2 (n • 𝔸.h) 0) (hrank_le_src f ..))
    (by rw [← cohomologyLength_eq_hrank_add t, zero_add]; exact h.inj l)
  grw [hrank_le_comp_add t z, this, add_zero]

theorem map {φ} (c : Commutes ρ ρ' φ) (i : IsAmbient 𝔸 ρ') (z : 𝔤 φ.ker ⊥ = 0) : Rounds b (fun a => (N a).map φ) η E (f ≫ (𝔸.of R).map (c.hom 𝒜)) := by
  refine ⟨i, h.high, h.neg, h.pos, fun n l => (h.inj l).trans ?_, fun n l => ?_, fun n l => ?_⟩
  rotate_left
  · grw [rng_comp, ← c.up, (𝔤).map_le, h.le l]
  · grw [rng_comp, ← c.up, (𝔤).map_le, h.ge l]
  let M := (rng f (n • 𝔸.h)).comap (up 𝔸 ρ (n • 𝔸.h))
  have e : 𝔤 (rng f (n • 𝔸.h)) (M.map (up 𝔸 ρ _)) ≤ 0 := by
    rw [Submodule.map_comap_eq, (𝔤).inf_self]; exact ((𝔤).mono_left le_top).trans (h.1.null _).2.le
  grw [← gauge_rng, ← gauge_rng, (𝔤).triangle _ (M.map (up 𝔸 ρ _)), e, zero_add, h.1.gauge_bot, ← gauge_map z, Submodule.map_bot,
    ← i.gauge_bot (a := n • 𝔸.h), ← c.up, rng_comp]
  exact (𝔤).mono_left (Submodule.map_mono (Submodule.map_comap_le ..))

theorem homologyLength_le_add₂ (l : n ≤ b) : E.obj.hl (n • 𝔸.h) 0 ≤ η + 𝔤 (N (n • 𝔸.h)) ⊥ := by
  grw [h.inj l, ← gauge_rng, ← h.le l, ← h.1.gauge_bot (a := n • 𝔸.h)]; exact (𝔤).triangle ..

theorem le_add_homologyLength (l : n ≤ b) : 𝔤 (N (n • 𝔸.h)) ⊥ ≤ η + E.obj.hl (n • 𝔸.h) 0 := by
  grw [← hrank_le_src f, ← gauge_rng, ← h.ge l, ← h.1.gauge_bot (a := n • 𝔸.h)]; exact (𝔤).triangle ..

theorem finite (l : n ≤ b) : 𝔤 (N (n • 𝔸.h)) ⊥ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, cohomologyLength_ne_top₂ E.2 _ _⟩) (h.le_add_homologyLength l)

theorem tsum_le (l : n ≤ b) {J : Set ℤ} (z : 0 ∉ J) : ∑' j : J, E.obj.hl (n • 𝔸.h) j ≤ (r + 1) * η := by
  rw [tsum_subtype, tsum_eq_sum (s := .Ioc 0 (r + 1 : ℤ)) fun j m => Set.indicator_apply_eq_zero.2 fun o =>
    (show j < 0 ∨ r + 1 < j by grind).elim (h.neg l j) (h.high _ ·)]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j m => (Set.indicator_le_self _ _ j).trans (h.pos l j (Finset.mem_Ioc.1 m).1)).trans (by simp)

end Rounds

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
