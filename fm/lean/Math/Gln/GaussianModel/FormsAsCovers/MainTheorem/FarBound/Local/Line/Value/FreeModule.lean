import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Model.StandardSpace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Tests.Filtration
open Grand.Limit (Divisors IsConvex)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {C : Type*} [Category C] [Abelian C]
  {M N : GrMod 𝒜 C} {a b : G} {x : B}

variable (M) in
structure Corner where
  e (a : G) : M.obj a ⟶ M.obj a
  keeps {a b : G} {x : B} : x ∈ 𝒜 (b - a) → e a ≫ M.act a b x ≫ e b = e a ≫ M.act a b x

namespace Corner
variable (E : Corner M)

@[reassoc (attr := simp)] theorem ι_act (a b x) : image.ι (E.e a) ≫ M.act a b x ≫ E.e b = image.ι (E.e a) ≫ M.act a b x := by
  rw [← cancel_epi (factorThruImage _), ← M.act_decompose, image.fac_assoc, image.fac_assoc, E.keeps (SetLike.coe_mem _)]

@[reassoc (attr := simp)] theorem ι_e (a) : image.ι (E.e a) ≫ E.e a = image.ι (E.e a) := by
  simpa only [M.act_one, Category.id_comp, Category.comp_id] using E.ι_act a a 1

def mod : GrMod 𝒜 C where
  obj a := image (E.e a)
  act a b := .mk' (image.ι _ ≫ M.act a b · ≫ factorThruImage _) fun _ _ => by rw [map_add, Preadditive.add_comp, Preadditive.comp_add]
  act_of_ne m n := by simp [M.act_of_ne m n]
  act_one a := by rw [← cancel_mono (image.ι _)]; simp [M.act_one]
  act_mul {g a b x} c y m e := by simp [M.act_mul c y m e]

def incl : E.mod ⟶ M := ⟨fun _ => image.ι _, by simp [mod]⟩

def proj (a : G) : M.obj a ⟶ E.mod.obj a := factorThruImage _

@[reassoc (attr := simp)] theorem proj_incl (a) : E.proj a ≫ E.incl.app a = E.e a := image.fac _

@[reassoc (attr := simp)] theorem incl_e (a) : E.incl.app a ≫ E.e a = E.incl.app a := E.ι_e a

instance (a) : Mono (E.incl.app a) := inferInstanceAs (Mono (image.ι _))

instance (a) : Epi (E.proj a) := inferInstanceAs (Epi (factorThruImage _))

@[reassoc (attr := simp)] theorem incl_proj (a) : E.incl.app a ≫ E.proj a = 𝟙 _ := by rw [← cancel_mono (E.incl.app a)]; simp

def lift (φ : N ⟶ M) (h : ∀ a, φ.app a ≫ E.e a = φ.app a) : N ⟶ E.mod :=
  ⟨fun a => φ.app a ≫ E.proj a, fun a b x => by simp [mod, proj, reassoc_of% h, reassoc_of% φ.comm]⟩

@[reassoc (attr := simp)] theorem lift_incl (φ : N ⟶ M) (h a) : (E.lift φ h).app a ≫ E.incl.app a = φ.app a := by simp [lift, h]

end Corner
end

theorem abs_prod_sub {ι : Type} (s : Finset ι) {u v : ι → ℝ} (p : ∀ i, u i ∈ Set.Icc 0 1) (q : ∀ i, v i ∈ Set.Icc 0 1) : |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    grw [prod_cons, prod_cons, sum_cons, abs_sub_le _ (v i * ∏ i ∈ s, u i), ← sub_mul, ← mul_sub, abs_mul, abs_mul, ih, abs_of_nonneg (q i).1,
      abs_of_nonneg (prod_nonneg fun i _ => (p i).1)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun i _ => (p i).1) fun i _ => (p i).2)) (mul_le_of_le_one_left (by positivity) (q i).2)

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [BigLength R]

namespace Lines
variable (f)

theorem convex_pole (e) : IsConvex (pole f.υ e) := Divisors.sup_mem (by
  obtain ⟨i, _ | _⟩ := e; exacts [by simpa using! f.convex_unit (-1) i, by simpa using! f.convex_unit 1 i]) (zero_mem (convex P').Convex)

def breadth (i : ι) : Deg H' →ₗ[ℝ] ℝ := (.proj (i, true) + .proj (i, false)) ∘ₗ f.slope ∘ₗ Submodule.subtype _

theorem breadth_eq (i) (D : Deg H') : f.breadth i D = f.slope D (i, true) + f.slope D (i, false) := rfl

variable (H H') in
structure Fits : Prop where
  zero : H'.1 ∘ f.zero ∈ Deg H
  fst : H.1 ∘ f.fst ∈ Deg H'
  mem (e : ι × Bool) : pole f.υ e ∈ Deg H'

theorem comp_mem {π : P → P'} (cv : ∀ {D}, IsConvex D → IsConvex (D ∘ π)) (m : H'.1 ∘ π ∈ Deg H) (D : Deg H') : D.1 ∘ π ∈ Deg H := by
  obtain ⟨c, p, q⟩ := D.2
  obtain ⟨e, -, l⟩ := (Deg H).smul_mem c m
  exact ⟨e, by convert (convex P).Convex.add_mem l (cv p) using 1; ext; simp; ring, by convert (convex P).Convex.add_mem l (cv q) using 1; ext; simp⟩

namespace Fits
variable {f} (k : f.Fits H H')

def mid : Deg H' →ₗ[ℝ] Deg H := ⟨⟨fun D => ⟨_, comp_mem f.convex_zero k.zero D⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def up : Deg H →ₗ[ℝ] Deg H' := ⟨⟨fun D => ⟨_, comp_mem f.hom.isPull.convex k.fst D⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def tip (e : ι × Bool) : Deg H' := ⟨_, k.mem e⟩

def ends : Deg H' := ∑ e, k.tip e

@[simp] theorem mid_up (A) : k.mid (k.up A) = A := Subtype.ext (funext fun p => congrArg A.1 (f.fst_zero p))

@[simp] theorem mid_tip_eq_zero (e) : k.mid (k.tip e) = 0 := Subtype.ext <| funext fun p => show pole f.υ e (f.zero p) = 0 by obtain ⟨i, _ | _⟩ := e <;> simp [pole, f.υ_zero]

@[simp] theorem mid_ends : k.mid k.ends = 0 := by simp [ends]

@[simp] theorem breadth_up (i A) : f.breadth i (k.up A) = 0 := by rw [breadth_eq]; erw [f.slope_fst]; simp

theorem breadth_tip_eq_ite (i e) : f.breadth i (k.tip e) = if i = e.1 then 1 else 0 := by obtain ⟨j, _ | _⟩ := e <;> simp [breadth_eq, tip, f.slope_pole, Pi.single_apply]

@[simp] theorem breadth_ends (i) : f.breadth i k.ends = 2 := by simp [ends, breadth_tip_eq_ite, Fintype.sum_prod_type, sum_add_distrib, -sum_boole]; norm_num

theorem convex_ends : IsConvex k.ends.1 := (X'.self.all.rich H').nef.sum_mem fun e _ => f.convex_pole e

theorem ample {h} : IsAmple (X'.self.all.rich H') h → IsAmple (Y.wide.rich H) (k.mid h) := fun am => by
  obtain ⟨x, l, p⟩ := ((am.eventually (k.up ((convex P).polar H))).and (Filter.eventually_gt_atTop 0)).exists
  have : k.mid (x • h - k.up ((convex P).polar H)) ∈ (Y.wide.rich H).nef := f.convex_zero l.2
  refine ⟨_, inv_pos.2 p, ?_⟩
  convert (Y.wide.rich H).nef.smul_mem (inv_pos.2 p).le this using 1
  rw [map_sub, map_smul, mid_up, smul_sub, inv_smul_smul₀ p.ne']; rfl

end Fits
end Lines

abbrev WideMod (Y : X.Over) (H : (convex P).Convex) (R : Type) [Ring R] [BigLength R] := GrMod (Y.wide.deg H) (Spaces R)

variable {W W' : WideMod Y H R}

def level {A : Type} [Ring A] (φ : A →+* Y.flat.Fn) (m : ∀ a, φ a ∈ Y.wideSec 0) : A →+* Y.wide.Alg H := .mk' ⟨⟨fun a => Y.wide.of 0 (φ a), by rw [map_one, of_one]⟩,
  fun a b => (congrArg _ (map_mul ..)).trans (of_mul (g := 0) (g' := 0) (m a) (m b) (add_zero _))⟩ fun a b => (congrArg _ (map_add φ ..)).trans (of_add (g := 0) (m a) (m b))

theorem const_mem_wide (c) : Grand.Variety.emb Y.flat.C Y.flat.Fn c ∈ Y.wideSec 0 := by
  obtain ⟨s, m, e⟩ := Model.Over.emb_const_mem_sections (Y := Y.flat) c
  exact e ▸ Model.Over.fn_mem_wideSec m

theorem rank_const (φ : W ⟶ W') (a c) :
    rank (φ.app a ≫ W'.act a a (Y.wide.of 0 (Grand.Variety.emb Y.flat.C Y.flat.Fn c))) = ‖c‖ * rank (φ.app a) := by
  let ρ : Y.flat.C →+* End ((image φ).obj a) := .mk' ⟨⟨fun c => (image φ).act a a (level (Grand.Variety.emb _ _).toRingHom const_mem_wide c), by rw [map_one]; exact GrMod.act_one ..⟩,
    fun x y => (congrArg _ (map_mul ..)).trans (GrMod.act_mul _ _ _ (of_mem ..) (zero_add a))⟩ fun x y => (congrArg _ (map_add ..)).trans (((image φ).act a a).map_add ..)
  conv_lhs => rw [← image.fac φ, GrMod.comp_app, Category.assoc, rank_epi_comp, ← GrMod.Hom.comm, rank_comp_mono]
  rw [← Robustness.Ranks.len_image_obj]
  exact (rank_action ρ c).trans (mul_comm ..)

namespace Shift
variable (S : Shift f Y) (k : f.Fits H H') (T : ℕ+)

abbrev toWide : X'.self.all.Map Y.wide H' H := ⟨k.mid.toAddMonoidHom, S.ring, S.mem⟩

variable (H) in
def only (A : Set (ι → ℚ)) : Y.wide.Alg H := level S.diag S.diag_mem (A.indicator 1)

theorem only_mem (A) (a : Deg H) : S.only H A ∈ Y.wide.deg H (a - a) := (sub_self a).symm ▸ of_mem ..

def cornerOf (c : Deg H' → ι × Bool → ℝ) (h : ∀ a b, c a + f.slope ↑(b - a) = c b) (W : WideMod Y H R) : Corner ((S.toWide k).res W) where
  e D := W.act (k.mid D) (k.mid D) (S.only H (cell T (c D)))
  keeps {a b x} m := by
    obtain ⟨s, n, rfl⟩ := exists_of m
    have o : S.ring s ∈ Y.wide.sec (k.mid (b - a)) := S.mem n
    have e := S.keeps (c a) T.pos n
    rw [h, mul_assoc] at e
    rw [GrMod.restrict_act _ _ _ _ m, Map.alg_of _ n]
    refine (congrArg _ (W.act_comp' (S.only_mem ..) ..)).trans ((W.act_comp (S.only_mem ..) ..).trans (.trans (congrArg _ ?_) (W.act_comp (S.only_mem ..) ..).symm))
    have u := of_mul (g' := 0) o (S.diag_mem ((cell T (c a)).indicator 1)) (add_zero _)
    exact (mul_assoc ..).trans ((congrArg _ u.symm).trans ((of_mul (g := 0) (S.diag_mem _) (by simpa using Y.wide.mul o (S.diag_mem _)) (zero_add _)).symm.trans
      ((congrArg _ e).trans u)))

def cornerAt (c : ι × Bool → ℝ) (W : WideMod Y H R) := S.cornerOf k T (f.slope · + c) (fun _ _ => by rw [Submodule.coe_sub, map_sub]; abel) W

def corner (W : WideMod Y H R) := S.cornerOf k T (f.slope ·) (by simp) W

abbrev free (W : WideMod Y H R) : GrMod (X'.self.all.deg H') (Spaces R) := (S.corner k T W).mod

def freeMap (φ : W ⟶ W') : S.free k T W ⟶ S.free k T W' := (S.corner k T W').lift ((S.corner k T W).incl ≫ (GrMod.restrictF _ _ _ (S.toWide k).alg_mem).map φ) fun a =>
  (Category.assoc ..).trans ((_ ≫= (φ.comm (k.mid a) (k.mid a) _).symm).trans ((S.corner k T W).incl_e_assoc a _))

@[reassoc (attr := simp)] theorem freeMap_incl (φ : W ⟶ W') (a) : (S.freeMap k T φ).app a ≫ (S.corner k T W').incl.app a = (S.corner k T W).incl.app a ≫ φ.app (k.mid a) :=
  Corner.lift_incl ..

variable (f) in
def _root_.FormsAsCovers.Summit.Far.Line.Lines.Within (D : Deg H') : Prop := ∀ i, f.breadth i D ∈ Set.Icc (0 : ℝ) (T : ℕ)

variable (f) in
def _root_.FormsAsCovers.Summit.Far.Line.Lines.share (D : Deg H') : ℝ := ∏ i, f.breadth i D / (T : ℕ)

variable {T} {a b : Deg H'}

theorem _root_.FormsAsCovers.Summit.Far.Line.Lines.Within.div (h : f.Within T a) (i) : f.breadth i a / (T : ℕ) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (h i).1 (by simp), div_le_one_of_le₀ (h i).2 (by simp)⟩

theorem _root_.FormsAsCovers.Summit.Far.Line.Lines.Within.share (h : f.Within T a) : f.share T a ∈ Set.Icc 0 1 :=
  ⟨prod_nonneg fun i _ => (h.div i).1, prod_le_one₀ (fun i _ => (h.div i).1) fun i _ => (h.div i).2⟩

theorem rank_incl (φ : W ⟶ W') (h : f.Within T a) : rank ((S.corner k T W).incl.app a ≫ φ.app (k.mid a)) = f.share T a * rank (φ.app (k.mid a)) := by
  obtain ⟨c, e⟩ := S.const ((cell T (f.slope a)).indicator 1)
  rw [← rank_epi_comp ((S.corner k T W).proj a), Corner.proj_incl_assoc, show f.share T a = ‖c‖ from
    (S.norm T.pos h).symm.trans (e ▸ GaussianFoundations.Laurent.OpHom.rank_map ..), ← rank_const, e]
  exact congrArg rank (φ.comm ..)

theorem len_free (h : f.Within T a) : len ((S.free k T W).obj a) = f.share T a * len (W.obj (k.mid a)) := by
  simpa [rank_of_mono] using S.rank_incl k (𝟙 W) h

theorem len_free_le (a) : len ((S.free k T W).obj a) ≤ len (W.obj (k.mid a)) := len_le_of_mono ((S.corner k T W).incl.app a)

theorem rank_freeMap (φ : W ⟶ W') (h : f.Within T a) : rank ((S.freeMap k T φ).app a) = f.share T a * rank (φ.app (k.mid a)) := by
  rw [← S.rank_incl k φ h, ← freeMap_incl, rank_comp_mono]

theorem eqn_incl {g : Deg H'} (p : 0 ≤ g.1) (a) : (S.free k T W).act a (a + g) (X'.self.all.of g 1) ≫ (S.corner k T W).incl.app _ =
    (S.corner k T W).incl.app a ≫ W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1) := by
  rw [GrMod.Hom.comm, GrMod.restrict_act _ _ _ _ ((add_sub_cancel_left a g).symm ▸ of_mem g 1), Map.alg_of _ (X'.self.all.one p), map_one]; rfl

theorem isoError_free {g : Deg H'} (p : 0 ≤ g.1) (u : f.Within T a) (v : f.Within T (a + g)) : isoError ((S.free k T W).act a (a + g) (X'.self.all.of g 1)) ≤
    2 * isoError (W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1)) + (∑ i, |f.breadth i g|) / (T : ℕ) * len (W.obj (k.mid a)) := by
  have x := rank_sylvester ((S.corner k T W).incl.app a) (W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1))
  have y : f.share T (a + g) - f.share T a ≤ (∑ i, |f.breadth i g|) / (T : ℕ) :=
    le_of_abs_le ((abs_prod_sub _ v.div u.div).trans_eq (by simp [← sub_div, abs_div, sum_div]))
  rw [← S.eqn_incl k p, rank_comp_mono, rank_of_mono, S.len_free k u] at x
  rw [isoError_eq_sub, isoError_eq_sub, S.len_free k u, S.len_free k v, map_add]
  generalize W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1) = φ at x ⊢
  have : len (((S.toWide k).res W).obj a) = len (W.obj (k.mid a)) := rfl
  nlinarith [mul_le_mul_of_nonneg_right y (len_nonneg (W.obj (k.mid a))), mul_le_of_le_one_left (sub_nonneg.2 (rank_le_tgt φ)) v.share.2,
    mul_nonneg v.share.1 (sub_nonneg.2 (rank_le_src φ)), rank_le_tgt φ]

end Shift
end FormsAsCovers.Summit.Far.Line
