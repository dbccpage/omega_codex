import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks Real
open Language.Thick (coh)
open Transport.Frame (irreg)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {A : Rich 𝔸} {F Y Z : 𝔸.Mod R} {e μ : ℝ} {C : Type*} [Category C] [Abelian C]

open scoped ModuleCat.Algebra in
scoped instance quotLinear [Algebra ℚ R] : Linear ℚ (Serre.Quot (BigLength.null R)) := Localization.linear ℚ (toQuot R) (BigLength.null R).isoModSerre

variable (A C) in
abbrev second : Ops (Sym A) C ⥤ C where
  obj X := cokernel (𝟙 _ - X.e .row)
  map f := cokernel.map _ _ f.f f.f (by simp [f.comm])

instance : (second A C).Additive where

instance : PreservesFiniteColimits (second A C) := by
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun T t => ?_
  have := t.epi_g; have := ((Ops.shortExact_iff T).1 t).epi_g
  have e : Epi (T.map (second A C)).g := epi_of_epi_fac (f := cokernel.π _) (h := T.g.f ≫ cokernel.π _) (cokernel.π_desc ..)
  refine ⟨ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ' _ _ fun k z => Classical.indefiniteDescription _ ?_), e⟩
  obtain ⟨u, (h : T.g.f ≫ u = _)⟩ := ((Ops.exact_iff T).1 t.exact).desc' (cokernel.π _ ≫ k) (by simpa using cokernel.π _ ≫= z)
  exact ⟨cokernel.desc _ u (zero_of_epi_comp T.g.f (by simpa [← T.g.comm_assoc, h, -cokernel.condition, -cokernel.condition_assoc] using cokernel.condition (𝟙 _ - T.X₂.e .row) =≫ k)),
    coequalizer.hom_ext (by simpa)⟩

abbrev pencil (𝒰 : Set (Chart A)) : Ops (Sym A) C ⥤ Rep C (Arrows 𝒰) where
  obj X := parallelFamily fun i => wordOp X.e i.1 ≫ cokernel.π (𝟙 _ - X.e .row)
  map {X Y} f := homMk f.f ((second A C).map f) fun i => by
    have e (l) : wordOp X.e (i.1.1, l) ≫ f.f = f.f ≫ wordOp Y.e (i.1.1, l) :=
      l.rec (f.comm _) fun _ _ ih => (Category.assoc ..).trans ((_ ≫= ih).trans (f.comm_assoc ..))
    simpa [arrow] using e i.1.2 =≫ cokernel.π _
  map_id _ := by ext (_ | _); exacts [rfl, (second A C).map_id _]
  map_comp _ _ := by ext (_ | _); exacts [rfl, (second A C).map_comp ..]

instance (𝒰 : Set (Chart A)) : (pencil (C := C) 𝒰).Additive := ⟨by intros; ext (_ | _); exacts [rfl, (second A C).map_add]⟩

instance (𝒰 : Set (Chart A)) : PreservesFiniteColimits (pencil (C := C) 𝒰) := ⟨fun J _ _ => preservesColimitsOfShape_of_evaluation _ J fun
  | .zero => inferInstanceAs (PreservesColimitsOfShape J (Ops.forget _ C))
  | .one => inferInstanceAs (PreservesColimitsOfShape J (second A C))⟩

namespace Support
variable [Algebra ℚ R] [NeZero r] (D : Support A) {t t' : 𝔸.Mod R → ℝ} {X X' : Ops (Sym A) (Spaces R)}

def length (t : 𝔸.Mod R → ℝ) (X : Ops (Sym A) (Spaces R)) : ℝ := (D.rule R).size t ((pencil D.charts).obj X)

theorem charge_eq (Y : 𝔸.Mod R) : (D.σ R).Z Y = charge D.h Y :=
  ((isSharp D.ample).charge _).trans (Finset.sum_congr rfl fun _ _ => by simp [chi, cohomologyLength_twist₂])

theorem lean_eq (Y : 𝔸.Mod R) : lean D.h Y = (D.σ R).proj (-1) Y := by simp [lean, Stability.proj, charge_eq, Complex.exp_re, Complex.exp_im, sub_eq_add_neg]

theorem ν_eq (t) (Y : 𝔸.Mod R) : (D.cls R).ν t Y = (charge D.h Y).re + t Y := by simp [Class.ν, Stability.proj, charge_eq]

theorem size_le_lean (y : Band (D.σ R) Y) : size D.h Y ≤ 50 * (numbers r).C * lean D.h Y := by
  have := C_pos (r := r)
  grw [(D.window R).le_mass, Class.mass_le_proj (θ := -1) y.mono, lean_eq]; linarith

theorem abs_lean_le (Y : 𝔸.Mod R) : |lean D.h Y| ≤ (D.σ R).mass Y := by
  grw [lean, Complex.abs_re_le_norm, ← charge_eq, ← (D.σ R).norm_Z_le]; simp [Complex.norm_exp]

variable {D}

theorem IsTest.lean (h : D.IsTest t) (l : |μ| ≤ 1 / 10 ^ 5) : (D.cls R).IsTest fun Y => t Y + μ * lean D.h Y := by
  refine ⟨fun _ _ _ k x y z => by simp only [lean_eq, h.1 k x y z, (D.σ R).proj_additive _ k]; ring, fun Y y => ?_⟩
  have m := (D.σ R).mass_nonneg Y
  have a : 10 ^ 12 * |t Y| ≤ (D.σ R).mass Y := le_of_mul_le_mul_left (by
    grw [← (D.window R).le_mass, ← h.2 y, ← le_huge (n := 1)]; linarith) (C_pos (r := r))
  grw [abs_add_le, abs_mul, l, abs_lean_le]; dsimp only; linarith

theorem IsTest.cls (h : D.IsTest t) : (D.cls R).IsTest t := by simpa using h.lean (μ := 0) (by norm_num)

theorem IsTest.isSylvester (h : D.IsTest t) : IsSylvester (D.length t) := (Rule.isSylvester (s := D.rule R) h.cls).comap (pencil _)

theorem IsTest.length_le (h : D.IsTest t) (X) : D.length t X ≤ huge r * len X.obj := (Rule.size_le_len (s := D.rule R) h.cls _).trans <|
  mul_le_mul (by linarith [le_huge (r := r) (n := 1), C_pos (r := r)] : 10 ^ 9 * (numbers r).C ≤ _) (len_le_of_epi (cokernel.π (𝟙 _ - X.e .row))) (len_nonneg _) huge_pos.le

theorem IsTest.rank_le (h : D.IsTest t) (h' : D.IsTest t') (pos : 0 ≤ μ) (le : ∀ Y, D.Has Y → t Y + huge r * μ * Lift.lean D.h Y ≤ t' Y + μ * size D.h Y) (f : X ⟶ X') :
    D.length t X' - D.length t (cokernel f) ≤ D.length t' X' - D.length t' (cokernel f) := by
  have key := Rule.size_comp (s := D.rule R) h.cls h'.cls (fun Y y => by
    have a := D.size_le_lean y.1; have := C_pos (r := r)
    have p : 0 ≤ Lift.lean D.h Y := nonneg_of_mul_nonneg_right ((size_nonneg ..).trans a) (by positivity)
    have l := le Y y.2
    grw [a, ← le_huge (n := 1)] at l
    linarith [show 0 ≤ μ * (numbers r).C * Lift.lean D.h Y by positivity]) ((pencil _).map f) (𝟙 _)
  have e := cokernelIsoOfEq (Category.comp_id _) ≪≫ (PreservesCokernel.iso (pencil D.charts) f).symm
  rw [(Rule.isSylvester (s := D.rule R) h.cls).congr e, (Rule.isSylvester (s := D.rule R) h'.cls).congr (PreservesCokernel.iso (pencil D.charts) f).symm] at key
  exact sub_le_sub_iff.2 key

abbrev rowsMap (y : D.Has Y) (z : D.Has Z) (f : Y ⟶ Z) : parallelFamily (D.act Y) ⟶ parallelFamily (D.act Z) :=
  homMk ((cohMap f).app _) ((cohMap f).app _) fun i => ((D.rule R).natural y.loose z.loose f i).symm

namespace Near
variable {ω : Sym A → (X.obj ⟶ X.obj)} (n : D.Near X.e F e)
include n

theorem nonneg : 0 ≤ e := (len_nonneg _).trans n.onto.1

@[reassoc] theorem frac_eq {f : Frac A} (m : f.1 ∈ D.charts) : X.e (.frac f) ≫ n.fst = n.fst ≫ (cohMap (Lift.frac f F)).app _ := by
  have := n.has.inv _ m
  have : IsIso ((coh 0 F).act _ _ f.1.u.x) := isIso_act (y := f.1.u.cen) (g := f.1.u.g) ((r + 1) • D.h) 0
  rw [← cancel_mono ((coh 0 F).act _ ((r + 1) • D.h + f.1.u.g) f.1.u.x), Category.assoc, Category.assoc, n.frac f m, n.has.inv.frac_act m]

@[reassoc] theorem word (i : Arrows D.charts) : wordOp X.e i.1 ≫ n.snd = n.fst ≫ D.act F i := by
  obtain ⟨⟨x, l⟩, m⟩ := i
  induction l with
  | nil => simpa [wordOp, act, arrowOp, fracs] using n.sec x
  | cons f l ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.1 m
    rw [act, arrowOp_cons, ← n.frac_eq_assoc a]; exact (Category.assoc ..).trans (_ ≫= ih b)

theorem trim : Nonempty (D.Near X.e ((D.σ R).lo (1 / 5) ((D.σ R).hi (-(1 / 5)) F)) (3 * (numbers r).C ^ 3 * e)) := by
  have w := D.window R; have e0 := n.nonneg; have c0 := C_pos (r := r); have order := w.order
  have t := (D.σ R).isTri (-(1 / 5)) F; have t' := (D.σ R).isTri (1 / 5) ((D.σ R).hi (-(1 / 5)) F)
  have small {Y : 𝔸.Mod R} (m : (D.σ R).mass Y ≤ (numbers r).C * e) {k} (l : k ≤ (numbers r).N) : Tests.Mods.row Y (k • D.h) ≤ (numbers r).C ^ 3 * e := by
    have := cost_twist_constant_pos r (numbers r).N
    grw [w.row_le l, m, (numbers r).big.2]; linarith
  have lo := @small _ (w.lo_le fun k m => neg_le_irreg.trans (n.reg k m))
  have hi := @small ((D.σ R).hi (1 / 5) ((D.σ R).hi (-(1 / 5)) F)) <| (w.hi_le fun k m => pos_le_irreg.trans (n.reg k m)).trans'
    ((D.σ R).isNorm.iso ((D.σ R).hiHiIso (by norm_num) F)).le
  have big : e ≤ (numbers r).C ^ 3 * e := le_mul_of_one_le_left e0 (one_le_pow₀ w.one_le)
  have has := ((D.cls R).mem_cut (1 / 5) ((D.cls R).mem_cut (-(1 / 5)) n.has).2).1
  have iso {k} (l : k ≤ (numbers r).b) : IsIso ((cohMap ((D.σ R).loι (1 / 5) ((D.σ R).hi (-(1 / 5)) F))).app (k • D.h)) := by
    have row := w.isRow (nef_sub D.ample.nef l)
    have := row.mono t' ((D.σ R).above_hi ..).mono
    exact isIso_of_mono_of_len_le _ (by grw [len_tri t', rank_le_src, rank_le_tgt, row.zero ((D.σ R).above_hi ..), add_zero])
  have := iso order.2.1; have := iso le_rfl
  have onto {k} (l : k ≤ (numbers r).N) {V} (v : V ⟶ _) (h : len (cokernel v) ≤ e) (j) [IsIso j] :
      len (cokernel (v ≫ (cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app (k • D.h) ≫ inv (X := (coh 0 ((D.σ R).lo (1 / 5) ((D.σ R).hi (-(1 / 5)) F))).obj (k • D.h)) j)) ≤
        3 * (numbers r).C ^ 3 * e := by
    rw [len_cokernel, ← Category.assoc, rank_comp_mono, len_congr (asIso j)] at *
    linarith only [h, big, e0, rank_sylvester v ((cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app _), coker_le t (k • D.h), (len_le_row 1 ..).trans (lo l)]
  refine ⟨n.fst ≫ (cohMap ((D.σ R).hiπ ..)).app _ ≫ inv ((cohMap ((D.σ R).loι ..)).app _), n.snd ≫ (cohMap ((D.σ R).hiπ ..)).app _ ≫ inv ((cohMap ((D.σ R).loι ..)).app _),
    has, fun k m => ?_, (reassoc_of% n.row) _, fun x => ?_, fun f m => ?_, ⟨onto (by omega) _ n.onto.1 _, onto order.2.2 _ n.onto.2 _⟩, ?_⟩
  · have l := (Finset.mem_Icc.1 m).2
    grw [(irreg_near t'.isExt _).2, (irreg_near t.isExt.rot _).1, Tests.Mods.row_shift, n.reg k m, lo l, hi l]; linarith only [big]
  · rw [reassoc_of% n.sec, ← cancel_mono ((cohMap ((D.σ R).loι ..)).app _)]; simp [GrMod.Hom.comm, GrMod.Hom.comm_assoc]
  · rw [← Category.assoc, n.frac_eq_assoc m, ← has.inv.frac_act m]
    refine (eq_whisker ?_ _).trans (Category.assoc ..)
    have k := ((D.cls R).mem_cut (-(1 / 5)) n.has).2.inv
    rw [← cancel_mono ((cohMap ((D.σ R).loι ..)).app _)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← GrMod.comp_app, ← cohMap_comp, ← has.inv.natural k _ m, ← n.has.inv.natural k _ m]
    simp
  rw [← Category.assoc, rank_comp_mono]
  linarith only [n.inj, big, e0, rank_sylvester n.snd ((cohMap ((D.σ R).hiπ (-(1 / 5)) F)).app _), len_tri t ((numbers r).b • D.h),
    ((rank_le_src ((cohMap ((D.σ R).loι (-(1 / 5)) F)).app _)).trans (len_le_row ..)).trans (lo order.2.2)]

abbrev hom {𝒰} (l : 𝒰 ⊆ D.charts) : (pencil 𝒰).obj X ⟶ parallelFamily fun i => arrowOp ((r + 1) • D.h) ((numbers r).b • D.h) F i.1 :=
  homMk n.fst (cokernel.desc _ n.snd (by simp [n.row])) fun i => by simpa [arrow] using n.word ⟨i.1, fun f m => l (i.2 f m)⟩

theorem fst_le : len ((coh 0 F).obj ((r + 1) • D.h)) ≤ rank n.fst + e := sub_le_iff_le_add'.1 (len_cokernel n.fst ▸ n.onto.1)

theorem snd_le (w) : isoError (cokernel.desc (𝟙 _ - X.e .row) n.snd w) ≤ 2 * e := by
  have := rank_add_le (𝟙 _ - X.e .row) (X.e .row)
  rw [sub_add_cancel, rank_id] at this
  rw [isoError_eq, ← rank_epi_comp (cokernel.π _), cokernel.π_desc, len_cokernel]
  linarith [n.inj, len_cokernel n.snd ▸ n.onto.2]

theorem abs_le (h : D.IsTest t) : |D.length t X - ((charge D.h F).re + t F)| ≤ huge r * e := by
  obtain ⟨m⟩ := n.trim
  have w := D.window R; have e0 := n.nonneg; have c0 := C_pos (r := r); have p := m.nonneg
  have near : (D.rule R).Near (m.hom le_rfl) _ := ⟨regular m.has (((D.σ R).above_hi ..).between_lo _) fun k l => (m.reg k l).trans (by linarith),
    m.fst_le.trans (add_le_add le_rfl (by linarith)), m.snd_le _⟩
  obtain ⟨a, b⟩ := (D.cls R).mem_cut (-(1 / 5)) n.has
  obtain ⟨c, d⟩ := (D.cls R).mem_cut (1 / 5) b
  have l := _root_.abs_le.1 ((h.cls.abs_ν_le a).trans (mul_le_mul_of_nonneg_left (w.lo_le fun k m => neg_le_irreg.trans (n.reg k m)) two_pos.le))
  have u := _root_.abs_le.1 ((h.cls.abs_ν_le d).trans (mul_le_mul_of_nonneg_left (((D.σ R).isNorm.iso ((D.σ R).hiHiIso (by norm_num) F)).trans_le
    (w.hi_le fun k m => pos_le_irreg.trans (n.reg k m))) two_pos.le))
  have x := near.size_le h.cls; have y := near.le_size h.cls
  have pow {k} (l : k ≤ 5) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.one_le l) e0
  have big : 10 ^ 24 * (numbers r).C ^ 5 * e ≤ huge r * e := by
    gcongr; grw [← le_huge (n := 6), pow_succ' _ 5]; linarith only [mul_le_mul_of_nonneg_right (numbers r).big.1 (pow_pos c0 5).le]
  rw [← ν_eq, h.cls.ν_add ((D.σ R).isExt ..) a n.has b, h.cls.ν_add ((D.σ R).isExt ..) c b d, _root_.abs_le, length]
  dsimp only at x y l u ⊢
  constructor <;> linarith only [l.1, l.2, u.1, u.2, x, y, big, e0, @pow 0 (by omega), @pow 1 (by omega), @pow 4 (by omega)]

end Near
end Support
end FormsAsCovers.Summit.Far.Lift
