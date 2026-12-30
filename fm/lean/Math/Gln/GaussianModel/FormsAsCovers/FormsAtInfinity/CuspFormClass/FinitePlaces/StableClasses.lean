import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.CutsInClass
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts

noncomputable section

namespace FormsAsCovers.Infinity.True.Finite

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter
open Thickness (Kept)
open Language.Thick (IsUsual)

def usual (r n₀ : ℕ) [NeZero r] : Scale r := ⟨1 / 10, by simp, le_rfl, 0, (Grand.GradedComplexes.exists_standard r n₀).choose + 1⟩

theorem exists_const (r n₀ : ℕ) [NeZero r] : ∃ C, Cox.const r n₀ ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    2 ^ (r + 1) * ((r + 1) ^ 2 * (2 * (r + 1)) ^ twistCostConstant r * (usual r n₀).C ^ 2) * ((r + 1) * 4 * x) ^ growth r ≤ (2 * x) ^ C :=
  ((eventually_ge_atTop _).and (Cox.cost_eventually_mul_pow_le_two_mul_pow ..)).exists

def const (r n₀ : ℕ) [NeZero r] : ℕ := (exists_const r n₀).choose

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {𝔸' : Axes 𝒜 r} {n₀ : ℕ} {M : 𝔸.Mod R} {Q : 𝔸.Mod R → Prop} {y : Form 𝒜} {g : G}

section

variable [h : Fact (Akin 𝔸 𝔸')]

instance instDerivesIdGrModModuleCat_gaussianModel : Derives 𝔸 𝔸' (𝟭 (GrMod 𝒜 (ModuleCat.{0} R))) := h.out.derives

theorem cohomologyLength_derive_id (E : 𝔸.Large R) (a) : ((derive 𝔸 𝔸' (𝟭 (GrMod 𝒜 (ModuleCat.{0} R)))).obj E).hl a = E.hl a := funext fun j => by
  rw [Large.hl, ← CategoryTheory.Functor.map_id, (model 𝔸 𝔸' (𝟭 _)).hrank_map (h.out.exists_iso a j).some, Large.hl]

instance instKeepsFinLargeDeriveIdGrModModuleCat : KeepsFin (derive 𝔸 𝔸' (𝟭 (GrMod 𝒜 (ModuleCat.{0} R)))) := ⟨fun f => isFin_of_homologyLength_lt_top fun _ _ => cohomologyLength_derive_id (𝔸 := 𝔸) (𝔸' := 𝔸') (R := R) .. ▸ esum_cohomologyLength_lt_top f _⟩

variable (𝔸') in
abbrev move : 𝔸.Mod R ⥤ 𝔸'.Mod R := FinPart.map (derive 𝔸 𝔸' (𝟭 _))

theorem row_move (a) : row ((move 𝔸').obj M) a = row M a := congr((finiteSupportSum $(cohomologyLength_derive_id M.obj a)).toReal)

def moveModel {K} (i : M.obj ≅ (𝔸.Q R).obj K) : ((move 𝔸').obj M).obj ≅ (𝔸'.Q R).obj K := (model 𝔸 𝔸' (𝟭 _)).on i

theorem kills_move (k : Kills y (𝟙 M.obj)) : Kills y (𝟙 ((move 𝔸').obj M).obj) := by
  have s := (Strict.toTwist (x := y.cen) (a := y.g) M.obj.complexIso).map (model 𝔸 𝔸' (𝟭 _))
  rw [Strict, show (𝔸.toTwist R y.cen y.g).app M.obj = 0 from kills_id.1 k, Functor.map_zero, zero_comp, eq_comm, Preadditive.IsIso.comp_left_eq_zero] at s
  exact kills_id.2 ((times_eq_zero_iff (moveModel M.obj.complexIso)).2 s)

theorem nil_move (k : Nil y M.obj) : Nil y ((move 𝔸').obj M).obj := nil_iff.2 ((nil_iff.1 k).imp fun _ => kills_move)

def moveTw (g : G) (M : 𝔸.Mod R) : (move 𝔸').obj ((tw g).obj M) ≅ (tw g).obj ((move 𝔸').obj M) :=
  ObjectProperty.isoMk _ (moveModel (M := (tw g).obj M) ((Model.twist g).on M.obj.complexIso) ≪≫ ((Model.twist g).on (moveModel M.obj.complexIso)).symm)

def moveBack [Fact (Akin 𝔸' 𝔸)] (M : 𝔸.Mod R) : (move 𝔸).obj ((move 𝔸').obj M) ≅ M :=
  ObjectProperty.isoMk _ (moveModel (moveModel M.obj.complexIso) ≪≫ M.obj.complexIso.symm)

theorem nil_move_iff [Fact (Akin 𝔸' 𝔸)] : Nil y ((move 𝔸').obj M).obj ↔ Nil y M.obj := ⟨fun k => (nilClass y).fin.iso (moveBack (𝔸' := 𝔸') M) (nil_move k), nil_move⟩

end

variable [Module ℝ G] (A : Ample 𝔸) {n : ℕ}

instance : Fact (Akin 𝔸 (veronese A n)) := ⟨fun _ => ⟨n, 0, (pow_one _).symm⟩⟩
instance : Fact (Akin (veronese A n) 𝔸) := ⟨Akin.symm Fact.out⟩

variable {A} in
theorem NefOn.move (h : NefOn A Q g) (n) : NefOn (veroneseAmple A n) (fun X => Q ((move 𝔸).obj X)) g := h.imp fun _ => And.imp_right fun i c X q =>
  ⟨(moveBack (𝔸' := 𝔸) _).symm ≪≫ (Finite.move _).mapIso (moveTw _ X ≪≫ (i c _ q).some) ≪≫ moveBack X⟩

variable [NeZero r]

structure IsClosed (Q : 𝔸.Mod R → Prop) : Prop extends IsTriClass Q where
  twist {X : 𝔸.Mod R} (g : G) : Q X → Q ((tw g).obj X)
  cuts {n : ℕ} {s : Scale r} {σ : Stability ((veronese A n).Mod R)} {θ : ℝ} {X Y W : (veronese A n).Mod R} :
    IsUsual s σ → σ.Cuts θ X Y W → Q ((move 𝔸).obj Y) → Q ((move 𝔸).obj X)

variable {A}

namespace IsClosed

variable (h : IsClosed A Q)
include h

theorem res (q : Q M) (y) : Q (res y M) := h.ext₃ (ext_res ..) q (h.twist _ q)

theorem overlap (y z : Form 𝒜) : Overlap (fun M => Q M ∧ Nil y M.obj) fun M => Q M ∧ Nil z M.obj := by
  have c (y : Form 𝒜) : IsTriClass fun M => Q M ∧ Nil y M.obj := have n := (nilClass (𝔸 := 𝔸) (R := R) y).fin
    ⟨fun z => ⟨h.zero z, n.zero z⟩, fun j => .imp (h.shift j) (n.shift j), fun t a b => ⟨h.ext₂ t a.1 b.1, n.ext₂ t a.2 b.2⟩⟩
  refine ⟨c y, c z, fun {X Y} f a k => ?_⟩
  obtain ⟨n, a⟩ := nil_iff.1 a.2
  obtain ⟨u, v, e⟩ := exists_factor (f := f.hom) a.src
  let O : 𝔸.Mod R := ⟨(cone (Y.obj.times (y ^ n).cen (y ^ n).g))⟦(-1 : ℤ)⟧, isFin_shift.2 (fin_cone Y.property _)⟩
  have t : Q O := h.iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..)) (h.shift (-1) (h.res k.1 (y ^ n)))
  exact ⟨O, ObjectProperty.homMk u, ObjectProperty.homMk v, ⟨t, (nil_of_pow (nil_cone _ _)).shift⟩, ⟨t, (nil_cone' k.2 _).shift⟩, ObjectProperty.hom_ext _ e⟩

variable [Algebra ℚ R] (reg : RegularFrom 𝔸 n₀) {x : ℝ}
include reg

theorem pieces (one : 1 ≤ x) (le : n ≤ 2 * x) {P} (k : ∀ σ : Stability ((veronese A n).Mod R), IsMild σ → Kept σ (fun X => Q ((move 𝔸).obj X)) →
    Pieces σ.mass (fun X => P ((move 𝔸).obj X)) (2 ^ (r + 1) * σ.mass ((move _).obj M)) ((move _).obj M)) : Pieces (‖·‖) P ((2 * x) ^ const r n₀ * ‖M‖) M := by
  obtain ⟨σ, st⟩ := (Grand.GradedComplexes.exists_standard r n₀).choose_spec (usual r n₀) (Nat.le_succ _) _ (Akin.regular (𝔸' := veronese A n) Fact.out reg rfl) R
  have u : IsUsual (usual r n₀) σ := ⟨st, Nat.le_add_left ..⟩
  have pC := one_pos.trans_le (usual r n₀).one_le_C
  have down (N : (veronese A n).Mod R) : ‖(move 𝔸).obj N‖ ≤ (r + 1) * (2 * (r + 1)) ^ twistCostConstant r * ‖N‖ := by
    rw [mul_assoc]
    refine norm_le_rows _ fun j l => ?_
    have := norm_tw_le (M := N) (veroneseAmple A n) (n := r + 1) (by simp) (u := j • 𝔸.h) (add_mem (nsmul_mem (nsmul_mem A.mem _) _) (nsmul_mem A.mem _))
      (by change (r + 1) • (n + 1) • 𝔸.h - j • 𝔸.h ∈ A.nef; rw [smul_smul, sub_eq_add_neg, ← sub_nsmul _ (by nlinarith)]; exact nsmul_mem A.mem _) (.refl _)
    rw [row_move]
    simpa using (row_le_norm r.zero_le).trans this
  have up : ‖(move (veronese A n)).obj M‖ ≤ (r + 1) * (((r + 1) * 4 * x) ^ growth r * ‖M‖) := norm_le_rows _ fun j l => by
    rw [row_move, show j • (veronese A n).h = ((j * (n + 1) : ℕ) : ℤ) • 𝔸.h by rw [natCast_zsmul, mul_smul]; rfl]
    refine (row_zsmul A M _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by simp))
    rw [abs_of_nonneg (by positivity)]; push_cast
    grw [l, le]; nlinarith [r.cast_nonneg (α := ℝ)]
  refine ((k σ u.mild ⟨⟨fun z => h.zero ((move 𝔸).map_isZero z), fun j q => h.iso (((move 𝔸).commShiftIso j).app _).symm (h.shift j q), fun t => h.ext₂ (t.map _)⟩,
    fun g q => h.iso (moveTw g _).symm (h.twist g q), h.cuts u⟩).map (move 𝔸) (k := (r + 1) * (2 * (r + 1)) ^ twistCostConstant r * (usual r n₀).C) (by positivity)
      fun N q => .of q (by grw [down, st.norm_le, ← mul_assoc])).mono ?_ (moveBack M)
  grw [st.mass_le, up, const, ← (exists_const r n₀).choose_spec.2 x one]
  exacts [le_of_eq (by ring), FinPart.norm_nonneg _]

theorem cut (q : Q M) (one : 1 ≤ x) {y : ℕ → Form 𝒜} {k : ℕ} (z : Kills (∏ i ∈ range k, y i) (𝟙 M.obj))
    (s : ∀ i ≤ k, NefOn A Q (x • 𝔸.h + ∑ j ∈ range i, (y j).g) ∧ NefOn A Q (x • 𝔸.h - ∑ j ∈ range i, (y j).g)) :
    Pieces (‖·‖) (fun N => Q N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) ((2 * x) ^ const r n₀ * ‖M‖) M := by
  refine h.pieces reg one (Nat.floor_le (by positivity)) fun σ m kept => ((Finite.cut (Z := ∅) (d := fun i => ∑ j ∈ range i, (y j).g) kept nofun
    (by simp [sum_range_succ]) (fun i j a b => NefOn.gentle (NefOn.move ?_ _) m) _ ⟨h.iso (moveBack M).symm q, nofun⟩ (kills_move z)).imp
      fun _ n => ⟨n.1.1, n.2.imp fun _ => And.imp_right kills_move⟩).mono (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by simp)) (σ.mass_nonneg _))
  convert ((s i (a.trans b)).1.add (s j b).2).add (.of (A.nef.smul_mem (sub_nonneg.2 (Nat.lt_floor_add_one (2 * x)).le) A.mem)) using 1
  simp only [veronese]; module

theorem layers (q : Q M) {K : Form 𝒜} (a : NefOn A Q K.g) (b : NefOn A Q (K.g - y.g)) (s : NefOn A Q (𝔸.h - K.g)) (n : Nil y M.obj)
    (apart : ∀ N, Q N → Nil y N.obj → Nil K N.obj → IsZero N) : Pieces (‖·‖) (fun N => Q N ∧ Kills (y ^ 3 ^ (r + 1)) (𝟙 N.obj)) ((2 * 1) ^ const r n₀ * ‖M‖) M := by
  refine h.pieces (n := 0) reg le_rfl (by simp) fun σ m kept => ?_
  replace q := h.iso (moveBack (𝔸' := veronese A 0) M).symm q
  refine ((a.move 0).layers (b.move 0) (.move (by simpa [veronese]) 0) m kept q ?_ (nil_move n)).imp fun _ => .imp_right kills_move
  exact avoids_iff.2 (FinPart.isZero_iff.1 (((move (veronese A 0)).map_isZero (apart _ (kept.ext₃ (ext_res K _) q (kept.twist _ q))
    (nil_move (nil_cone' (nil_move n) _)) (nil_move (nil_cone _ _)))).of_iso (moveBack (𝔸' := 𝔸) (Mods.res K _)).symm))

theorem splits (q : Q M) {y z : Form 𝒜} (k : Nil (y * z) M.obj) : Splits (fun M => Q M ∧ Nil y M.obj) (fun M => Q M ∧ Nil z M.obj) M := by
  rw [nil_iff] at k
  obtain ⟨n, k⟩ := k
  let f (i : ℕ) := if i = 0 then y ^ n else z ^ n
  let d i := ∑ j ∈ range i, (f j).g
  have ev g : ∀ᶠ x : ℝ in atTop, NefOn A Q (x • 𝔸.h - g) := let ⟨c, h⟩ := A.absorbs g; (eventually_ge_atTop c).mono fun _ l => .of (A.mono h l)
  obtain ⟨x, one, s⟩ := ((eventually_ge_atTop 1).and ((Set.finite_Iic 2).eventually_all.2 fun i _ => (ev (-d i)).and (ev (d i)))).exists
  obtain ⟨c, p⟩ : ∃ c, Pieces _ _ c M := ⟨_, h.cut reg q one (y := f) (k := 2) (by simpa [prod_range_succ, f, mul_pow] using k) (by simpa using s)⟩
  have o := h.overlap y z
  clear k q
  induction p with
  | zero z => exact ⟨_, _, .id_zero _ z, o.left.zero z, o.right.zero z⟩
  | of q =>
    obtain ⟨t, _ | _, -, k⟩ := q
    · exact ⟨_, _, .id_zero _ (isZero_zero _), ⟨t, nil_iff.2 ⟨n, k⟩⟩, o.right.zero (isZero_zero _)⟩
    · exact ⟨_, _, .zero_id (isZero_zero _) _, o.left.zero (isZero_zero _), t, nil_iff.2 ⟨n, k⟩⟩
  | ext t _ _ _ a c => exact o.splits_ext t a c

end IsClosed

end FormsAsCovers.Infinity.True.Finite
