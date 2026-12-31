import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.LocalTestCombination
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.BaseChange

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Tests.Filtration _root_.FormsAsCovers.Summit.Far.Line
open GenericFibreTheory.Rational
open Grand (AxesMap)
open Grand.Limit (Divisors)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)

section
variable {G B S G' B' S' R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Module ℝ G] [AddCommGroup G'] [DecidableEq G']
  [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] [Module ℝ G'] {r r' : ℕ} {𝔸 𝔹 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} [Ring R] [Algebra ℚ R] [BigLength R]
  {M N : GrMod 𝒜 (Spaces R)} {s : Set G} {η : ℝ}

variable (𝔸 M s η) in
def Spanned : Prop := ∃ (E : 𝔸.Mod R) (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 E), ∀ a ∈ s, isoError (u.app a) ≤ η ∧ isoError (v.app a) ≤ η ∧ irreg E a ≤ η

theorem isoError_iso {Z : GrMod 𝒜 (Spaces R)} (u : Z ⟶ M) (i : M ≅ N) (a) : isoError ((u ≫ i.hom).app a) = isoError (u.app a) := by
  have : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
  rw [isoError_eq, isoError_eq, GrMod.comp_app, rank_comp_mono, len_congr (asIso (i.hom.app a))]

namespace Spanned
variable (h : Spanned 𝔸 M s η)
include h

theorem of_iso (i : M ≅ N) : Spanned 𝔸 N s η := let ⟨E, Z, u, v, k⟩ := h; ⟨E, Z, u ≫ i.hom, v, by simpa only [isoError_iso] using k⟩

theorem twist (o) : Spanned 𝔸 (M.twist o) {a | a + o ∈ s} η := by
  obtain ⟨E, Z, u, v, k⟩ := h
  obtain ⟨j⟩ := Rate.Fast.rows_tw 0 o E
  exact ⟨_, _, (GrMod.twistF _ _ o).map u, (GrMod.twistF _ _ o).map v ≫ j.symm.hom, fun a m => by rw [isoError_iso, Frame.irreg_tw]; exact k _ m⟩

theorem restrict (φ : AxesMap 𝔸' 𝔸) : Spanned 𝔸' (M.restrict φ.deg φ.ring φ.mem) (φ.deg ⁻¹' s) η := by
  obtain ⟨E, Z, u, v, k⟩ := h
  obtain ⟨j⟩ := coh_direct φ 0 E
  exact ⟨_, _, (GrMod.restrictF _ _ _ φ.mem).map u, (GrMod.restrictF _ _ _ φ.mem).map v ≫ j.symm.hom, fun a m => by rw [isoError_iso, irreg, row_direct, len_direct]; exact k _ m⟩

theorem corner_koszulDefect_le [Same 𝔸 𝔹] {a} (mem : ∀ i < r + 2, a + i • 𝔹.h ∈ s) : Robustness.Ranks.koszulHomologyLength₃ 𝔹 M a ≤ (2 ^ (r + 1) * (r + 2) + 2 * Robustness.Ranks.weight r) * η := by
  obtain ⟨E, Z, u, v, k⟩ := h
  replace k i l := k _ (mem i l)
  linarith only [(Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔹) u (k · · |>.1)).2, (Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔹) v (k · · |>.2.1)).1, Robustness.Ranks.defect_coh_le_of_irreg_le (𝔸 := 𝔹) (k · · |>.2.2)]

end Spanned
end

variable {P₀ P ι R : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d₀ d : ℕ} [NeZero d₀] [NeZero d]
  {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {f : Product ι X₀ X} {H₀ : (convex P₀).Convex} {H h : (convex P).Convex} {M : SecMod R X h} (k : f.lines.Fits H₀ h)

set_option maxHeartbeats 800000 in
theorem Spanned.rows {s η} (n : Spanned (X.self.all.axes h) M.ground s η) (o) : Spanned (X₀.self.all.axes H₀) (M.rows k o).ground {a | k.up a + o ∈ s} η := by
  refine ((((n.twist o).of_iso (M.groundTwist o)).restrict ((f.hom.same X.self).isProper k.fst).axes).restrict (Diagonal.PartialClassEmbedding.isProper_ground (f.hom.under X.self) H₀).axes).of_iso (Hom.isoMk' (fun _ => .refl _) fun a b x m => ?_)
  obtain ⟨s, n, rfl⟩ := exists_of m
  let φ := Diagonal.PartialClassEmbedding.groundMap (f.hom.under X.self) H₀; let ψ := (f.hom.same X.self).map k.fst
  have right : (M.rows k o).ground.act a b (X₀.self.all.of (b - a) s) = M.act (k.up a + o) (k.up b + o) (f.pull (X₀.self.fn s)) :=
    (GrMod.mk'_act m).trans (congrArg (M.act _ _ <| f.pull <| X₀.self.fn ·) (value_of n))
  refine (Category.comp_id _).trans (Eq.trans (.trans ?_ right.symm) (Category.id_comp _).symm)
  refine (φ.res_act _ n).trans ((ψ.res_act _ (φ.mem n)).trans ((GrMod.mk'_act (of_mem ..)).trans (congrArg (M.act _ _) ?_)))
  refine (congrArg X.self.fn ((value_of (g := ψ.deg b - ψ.deg a) (ψ.mem (φ.mem n))).trans (funext fun i => ?_))).trans (GaussianFoundations.Laurent.UltraPower.map_mk ..).symm
  obtain ⟨s, rfl⟩ := (GaussianFoundations.Laurent.UltraPower.mk_surjective Grand.Variety.late).comp_left s
  exact (congrArg _ (GaussianFoundations.Laurent.UltraPower.map_mk ..)).trans ((GaussianFoundations.Laurent.UltraPower.map_mk ..).trans (GaussianFoundations.Laurent.UltraPower.map_mk f.hom.change.hom _).symm)

theorem corner_eq {r} (F : f.Frobenius r) (dom : H.1 ∘ f.stretch r ∈ Deg h) (q : f.lines.Fits H₀ H) (o g) :
    ((M.restrict F.hom dom).twist o).rows q g = M.rows k (F.hom.isPull.deg dom (g + o)) := by
  have same {φ φ' : Deg H₀ → Deg h} {ψ ψ' : X₀.self.Fn → X.self.Fn} (e : φ = φ') (e' : ψ = ψ') {x y z x' y' z'} :
      (⟨fun a => M.obj (φ a), fun _ _ s => M.act _ _ (ψ s), x, @y, @z⟩ : SecMod R X₀ H₀) = ⟨fun a => M.obj (φ' a), fun _ _ s => M.act _ _ (ψ' s), x', @y', @z'⟩ := by subst e e'; rfl
  refine same (φ := fun a => F.hom.isPull.deg dom (q.up a + g + o)) (ψ := fun s => F.hom.up (f.pull s)) (φ' := (k.up · + F.hom.isPull.deg dom (g + o))) (ψ' := f.pull)
    (funext fun a => by rw [add_assoc, map_add]; exact congrArg (· + _) (Subtype.ext (funext fun _ => congrArg a.1 (f.fst_stretch ..)))) (funext fun s => ?_)
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  simp only [Model.Hom.up, Diagonal.Seeds.twice, Product.pull, mk₂_apply, GaussianFoundations.Laurent.UltraPower.map_mk, Function.comp_def, F.old]

abbrev offset (p : Deg h) (N : ℕ) (K : ℚ) (j : ℕ) (s : ι → Bool) : Deg h := Product.back k (vertex (K / 2) s) + ((N + 1 + j) • p + N • (K : ℝ) • k.ends)

theorem offset_eq {r : ℚ} (pos : 0 ≤ r) (F : f.Frobenius r) (dom : H.1 ∘ f.stretch r ∈ Deg h) (q : f.lines.Fits H₀ H) (p N K j s) :
    F.hom.isPull.deg dom (offset q p N K j s) = offset k (F.hom.isPull.deg dom p) N (K * r) j s := by
  have tip (e) : F.hom.isPull.deg dom (q.tip e) = (r : ℝ) • k.tip e := Subtype.ext <| funext fun x => by
    change Line.pole f.υ e (f.stretch r x) = r * Line.pole f.υ e x
    obtain ⟨i, _ | _⟩ := e <;> simp [Line.pole, mul_max_of_nonneg, pos]
  have corner i : vertex (K * r / 2) s i = vertex (K / 2) s i * r := by unfold vertex; cases s i <;> simp [mul_div_right_comm]
  simp only [offset, Product.back, Lines.Fits.ends, map_add, map_neg, map_nsmul, map_smul, map_sum, tip, corner, Rat.cast_mul, mul_smul, smul_sum]

theorem offset_mem {p a : Deg h} {N j : ℕ} {K : ℚ} (K0 : 0 ≤ K) (nef : p ∈ (X.self.all.rich h).nef) (ends : Dom (X.self.all.rich h) p ((K : ℝ) • k.ends)) (dom : Dom (X.self.all.rich h) ((2⁻¹ : ℝ) • p) a)
    (le : j ≤ d) (s) : a + offset k p N K j s ∈ upTo (X.self.all.rich h) (2 * N + d + 2) p := by
  have back : Dom (X.self.all.rich h) ((2⁻¹ : ℝ) • p) (Product.back k (vertex (K / 2) s)) :=
    ((k.dom_offset (c := fun e => bif e.2 then (vertex (K / 2) s e.1 : ℚ) else 0) (x := 2⁻¹ * K) fun (i, b) => by
      unfold vertex; cases b <;> cases s i <;> simp [div_eq_inv_mul, K0, abs_of_nonneg]).neg.mono (smul_smul (2⁻¹ : ℝ) K k.ends ▸ (ends.smul (x := 2⁻¹) (by simp)).2)).congr rfl
        (by simp [Product.back, Lines.Fits.offset, Fintype.sum_prod_type])
  exact upTo_mono nef (by omega : 2 * N + j + 2 ≤ _) ⟨by convert add_mem (add_mem dom.1 back.1) (add_mem (nsmul_mem ends.1 N) (nsmul_mem nef j)) using 1; unfold offset; module,
    by convert add_mem (add_mem dom.2 back.2) (nsmul_mem ends.2 N) using 1; unfold offset; module⟩

variable (ι d₀ d) in
set_option maxHeartbeats 800000 in
theorem exists_nearlyRegular_corner (W : ℕ) : ∀ᶠ C : ℝ in atTop, ∀ᶠ K in atTop, ∀ {P₀ P I : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d}
    {f : Product ι X₀ X} {H₀ h 𝒱} {M : SecMod (FormsAsCovers.Bound.Flat.Values.R 𝒱) X h} {g : I → Deg h} {e A m} (k : f.lines.Fits H₀ h) (o a), 0 ≤ h.1 → e ∈ Set.Icc 0 m →
    Subquotient₃.IsNearlyRegularOnWindow M g (K + d + 1) e A (fun _ => m) → letI s := upTo (X.self.all.rich h) W ((convex P).polar h); (k.up a + o ∈ s → len ((M.rows k o).obj a) ≤ C * m) ∧
      ∀ (𝔹) [Same (X₀.self.all.axes H₀) 𝔹], (∀ i < d₀ + 2, k.up (a + i • 𝔹.h) + o ∈ s) → Robustness.Ranks.koszulHomologyLength₃ 𝔹 (M.rows k o).ground a ≤ C * e := by
  obtain ⟨D, round⟩ := exists_roundings d (W + d)
  filter_upwards [eventually_ge_atTop (cost d W * ((d + 1) * (2 + D)) + D), eventually_ge_atTop ((2 ^ (d₀ + 1) * (d₀ + 2) + 2 * Robustness.Ranks.weight d₀) * D : ℝ)] with C one two
  refine (eventually_ge_atTop D).mono fun K far => ?_
  intro P₀ P I _ _ _ X₀ X f H₀ h 𝒱 M g e A m k o a pos ⟨e0, small⟩ ripe
  have even := ripe.isEven pos small le_rfl; have nef := even.ample.nef; have m0 := e0.trans small; have := cost_twist_constant_pos d W
  obtain ⟨U, ρ⟩ := exists_retraction X
  obtain ⟨S⟩ : Nonempty (Power 𝒱.R U) := inferInstance
  obtain ⟨E, r⟩ := (round K far ρ S even).1
  refine ⟨fun mem => (r.len_le (upTo_mono nef le_self_add mem)).1.trans ?_, fun 𝔹 _ mem => ?_⟩
  · have start : size ((convex P).polar h) E ≤ (d + 1) * (2 * m + D * e) := (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ (2 * m + D * e) fun i k => have k := mem_range_succ_iff.1 k
      (r.len_le (nsmul_upTo nef (by omega))).2.trans (add_le_add (even.len_le i k) le_rfl)).trans_eq (by simp; ring))
    grw [le_of_abs_le (Frame.abs_chi_le_row ..), row_le (K := W) nef (.of_nef mem.1 (by rw [Nat.cast_smul_eq_nsmul]; exact mem.2)) E, start, small]
    linear_combination m * one
  obtain ⟨Z, u, v, near⟩ := r.near
  refine ((Spanned.rows (s := upTo _ W _) (η := D * e) k ⟨E, Z, u, v, fun a i => ?_⟩ o).corner_koszulDefect_le mem).trans (by linear_combination e * two)
  obtain ⟨iso, l⟩ := near a (upTo_mono nef le_self_add i)
  exact ⟨(isoError_eq_zero_iff.2 iso).trans_le (by positivity), le_of_add_le_of_nonneg_left l (Frame.irreg_nonneg ..), le_of_add_le_of_nonneg_right l (isoError_nonneg _)⟩

end FormsAsCovers.Summit.Far.Global
