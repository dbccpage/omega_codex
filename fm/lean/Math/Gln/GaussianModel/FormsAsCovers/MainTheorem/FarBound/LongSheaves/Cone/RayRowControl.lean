import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Blocks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational _root_.FormsAsCovers.Summit.Far.Line Subquotient₃ Tests.Filtration
open Robustness.Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂)
open Robustness.Hodge (Idx)
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open Words (Pair length)
open scoped NNReal ENNReal Grand.GradedComplexes

attribute [local instance] Abelian.hasFiniteBiproducts

theorem coef_of {B σ : Type} [Ring B] [LinearOrder σ] {x : σ → Subring.center B} (S : AddSubgroup B) (m : ∀ i, (x i).1 ∈ S) (U T) : (Koszul.coef x U T).1 ∈ S := by
  rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]
  exact sum_mem fun i _ => by split; exacts [zsmul_mem (m i) _, zero_mem _]

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {M : GrMod 𝒜 (Spaces R)} {O O' : Spaces R} {c : G}
open Transport.Frame (points rowModuleFunctor)
open Robustness.Hodge

def onPoints : (O ⟶ O') →+ (points R).obj O.obj →ₗ[R] (points R).obj O'.obj := ModuleCat.homAddEquiv.toAddMonoidHom.comp ((isFinite R).ι ⋙ points R).mapAddHom

theorem onPoints_comp {V} (f : O ⟶ O') (g : O' ⟶ V) (v) : onPoints g (onPoints f v) = onPoints (f ≫ g) v := congr($(((points R).map_comp f.hom g.hom).symm) v)

theorem rank_le_flaw_of_bounds_le_ker (φ : O ⟶ O') (p : ℕ) (g : (Idx r p → ((rowModuleFunctor R 𝒜).obj M).obj (c + p • 𝔸.h)) →ₗ[R] (points R).obj O'.obj)
    (a : (onPoints φ).range ≤ (cycles 𝔸 ((rowModuleFunctor R 𝒜).obj M) p (c + p • 𝔸.h)).map g)
    (b : bounds 𝔸 ((rowModuleFunctor R 𝒜).obj M) p (c + p • 𝔸.h) ≤ g.ker) : rank φ ≤ koszulHomologyLength₃ 𝔸 M c :=
  (ENNReal.ofReal_le_ofReal_iff koszulHomologyLength_nonneg₂).1 <| ((Transport.Frame.erank_points φ).symm.trans (Transport.Frame.erank_eq _)).trans_le <|
    ((QuaternionForms.Gauge.mono _ a (LinearMap.le_ker_iff_map.1 b).le).trans (QuaternionForms.Gauge.map_le ..)).trans (homology_le_koszulDefect p)

theorem rank_le_defect_of_comp_eq_zero {a} (e : a = c + 0 • 𝔸.h) (φ : O ⟶ M.obj a) (z : ∀ U T, φ ≫ M.act a (a + 𝔸.h) (Koszul.coef 𝔸.cen U T).1 = 0) : rank φ ≤ koszulHomologyLength₃ 𝔸 M c := by
  subst e
  refine rank_le_flaw_of_bounds_le_ker φ 0 (.proj ⟨∅, rfl⟩) (fun _ ⟨v, e⟩ => ⟨fun _ => onPoints φ v, funext fun U => (delta_apply ..).trans (sum_eq_zero fun T _ => ?_), e⟩) ?_
  · exact (onPoints_comp φ (M.act _ _ _) v).trans (by rw [z, map_zero]; rfl)
  rintro _ ⟨v, rfl⟩; exact (delta_apply ..).trans (sum_eq_zero fun T => absurd T.2 (by omega))

theorem rank_le_flaw_of_koszul_comp_eq_zero {b} (e : b = c + (r + 1) • 𝔸.h) (φ : M.obj b ⟶ O) (z : ∀ U T, M.act (b - 𝔸.h) b (Koszul.coef 𝔸.cen U T).1 ≫ φ = 0) : rank φ ≤ koszulHomologyLength₃ 𝔸 M c := by
  subst e
  refine rank_le_flaw_of_bounds_le_ker φ (r + 1) (onPoints φ ∘ₗ .proj ⟨univ, by simp⟩)
    (fun _ ⟨v, e⟩ => ⟨fun _ => v, funext fun U => absurd U.1.card_le_univ (by have := U.2; rw [Fintype.card_fin]; omega), e⟩) ?_
  rintro _ ⟨v, rfl⟩
  exact (congrArg (onPoints φ) (delta_apply ..)).trans ((map_sum ..).trans (sum_eq_zero fun T _ => (onPoints_comp (M.act _ _ _) φ _).trans (by rw [z, map_zero]; rfl)))

end

variable {N N' N'' : Type} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup N'] [Module 𝒱.R N'] [AddCommGroup N''] [Module 𝒱.R N''] {e η : ℝ≥0} {d : ℕ}

section
variable {P : Pair N 𝒱} {Q : Pair N' 𝒱} {S : Pair N'' 𝒱} {f : N →ₗ[𝒱.R] N'} {g : N' →ₗ[𝒱.R] N''}

variable (P Q f e) in
structure Close : Prop extends Sends P Q f where
  le : length 𝒱 (P.hi ⊓ Q.lo.comap f) P.lo + length 𝒱 Q.hi (P.hi.map f ⊔ Q.lo) ≤ e

theorem close_iff (s : Sends P Q f) : Close e P Q f ↔ isoError (onPairs P Q f) ≤ e := by
  have a : length 𝒱 (P.hi ⊓ Q.lo.comap f) P.lo ≠ ∞ := ne_top_of_le_ne_top P.finite ((length 𝒱).mono_left inf_le_left)
  have b : length 𝒱 Q.hi (P.hi.map f ⊔ Q.lo) ≠ ∞ := (divide Q _).finite
  refine Iff.trans ⟨(·.le), .mk s⟩ ((ENNReal.toReal_le_toReal (by finiteness) (by simp)).symm.trans (iff_of_eq (congrArg (· ≤ _) ?_)))
  rw [ENNReal.toReal_add a b, isoError_eq, len_coker s, len_pair, real_split P.finite s.lo, rank_pairs s]; ring

theorem Close.error (h : Close e P Q f) : isoError (onPairs P Q f) ≤ e := (close_iff h.1).1 h

theorem Close.comp (h : Close e P Q f) (k : Close η Q S g) : Close (e + η) P S (g ∘ₗ f) := (close_iff (h.1.comp k.1)).2 <| by
  have a := h.error; have b := k.error
  rw [← h.1.comp_eq k.1]; rw [isoError_eq] at *; push_cast; linarith [rank_sylvester (onPairs P Q f) (onPairs Q S g)]

theorem Close.len_le (h : Close e P Q f) : |len (spaceOf P) - len (spaceOf Q)| ≤ e := by
  have a := h.error
  rw [isoError_eq] at a; rw [abs_le]; constructor <;> linarith [rank_le_src (onPairs P Q f), rank_le_tgt (onPairs P Q f)]

end

section
variable {𝔽 : Type} [Ring 𝔽] (x : Fin (d + 1) → Subring.center 𝔽) (P : ℤ → Pair N 𝒱) (u : ℤ → ℤ → 𝔽 → Module.End 𝒱.R N)

def stepOf (p q : ℤ) := biproduct.matrix fun (T : Idx d p) (U : Idx d q) => onPairs (P p) (P q) (u p q (Koszul.coef x U.1 T.1).1)

def defect : ℝ := ∑ p ∈ range (d + 2), (Fintype.card (Idx d p) * len (spaceOf (P p)) - rank (stepOf x P u p (p + 1)) - rank (stepOf x P u (p - 1) p))

variable (d) in
def rayRowConstant : ℕ := (d + 2) * (5 * 2 ^ (d + 1))

variable {x P u} in
theorem defect_near {Q : ℤ → Pair N' 𝒱} {v : ℤ → ℤ → 𝔽 → Module.End 𝒱.R N'} (f : ℤ → N →ₗ[𝒱.R] N') (close : ∀ p ∈ Icc (-1 : ℤ) (d + 2), Close e (P p) (Q p) (f p)) (S : AddSubgroup 𝔽) (mem : ∀ i, (x i).1 ∈ S)
    (comm : ∀ p ∈ Icc (-1 : ℤ) (d + 1), ∀ s ∈ S, Sends (P p) (P (p + 1)) (u p (p + 1) s) ∧ Sends (Q p) (Q (p + 1)) (v p (p + 1) s) ∧
      f (p + 1) ∘ₗ u p (p + 1) s = v p (p + 1) s ∘ₗ f p) : |defect x P u - defect x Q v| ≤ rayRowConstant d * e := by
  have card p : (Fintype.card (Idx d p) : ℝ) ≤ 2 ^ (d + 1) := mod_cast (Fintype.card_subtype_le _).trans (by simp)
  have big p (m : p ∈ Icc (-1 : ℤ) (d + 2)) : isoError (biproduct.map fun _ : Idx d p => onPairs (P p) (Q p) (f p)) ≤ 2 ^ (d + 1) * e := by
    have size (V : Spaces 𝒱.R) : len (⨁ fun _ : Idx d p => V) = Fintype.card (Idx d p) * len V := by simp [len_biproduct]
    grw [← card p, ← (close p m).error]
    rw [isoError_eq, isoError_eq, size, size, rank_diagonal]; exact le_of_eq (by ring)
  have key p q (eq : q = p + 1) (m : p ∈ Icc (-1 : ℤ) (d + 1)) : |rank (stepOf x P u p q) - rank (stepOf x Q v p q)| ≤ 2 * (2 ^ (d + 1) * e) := by
    have square : stepOf x P u p q ≫ biproduct.map (fun _ => onPairs (P q) (Q q) (f q)) = biproduct.map (fun _ => onPairs (P p) (Q p) (f p)) ≫ stepOf x Q v p q := by
      subst eq
      rw [stepOf, stepOf, biproduct.matrix_map, biproduct.map_matrix]
      refine congrArg _ (funext₂ fun T U => ?_)
      obtain ⟨a, b, c⟩ := comm p m _ (coef_of S mem U.1 T.1)
      rw [a.comp_eq (close _ (by grind)).1, (close _ (by grind)).1.comp_eq b, c]
    have a := big p (by clear * - m; grind); have b := big q (by clear * - m eq; grind)
    generalize biproduct.map (fun _ : Idx d p => onPairs (P p) (Q p) (f p)) = α at a square
    generalize biproduct.map (fun _ : Idx d q => onPairs (P q) (Q q) (f q)) = β at b square
    rw [isoError_eq] at a b; rw [abs_le]
    constructor <;> linarith only [a, b, congrArg rank square, rank_sylvester (stepOf x P u p q) β, rank_sylvester α (stepOf x Q v p q), rank_comp_le_left (stepOf x P u p q) β,
      rank_comp_le_right α (stepOf x Q v p q), rank_le_src α, rank_le_tgt α, rank_le_src β, rank_le_tgt β]
  rw [defect, defect, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (5 * 2 ^ (d + 1) * e : ℝ) fun p m => ?_).trans_eq (by simp [rayRowConstant]; ring))
  rw [mem_range] at m
  have a := key p _ rfl (mem_Icc.2 (by omega)); have b := key (p - 1) p (by ring) (mem_Icc.2 (by omega))
  have c : |Fintype.card (Idx d p) * (len (spaceOf (P p)) - len (spaceOf (Q p)))| ≤ 2 ^ (d + 1) * e := by grw [abs_mul, Nat.abs_cast, (close p (mem_Icc.2 (by omega))).len_le, card]
  rw [abs_le] at a b c ⊢; constructor <;> linarith only [a, b, c]

end

variable {P : Type} [Divisors P] {X : Summit.Model P d} {H : (Summit.convex P).Convex} (M : Sheet N X H 𝒱) {a b c A : Deg H} {𝔸 : Axes (X.self.all.deg H) d} {L : ℕ}

def coords (𝔸 : Axes (X.self.all.deg H) d) (i : Fin (d + 1)) : Subring.center X.self.Fn :=
  ⟨_, Diagonal.PartialClassEmbedding.fn_central ⟨_, Transport.Frame.value_central (𝔸.central i)⟩⟩

theorem coords_mem (e : b - a = 𝔸.h) (i) : (coords 𝔸 i).1 ∈ sectionsOfDegree X H (b - a) := e ▸ Diagonal.PartialClassEmbedding.fn_mem (value_mem (𝔸.mem i))

theorem act_coef (e : b - a = 𝔸.h) (U T) : M.mod.ground.act a b (Koszul.coef 𝔸.cen U T).1 = onPairs (M.row a) (M.row b) (M.u (Koszul.coef (coords 𝔸) U T).1) := by
  rw [coef_value X.self.fn 𝔸 (coords 𝔸) fun _ => rfl]; exact M.mod.ground_act (by rw [e]; exact Robustness.Hodge.coef_mem U T)

theorem coef_le {Y Z : Submodule 𝒱.R N} (l : ∀ i, Y ≤ Z.comap (M.u (coords 𝔸 i))) (U T) : Y ≤ Z.comap (M.u (Koszul.coef (coords 𝔸) U T).1) := fun v m => by
  obtain ⟨s, k, e⟩ := coef_of ((Z.toAddSubgroup.comap ((LinearMap.evalAddMonoidHom v).comp (M.hom (a := ⟨0⟩) (b := ⟨𝔸.h⟩)))).map (sectionsOfDegree X H (𝔸.h - 0)).subtype)
    (fun i => ⟨⟨_, coords_mem (sub_zero 𝔸.h) i⟩, l i m, rfl⟩) U T
  rw [← e]; exact k

theorem flaw_ground_eq_defect : koszulHomologyLength₃ 𝔸 M.mod.ground c = defect (coords 𝔸) (fun p => M.row (c + p • 𝔸.h)) fun _ _ => M.u := by
  have key {p q : ℤ} {a b} (x : a = c + p • 𝔸.h) (y : b = c + q • 𝔸.h) (e : b - a = 𝔸.h) :
      deltaRank 𝔸 M.mod.ground p q a b = rank (stepOf (coords 𝔸) (fun p => M.row (c + p • 𝔸.h)) (fun _ _ => M.u) p q) := by
    subst x y; exact congrArg (rank <| biproduct.matrix ·) (funext₂ fun _ _ => act_coef M e ..)
  refine (flaw_eq_sum_ranks ..).trans (sum_congr rfl fun p _ => congrArg₂ _ (congrArg₂ _ (by simp only [natCast_zsmul]) ?_) ?_) <;> apply key <;> module

theorem sends_le (l : a.1 ≤ b.1) : Sends (M.row a) (M.row b) .id := by
  simpa only [M.action.one] using! M.sends (Diagonal.one_mem_secs_of_nonneg (X := X) (D := (b - a).1) (sub_nonneg.2 l))

abbrev between (l : a.1 ≤ b.1) : Pair N 𝒱 := ⟨(M.row a).hi ⊔ (M.row b).lo, (M.row b).lo,
  ne_top_of_le_ne_top (M.row a).finite (((length 𝒱).sup_self ..).trans_le ((length 𝒱).anti_right (sends_le M l).lo))⟩

abbrev relax (pos : 0 ≤ A.1) : Sheet N X H 𝒱 := { M with
  row a := between M (a := a) (b := a + A) (le_add_of_nonneg_right pos)
  sends {a b _} m := have k := (M.sends (a := a + A) (b := b + A) (by rwa [add_sub_add_right_eq_sub])).lo
    ⟨sup_le ((M.sends m).hi.trans (Submodule.comap_mono le_sup_left)) (k.trans (Submodule.comap_mono le_sup_right)), k⟩ }

variable (d L) in
def spread : ℕ := (d + 2) ^ L

theorem le_spread {x : Fin (d + 1) → ℝ≥0∞} {y} (a : ∀ i, x i ≤ ↑(spread d L * η)) (b : y ≤ (η : ℝ≥0∞)) : ∑ i, x i + y ≤ ↑(spread d (L + 1) * η) := by
  have : (η : ℝ≥0∞) ≤ ↑(spread d L * η) := mod_cast le_mul_of_one_le_left' (mod_cast Nat.one_le_pow _ _ (by omega))
  grw [sum_le_card_nsmul _ _ _ fun i _ => a i, b.trans this]; exact le_of_eq (by simp [spread]; ring)

variable (zero : ∀ i, (coords 𝔸 i).1 ∈ sectionsOfDegree X H (𝔸.h - A))
include zero

theorem torsion_le (fair : ∀ j : ℤ, j.natAbs ≤ L + d → koszulHomologyLength₃ 𝔸 M.mod.ground (b + j • 𝔸.h) ≤ η) :
    length 𝒱 ((M.row b).hi ⊓ (M.row (b + L • A)).lo) (M.row b).lo ≤ ↑(spread d L * η) := by
  induction L generalizing b with
  | zero => exact (QuaternionForms.Gauge.eq_zero _ (by simp)).trans_le bot_le
  | succ L ih =>
  let Z := ⨅ i, (M.row (b + 𝔸.h)).lo.comap (M.u (coords 𝔸 i))
  have mem := coords_mem (𝔸 := 𝔸) (add_sub_cancel_left b _)
  refine (length_via Z).trans ((add_le_add_left (QuaternionForms.Gauge.iInf_le_sum ..) _).trans (le_spread (fun i => ?_) ?_))
  · rw [← QuaternionForms.Gauge.map_left]
    exact (QuaternionForms.Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (inf_le_inf (M.sends (mem i)).hi (M.sends (by convert zero i using 2; module)).lo))).trans
      (ih fun j l => le_of_eq_of_le (congrArg _ (by module)) (fair (j + 1) (by omega)))
  let K : Pair N 𝒱 := ⟨(M.row b).hi ⊓ Z, (M.row b).lo, ne_top_of_le_ne_top (M.row b).finite ((length 𝒱).mono_left inf_le_left)⟩
  have s : Sends K (M.row b) .id := sends_id inf_le_left le_rfl
  refine (QuaternionForms.Gauge.mono_left _ (inf_le_inf_right Z inf_le_left)).trans ((ENNReal.toReal_le_toReal K.finite (by simp)).1 ((rank_pairs s).ge.trans
    ((rank_le_defect_of_comp_eq_zero (𝔸 := 𝔸) (M := M.mod.ground) (a := b) (c := b + (0 : ℤ) • 𝔸.h) (by simp) (onPairs K (M.row b) .id) fun U T => ?_).trans (fair 0 (by simp)))))
  have t := M.sends (coef_of _ mem U T)
  rw [act_coef M (add_sub_cancel_left ..)]; exact (s.comp_eq t).trans (onPairs_zero (s.comp t) (coef_le M (fun i => inf_le_right.trans (iInf_le _ i)) U T))

theorem fills_le (fair : ∀ j : ℤ, j.natAbs ≤ L + d → koszulHomologyLength₃ 𝔸 M.mod.ground (b + j • 𝔸.h) ≤ η) :
    length 𝒱 (M.row b).hi ((M.row (b - L • A)).hi ⊔ (M.row b).lo) ≤ ↑(spread d L * η) := by
  induction L generalizing b with
  | zero => exact (QuaternionForms.Gauge.eq_zero _ (by simp)).trans_le bot_le
  | succ L ih =>
  let Z := ⨆ i, (M.row (b - 𝔸.h)).hi.map (M.u (coords 𝔸 i))
  have mem := coords_mem (𝔸 := 𝔸) (sub_sub_cancel b _)
  grw [QuaternionForms.Gauge.triangle _ _ (Z ⊔ (M.row b).lo), QuaternionForms.Gauge.sup_le_add, QuaternionForms.Gauge.eq_zero (X := (M.row b).lo) (Y := _ ⊔ (M.row b).lo) _ le_sup_right, add_zero, add_comm]
  refine (add_le_add_left (QuaternionForms.Gauge.iSup_le_sum ..) _).trans (le_spread (fun i => ?_) ?_)
  · rw [QuaternionForms.Gauge.map_left]
    exact (QuaternionForms.Gauge.anti_right _ (sup_le ((M.sends (by convert zero i using 2; module)).hi.trans (Submodule.comap_mono le_sup_left))
      ((M.sends (mem i)).lo.trans (Submodule.comap_mono le_sup_right)))).trans (ih fun j l => le_of_eq_of_le (congrArg _ (by module)) (fair (j - 1) (by omega)))
  have s : Sends (M.row b) (divide (M.row b) Z) .id := sends_id le_rfl le_sup_right
  refine (ENNReal.toReal_le_toReal (divide (M.row b) Z).finite (by simp)).1 ((rank_pairs s).ge.trans
    ((rank_le_flaw_of_koszul_comp_eq_zero (𝔸 := 𝔸) (M := M.mod.ground) (b := b) (c := b + (-(d + 1) : ℤ) • 𝔸.h) (by module) (onPairs (M.row b) (divide (M.row b) Z) .id) fun U T => ?_).trans (fair (-(d + 1)) (by omega))))
  have t := M.sends (coef_of _ mem U T)
  rw [act_coef M (sub_sub_cancel ..)]
  exact (t.comp_eq s).trans (onPairs_zero (t.comp s) (coef_le M (fun i => Submodule.map_le_iff_le_comap.1 (le_sup_of_le_left (le_iSup_of_le i le_rfl))) U T))

variable (pos : 0 ≤ (L • A).1) (gap : (b - c).1 ∈ Set.Icc 0 (L • A).1)
include gap

theorem close_relax (fair : ∀ j : ℤ, j.natAbs ≤ L + d → koszulHomologyLength₃ 𝔸 M.mod.ground (b + j • 𝔸.h) ≤ η) : letI B := between M (a := b) (b := c + L • A) (sub_le_iff_le_add'.1 gap.2)
    Close (spread d L * η) (M.row b) B .id ∧ Close (spread d L * η) ((relax M pos).row c) B .id := by
  have le : c.1 ≤ b.1 := sub_nonneg.1 gap.1
  refine ⟨⟨sends_id le_sup_left (sends_le M (sub_le_iff_le_add'.1 gap.2)).lo, ?_⟩, sends_id (sup_le_sup_right (sends_le M le).hi _) le_rfl, ?_⟩ <;>
    simp only [Submodule.map_id, Submodule.comap_id, QuaternionForms.Gauge.self, QuaternionForms.Gauge.eq_zero _ inf_le_right, add_zero, zero_add]
  · exact (QuaternionForms.Gauge.mono_left _ (inf_le_inf_left _ (sends_le M (add_le_add_left le _)).lo)).trans (torsion_le M zero fair)
  grw [QuaternionForms.Gauge.sup_sup, QuaternionForms.Gauge.self, add_zero]
  exact (QuaternionForms.Gauge.anti_right _ (sup_le_sup (sends_le M (sub_le_comm.1 gap.2)).hi (sends_le M (sub_le_iff_le_add'.1 gap.2)).lo)).trans (fills_le M zero fair)

theorem len_and_flaw_relax_le (fair : ∀ j : ℤ, j.natAbs ≤ L + d + d + 2 → koszulHomologyLength₃ 𝔸 M.mod.ground (b + j • 𝔸.h) ≤ η) :
    koszulHomologyLength₃ 𝔸 (relax M pos).mod.ground c ≤ (1 + 2 * rayRowConstant d * spread d L) * η ∧ len ((relax M pos).mod.obj c) ≤ len (M.mod.obj b) + 2 * spread d L * η := by
  have gaps (p : ℤ) : (b + p • 𝔸.h - (c + p • 𝔸.h)).1 ∈ Set.Icc 0 (L • A).1 := by rwa [add_sub_add_right_eq_sub]
  have close p (m : p ∈ Icc (-1 : ℤ) (d + 2)) := close_relax M (η := η) zero pos (gaps p) fun j l =>
    le_of_eq_of_le (congrArg _ (by module)) (fair (p + j) (by rw [mem_Icc] at m; omega))
  have next {s} (m : s ∈ sectionsOfDegree X H 𝔸.h) {a b} (e : b - a = 𝔸.h) : s ∈ sectionsOfDegree X H (b - a) := e ▸ m
  let B p := between M (a := b + p • 𝔸.h) (b := c + p • 𝔸.h + L • A) (sub_le_iff_le_add'.1 (gaps p).2)
  have sends p {s} (m : s ∈ sectionsOfDegree X H 𝔸.h) : Sends (B p) (B (p + 1)) (M.u s) :=
    have k : (B p).lo ≤ (B (p + 1)).lo.comap (M.u s) := (M.sends (next m (by module))).lo
    ⟨sup_le ((M.sends (next m (by module))).hi.trans (Submodule.comap_mono le_sup_left)) (k.trans (Submodule.comap_mono le_sup_right)), k⟩
  have mem i : (coords 𝔸 i).1 ∈ sectionsOfDegree X H 𝔸.h := sub_zero 𝔸.h ▸ coords_mem (sub_zero _) i
  have x := defect_near (u := fun _ _ => M.u) (v := fun _ _ => M.u) (Q := B) _ (fun p m => (close p m).1) _ mem fun p _ s m => ⟨M.sends (next m (by module)), sends p m, rfl⟩
  have y := defect_near (u := fun _ _ => M.u) (v := fun _ _ => M.u) (Q := B) _ (fun p m => (close p m).2) _ mem fun p _ s m => ⟨(relax M pos).sends (next m (by module)), sends p m, rfl⟩
  rw [← flaw_ground_eq_defect] at x; rw [← flaw_ground_eq_defect (relax M pos)] at y
  obtain ⟨u, v⟩ := close_relax M zero pos gap fun j l => fair j (by omega)
  have z := fair 0 (by simp); rw [zero_smul, add_zero] at z
  replace u := u.len_le; replace v := v.len_le; push_cast at x y u v
  exact ⟨by linarith only [neg_le_of_abs_le x, le_of_abs_le y, z], by linarith only [neg_le_of_abs_le u, le_of_abs_le v]⟩

end FormsAsCovers.Summit.Far.Wide
