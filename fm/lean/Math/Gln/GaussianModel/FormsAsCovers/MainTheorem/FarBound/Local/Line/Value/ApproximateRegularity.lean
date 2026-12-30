import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.FreeModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Families

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing Transport Finset GenericFibreTheory.Rational Tests.Filtration Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowModuleFunctor)
open Robustness.Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂)
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ} {𝔸 𝔸₁ 𝔸₂ : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {a b g : G}

abbrev Family.koszul (le : 2 ^ (r + 1) ≤ n) (x : Fin (r + 1) → Subring.center B) (m : ∀ i, (x i).1 ∈ 𝒜 g) : Family 𝒜 n where
  J := KoszulIndex r
  card := by simpa
  g := g
  D := Koszul.coef x
  mem _ _ := by rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem fun i _ => by split; exacts [zsmul_mem (m i) _, zero_mem _]
  sq U T := Subtype.ext <| by
    have : Koszul.d x (Koszul.d x (Pi.single T (1 : B))) U = 0 := by simp
    simp only [Koszul.d_eq_sum] at this
    simpa [Pi.single_apply, Subring.smul_def] using this
  first := ⟨∅, fun _ => by simp [Koszul.coef]⟩

abbrev Family.pair (le : 4 ≤ n) (x y : Subring.center B) (p : x.1 ∈ 𝒜 g) (q : y.1 ∈ 𝒜 g) : Family 𝒜 n where
  J := Fin 4
  card := by simpa
  g := g
  D := ![0, ![x, 0, 0, 0], ![y, 0, 0, 0], ![0, y, -x, 0]]
  mem i j := by fin_cases i <;> fin_cases j <;> simp [p, q]
  sq i j := by fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, mul_comm]
  first := ⟨0, fun _ => rfl⟩

def Family.Exact (F : Family 𝒜 n) (N : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : Prop := (F.op N a (a + F.g)).ker ≤ (F.op N (a - F.g) a).range

section
variable {A V : Type} [Ring A] [AddCommGroup V] [Module A V] {N : GrMod 𝒜 (ModuleCat.{0} R)} {φ : B →+* A} {τ : ∀ a, N.obj a →+ V}
  (act : ∀ {a b x} v, x ∈ 𝒜 (b - a) → τ b (N.act a b x v) = φ x • τ a v)
include act

theorem Family.map_op (F : Family 𝒜 n) (e : a + F.g = b) (v i) : τ b (F.op N a b v i) = ∑ j, φ (F.D i j) • τ a (v j) := by
  rw [op_apply, map_sum]; exact sum_congr rfl fun j _ => act _ (by simpa [← e] using F.mem i j)

theorem map_koszul (le : 2 ^ (r + 1) ≤ n) {x : Fin (r + 1) → Subring.center B} (m : ∀ i, (x i).1 ∈ 𝒜 g) {y : _ → Subring.center A} (old : ∀ i, φ (x i) = y i) (e : a + g = b)
    (v U) : τ b ((Family.koszul le x m).op N a b v U) = Koszul.d y (τ a <| v ·) U := by
  rw [Family.map_op act _ e, Koszul.d_eq_sum]
  refine sum_congr rfl fun T _ => congrArg (· • _) (show φ (Koszul.coef x U T).1 = (Koszul.coef y U T).1 from ?_)
  simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [old]

theorem gap_pair (le : 4 ≤ n) {x y : Subring.center B} (p : x.1 ∈ 𝒜 g) (q : y.1 ∈ 𝒜 g) (inj : Function.Injective (τ a)) {t} (hx : φ x = 1) (hy : φ y = t)
    (meet : ∀ u v, t • τ a u = τ a v → ∃ w, τ (a - g) w = τ a u) (join : ∀ u, ∃ v w, t • τ (a - g) v + τ (a - g) w = τ a u) : (Family.pair le x y p q).Exact N a := by
  intro v z
  have eq i := ((Family.pair le x y p q).map_op act rfl v i).symm.trans ((congrArg _ (congrFun z i)).trans (map_zero _))
  have one : τ a (v 0) = 0 := by simpa [Fin.sum_univ_four, hx] using eq 1
  have two : t • τ a (v 1) = τ a (v 2) := by simpa [Fin.sum_univ_four, hx, hy, add_neg_eq_zero] using eq 3
  obtain ⟨⟨u, e⟩, w, o, k⟩ := And.intro (meet _ _ two) (join (v 3))
  refine ⟨![u, w, -o, 0], funext fun i => inj ((Family.map_op act _ (sub_add_cancel ..) _ i).trans ?_)⟩
  fin_cases i <;> simp [Fin.sum_univ_four, hx, hy, one, two, e, k]

end

theorem gauge_kos {M : GrMod 𝒜 (Spaces R)} {η} (h : ∀ p ≤ r + 1, koszulHomologyLength₃ 𝔸 M (a - p • 𝔸.h) ≤ η) :
    Grand.ParametrisedFamilies.gauge R (kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) a (a + 𝔸.h)).ker (kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) (a - 𝔸.h) a).range ≤ .ofReal ((r + 2) * η) := by
  rw [show (r + 2) * η = #(univ : Finset (Fin (r + 2))) • η by simp, ENNReal.ofReal_nsmul]
  refine (((Grand.ParametrisedFamilies.gauge R).anti_right (Y' := ⨅ p : Fin (r + 2), (bounds 𝔸 ((rowModuleFunctor R 𝒜).obj M) p.1 a).comap (Robustness.Hodge.part _ _ a)) fun v m => ?_).trans
    (((Grand.ParametrisedFamilies.gauge R).iInf_le_sum ..).trans (sum_le_card_nsmul _ _ _ fun p _ => ?_)))
  · have (p : ℕ) (l : p ≤ r + 1) : ∃ w, ∀ T : KoszulIndex r, #T = p → kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) (a - 𝔸.h) a w T = v T := by
      obtain ⟨w, e⟩ := (Submodule.mem_iInf _).1 m ⟨p, by omega⟩
      obtain ⟨w, rfl⟩ := part_surjective _ _ w
      exact ⟨w, fun T c => congrFun ((delta_part (sub_add_cancel ..) (sub_add_cancel ..) w).symm.trans e) ⟨T, by simpa⟩⟩
    choose! w e using this
    refine ⟨fun T => w (#T + 1) T, funext fun T => .trans ?_ (e _ (by simpa using T.card_le_univ) T rfl)⟩
    rw [kos_apply, kos_apply]; exact sum_congr rfl fun i m => by rw [card_erase_add_one m]
  have := homology_le_koszulDefect (𝔸 := 𝔸) (M := M) (c := a - p.1 • 𝔸.h) p
  grw [h p p.is_le, sub_add_cancel] at this
  refine ((Grand.ParametrisedFamilies.gauge R).mono_left fun v z => ?_).trans (((Grand.ParametrisedFamilies.gauge R).comap_le ..).trans this)
  exact (delta_part rfl rfl v).trans ((congrArg _ z).trans (map_zero _))

theorem isoError_one (M : GrMod 𝒜 (Spaces R)) (e : a = b) : isoError (M.act a b 1) = 0 := by subst e; rw [M.act_one, isoError_eq_sub, rank_of_mono]; ring

irreducible_def regularDefectConstantCost (r : ℕ) : ℕ := flawCostConstant r (r + 1) * (1 + 2 ^ (r + 1) * (r + 2))

theorem flaw_le_regularDefectConstant_mul [Module ℝ G] {A : Language.Rich 𝔸} [Same 𝔸 𝔸₂] {M : GrMod 𝒜 (Spaces R)} {η} (nef : 𝔸₂.h ∈ A.nef) (e : 𝔸₁.h = 𝔸₂.h)
    (h : ∀ k ≤ steps r, koszulHomologyLength₃ 𝔸₁ M (a + k • 𝔸₁.h) ≤ η) : koszulHomologyLength₃ 𝔸₂ M a ≤ regularDefectConstantCost r * η := (koszulDefect_larger_polarisation_le (e := .of 1 (SetLike.one_mem_graded 𝒜)) nef ((add_zero _).trans e)
  (fun _ _ _ _ j _ => ((congrArg (fun x => isoError (M.act _ _ x)) (one_pow j)).trans (isoError_one M (by rw [e]))).trans_le (koszulHomologyLength_nonneg₂.trans (h 0 zero_le))) h).trans_eq
    (by rw [regularDefectConstantCost_def]; push_cast; ring)

end

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' n K : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [BigLength R] {a b g : Deg H'}

def stride (K : ℕ) (e : ι × Bool) : ι → ℚ := Pi.single e.1 (bif e.2 then K else -K)

theorem cell_inter {T : ℕ} {c : ι × Bool → ℝ} {e} (l : c (e.1, true) + c (e.1, false) + K ≤ T) :
    cell T c ∩ (stride K e + ·) ⁻¹' cell T c ⊆ cell T (c - (K : ℝ) • Pi.single e 1) := by
  rintro v ⟨x, y⟩ i
  obtain ⟨⟨m, x⟩, n, y⟩ := And.intro (x i) (y i)
  have p := K.cast_nonneg (α := ℝ)
  have : (m * T : ℝ) = n * T ∨ (m * T + T : ℝ) ≤ n * T ∨ (n * T + T : ℝ) ≤ m * T := by
    simp only [← add_one_mul]
    obtain h | rfl | h := lt_trichotomy m n
    exacts [.inr (.inl (by gcongr; exact mod_cast h)), .inl rfl, .inr (.inr (by gcongr; exact mod_cast h))]
  refine ⟨m, ?_⟩
  obtain ⟨j, s⟩ := e
  obtain rfl | ne := eq_or_ne i j
  · cases s <;> simp [stride] at x y l ⊢ <;> grind
  simpa [ne] using x

theorem cell_diff {T : ℕ} {c : ι × Bool → ℝ} {e} (l : 2 * K ≤ c (e.1, true) + c (e.1, false)) :
    cell T c \ cell T (c - (K : ℝ) • Pi.single e 1) ⊆ (-stride K e + ·) ⁻¹' cell T (c - (K : ℝ) • Pi.single e 1) := by
  rintro v ⟨x, y⟩ i
  choose m x using x
  obtain ⟨j, s⟩ := e
  have p := K.cast_nonneg (α := ℝ)
  obtain ⟨o, y⟩ := not_forall.1 y
  replace y := not_exists.1 y (m o)
  obtain rfl : o = j := by_contra fun ne => y (by simpa [ne] using x o)
  refine ⟨m i, ?_⟩
  specialize x i
  obtain rfl | ne := eq_or_ne i o
  · cases s <;> simp [stride] at x y l ⊢ <;> grind
  simpa [stride, ne] using x

namespace Shift
variable (S : Shift f Y) (k : f.Fits H H') (T : ℕ+) (W : WideMod Y H R) {A C : Set (ι → ℚ)}

theorem ring_unit_mem (w) : S.ring (f.unit w) ∈ Y.wideSec 0 := by convert S.mem (f.unit_mem w) using 2; ext; simp [f.υ_zero]

variable (H) in
def slide (w : ι → ℚ) : Y.wide.Alg H := Y.wide.of 0 (S.ring (f.unit w))

theorem slide_neg (w) : S.slide H w * S.slide H (-w) = 1 := (of_mul (g := 0) (g' := 0) (S.ring_unit_mem w) (S.ring_unit_mem _) (add_zero _)).symm.trans <| by
  rw [← map_mul, ← f.unit.map_add_eq_mul, add_neg_cancel, f.unit.map_zero_eq_one, map_one, of_one]

theorem only_slide (A w) : S.only H A * S.slide H w = S.slide H w * S.only H ((w + ·) ⁻¹' A) :=
  (of_mul (g := 0) (g' := 0) (S.diag_mem _) (S.ring_unit_mem w) (add_zero _)).symm.trans
    ((congrArg _ (S.shift ..)).trans (of_mul (g := 0) (g' := 0) (S.ring_unit_mem w) (S.diag_mem _) (add_zero _)))

theorem only_mul (A C) : S.only H A * S.only H C = S.only H (A ∩ C) := by rw [only, only, only, ← map_mul, Set.inter_indicator_one]

theorem only_compl (A) : S.only H Aᶜ + S.only H A = 1 := by rw [only, only, ← map_add, Set.indicator_compl_add_self, map_one]

theorem only_smul {V : Type} [MulAction (Y.wide.Alg H) V] {v : V} (h : S.only H A • v = v) (l : A ⊆ C) : S.only H C • v = v := by
  rw [← h, smul_smul, only_mul, Set.inter_eq_right.2 l]

theorem alg_level {s} (m : s ∈ X'.self.all.sec g) (z : k.mid g = 0) : (S.toWide k).alg (X'.self.all.of g s) = Y.wide.of 0 (S.ring s) :=
  (Map.alg_of _ m).trans (congrArg (Y.wide.of · _) z)

local notation "𝐍" => Functor.obj (rowModuleFunctor R _) (S.free k T W)
local notation "𝐖" => Functor.obj (rowModuleFunctor R _) W

def total (a : Deg H') : (𝐍).obj a →+ Tot 𝐖 := .mk' (fun v => Tot.of 𝐖 (k.mid a) ((((rowModuleFunctor R _).map (S.corner k T W).incl).app a).hom v)) fun _ _ =>
  (congrArg _ (LinearMap.map_add ..)).trans (map_add ..)

def back (a : Deg H') : (𝐖).obj (k.mid a) →ₗ[R] (𝐍).obj a := (((isFinite R).ι ⋙ Frame.points R).map ((S.corner k T W).proj a)).hom

theorem points_comp {U V Z : Spaces R} {φ : U ⟶ V} {ψ : V ⟶ Z} {χ} (e : φ ≫ ψ = χ) (v) :
    ((Frame.points R).map ψ.hom).hom (((Frame.points R).map φ.hom).hom v) = ((Frame.points R).map χ.hom).hom v := by simp [← e]

theorem total_back (a u) : S.total k T W a (S.back k T W a u) = S.only H (cell T (f.slope a)) • Tot.of 𝐖 (k.mid a) u :=
  (congrArg _ (points_comp ((S.corner k T W).proj_incl a) u)).trans (Tot.of_act 𝐖 (S.only_mem ..) u)

theorem only_total (a v) : S.only H (cell T (f.slope a.1)) • S.total k T W a v = S.total k T W a v :=
  (Tot.of_act 𝐖 (S.only_mem ..) _).symm.trans (congrArg _ (points_comp ((S.corner k T W).incl_e a) v))

theorem total_injective (a) : Function.Injective (S.total k T W a) := (Tot.of_injective 𝐖 _).comp <|
  Function.LeftInverse.injective (g := S.back k T W a) fun v => (points_comp ((S.corner k T W).incl_proj a) v).trans (by simp)

theorem exists_total {x} (e : k.mid a = x) (u) : ∃ v, S.total k T W a v = S.only H (cell T (f.slope a)) • Tot.of 𝐖 x u := by subst e; exact ⟨_, S.total_back ..⟩

theorem total_act {x} (v) (m : x ∈ X'.self.all.deg H' (b - a)) : S.total k T W b ((𝐍).act a b x v) = (S.toWide k).alg x • S.total k T W a v :=
  (congrArg _ ((points_comp ((S.corner k T W).incl.comm a b _) _).trans (points_comp (_ ≫= (GrMod.restrict_act _ _ _ W m).symm) _).symm)).trans
    (Tot.of_act 𝐖 (map_sub k.mid b a ▸ (S.toWide k).alg_mem _ _ m) _)

section
variable {V : Type} [AddCommGroup V] [Module (Y.wide.Alg H) V] {u v : V} {w : ι → ℚ}

theorem only_meet (p : S.only H A • u = u) (q : S.only H A • v = v) (e : S.slide H w • u = v) (l : A ∩ (w + ·) ⁻¹' A ⊆ C) : S.only H C • u = u := by
  have inv := S.slide_neg (H := H) (-w)
  rw [neg_neg] at inv
  refine S.only_smul ?_ l
  rw [← only_mul, mul_smul, ← one_mul (S.only H (_ ⁻¹' _)), ← inv, mul_assoc, ← only_slide, mul_smul, mul_smul, e, q, ← e, smul_smul (S.slide H _), inv, one_smul, p]

theorem only_join (p : S.only H A • u = u) (l : A \ C ⊆ (-w + ·) ⁻¹' C) : S.slide H w • S.only H C • (S.slide H (-w) * S.only H Cᶜ) • u + S.only H C • u = u := by
  rw [mul_smul, smul_smul (S.only H C), only_slide, mul_smul, smul_smul, slide_neg, one_smul, S.only_smul _ l, ← add_smul, only_compl, one_smul]
  rw [smul_smul, only_mul, show A \ C ∩ Cᶜ = Cᶜ ∩ A by grind, ← only_mul, mul_smul, p]

end

abbrev _root_.FormsAsCovers.Summit.Far.Line.Lines.Fits.family (le : 4 ≤ n) (K : ℕ) (e : ι × Bool) : Family (X'.self.all.deg H') n :=
  .pair le (X'.self.all.cen ((K : ℝ) • k.tip e) 1) (X'.self.all.cen ((K : ℝ) • k.tip e) ⟨_, f.central (stride K e)⟩) (of_mem ..) (of_mem ..)

set_option maxHeartbeats 800000 in
theorem gap_line (le : 4 ≤ n) {e} (lo : 2 * K ≤ f.breadth e.1 a) (hi : f.breadth e.1 a + K ≤ (T : ℕ)) : (k.family le K e).Exact 𝐍 a := by
  have mid : k.mid ((K : ℝ) • k.tip e) = 0 := by simp
  have x : (S.toWide k).alg (X'.self.all.cen ((K : ℝ) • k.tip e) 1) = 1 :=
    (S.alg_level k (X'.self.all.one (smul_nonneg K.cast_nonneg le_sup_right)) mid).trans (by rw [map_one, of_one])
  have y : (S.toWide k).alg (X'.self.all.cen ((K : ℝ) • k.tip e) ⟨_, f.central (stride K e)⟩) = S.slide H (stride K e) := by
    refine S.alg_level k (X'.self.sec_le (le_of_eq_of_le ?_ (smul_le_smul_of_nonneg_left le_sup_left K.cast_nonneg)) (f.unit_mem _)) mid
    obtain ⟨i, _ | _⟩ := e <;> simp [stride, Pi.single_apply, apply_ite]
  have lift {c} (m : c ∈ Y.wide.deg H 0) (u) : ∃ w, S.total k T W (a - (K : ℝ) • k.tip e) w =
      S.only H (cell T (f.slope a - (K : ℝ) • Pi.single e 1)) • c • S.total k T W a u :=
    (S.exists_total k T W (x := k.mid a) (by simp) ((𝐖).act _ _ c ((((rowModuleFunctor R _).map (S.corner k T W).incl).app a).hom u))).imp fun _ h => h.trans
      (congrArg₂ (fun s v => S.only H (cell T s) • v) (by simp [Lines.Fits.tip, f.slope_pole]) (Tot.of_act 𝐖 (a := k.mid a) (by rwa [sub_self]) _))
  have plain u := (lift (SetLike.one_mem_graded _) u).imp fun _ h => h.trans (congrArg _ (one_smul ..))
  refine gap_pair (S.total_act k T W) le _ _ (S.total_injective k T W a) x y (fun u v e => (plain u).imp fun _ h =>
    h.trans (S.only_meet (S.only_total k T W a u) (S.only_total k T W a v) e (cell_inter hi))) fun u => ?_
  obtain ⟨⟨w, p⟩, v, q⟩ := And.intro (plain u) (lift (c := S.slide H (-stride K e) * S.only H (cell T (f.slope a - (K : ℝ) • Pi.single e 1))ᶜ)
    (add_zero (0 : Deg H) ▸ SetLike.mul_mem_graded (of_mem ..) (of_mem ..)) u)
  exact ⟨v, w, by rw [p, q]; exact S.only_join (S.only_total k T W a u) (cell_diff lo)⟩

set_option maxHeartbeats 800000 in
theorem exists_family (le : 2 ^ (d + 1) ≤ n) (𝔸 : Axes (Y.wide.deg H) d) (am : IsAmple (Y.wide.rich H) 𝔸.h) : ∃ F : Family (X'.self.all.deg H') n, F.g = k.up 𝔸.h ∧
    ∀ a η, (∀ p ≤ d + 1, ∀ j ≤ steps d, koszulHomologyLength₃ 𝔸 W (k.mid a - p • 𝔸.h + j • 𝔸.h) ≤ η) → F.gap 𝐍 a ≤ .ofReal ((d + 2) * (regularDefectConstantCost d * η)) := by
  obtain ⟨𝔹, x, e, same, h⟩ := S.axes am
  let F : Family (X'.self.all.deg H') n := .koszul le (X'.self.all.cen (k.up 𝔸.h) <| x ·) fun _ => of_mem (k.up 𝔸.h) _
  have old j : (S.toWide k).alg (X'.self.all.cen (k.up 𝔸.h) (x j)) = 𝔹.cen j :=
    (Map.alg_of _ (h j).1).trans ((congrArg (Y.wide.of · _) (k.mid_up _)).trans (h j).2.2.symm)
  have op {a b} (e : a + F.g = b) (v U) : S.total k T W b (F.op 𝐍 a b v U) = Koszul.d 𝔹.cen (S.total k T W a <| v ·) U := map_koszul (S.total_act k T W) le _ old e v U
  refine ⟨F, rfl, fun a η z => (le_trans ((Grand.ParametrisedFamilies.gauge R).mono ?_ ?_) (((Grand.ParametrisedFamilies.gauge R).map_le ((S.back k T W a).compLeft _) ..).trans
    (gauge_kos (𝔸 := 𝔹) (M := W) fun p l => flaw_le_regularDefectConstant_mul (𝔸 := Y.wide.axes H) (e ▸ am.nef) e.symm (e ▸ z p l))))⟩
  · refine fun v c => ⟨fun U => (((rowModuleFunctor R _).map (S.corner k T W).incl).app a).hom (v U), funext fun U => Tot.of_injective 𝐖 _ ?_, funext fun U =>
      S.total_injective k T W a ((S.total_back ..).trans (S.only_total ..))⟩
    exact (of_kos rfl ..).trans ((op rfl v U).symm.trans ((congrArg _ (congrFun c U)).trans ((map_zero _).trans (map_zero _).symm)))
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  choose v hv using fun U => S.exists_total k T W (a := a - k.up 𝔸.h) (by simp [e]) (u U)
  refine ⟨v, funext fun U => S.total_injective k T W a ((op (sub_add_cancel ..) v U).trans (.trans ?_ (S.total_back ..).symm))⟩
  rw [of_kos (sub_add_cancel ..), Koszul.d_eq_sum, Koszul.d_eq_sum, smul_sum]
  refine sum_congr rfl fun V _ => (congrArg _ (hv V)).trans ?_
  rw [Submodule.coe_sub, map_sub, show f.slope (k.up 𝔸.h) = 0 from f.slope_fst _, sub_zero, smul_comm]

def _root_.FormsAsCovers.Summit.Far.Line.reach (d d' m : ℕ) : ℕ := (d' + 2) * ((d' + 1) * (8 * (m * 2) + 1) + 2) + 2 * (d' + 1) + (d + 1) + steps d

irreducible_def _root_.FormsAsCovers.Summit.Far.Line.freeCostModuleDefectConstant (d d' m : ℕ) : ℕ := exactFamilyCostConstant d' (2 ^ (d + 1) + 4) ((d' + 1) * (8 * (m * 2) + 1)) * (m * (d' + 1) + (d + 2) * regularDefectConstantCost d)

set_option maxHeartbeats 800000 in
theorem defect_free_le (𝔸 : Axes (X'.self.all.deg H') d') [Same (X'.self.all.axes H') 𝔸] (am : IsAmple (X'.self.all.rich H') 𝔸.h) (𝔹 : Axes (Y.wide.deg H) d)
    (e : 𝔹.h = k.mid 𝔸.h) {δ m η : ℝ} {c} (le : 0 ≤ (𝔸.h - (k.up 𝔹.h + (8 * K : ℝ) • k.ends)).1) (δ0 : 0 ≤ δ) (br : ∀ i, 16 * K ≤ f.breadth i 𝔸.h ∧ f.breadth i 𝔸.h ≤ 16 * K + δ)
    (row : ∀ i, 2 * K ≤ f.breadth i c ∧ f.breadth i c + reach d d' (Fintype.card ι) * f.breadth i 𝔸.h ≤ (T : ℕ))
    (reg : ∀ j : ℤ, |j| ≤ reach d d' (Fintype.card ι) → ∀ a, a = k.mid c + j • 𝔹.h → koszulHomologyLength₃ 𝔹 W a ≤ η ∧ len (W.obj a) ≤ m) :
    koszulHomologyLength₃ 𝔸 (S.free k T W) c ≤ freeCostModuleDefectConstant d d' (Fintype.card ι) * (δ / (T : ℕ) * m + η) := by
  have η0 := koszulHomologyLength_nonneg₂.trans (reg 0 (by simp) _ rfl).1
  have m0 := (len_nonneg _).trans (reg 0 (by simp) _ rfl).2
  have K0 := K.cast_nonneg (α := ℝ)
  obtain ⟨F, deg, gap⟩ := S.exists_family k T W (n := 2 ^ (d + 1) + 4) (by simp) 𝔹 (e ▸ k.ample am)
  obtain ⟨l, length, sum, mem⟩ : ∃ l : List (Family (X'.self.all.deg H') (2 ^ (d + 1) + 4)), l.length = (d' + 1) * (8 * (Fintype.card ι * 2) + 1) ∧
      (l.map Family.g).sum = (d' + 1) • (k.up 𝔹.h + (8 * K : ℝ) • k.ends) ∧ ∀ E ∈ l, E = F ∨ ∃ e, k.family le_add_self K e = E := by
    refine ⟨(List.replicate (d' + 1) (F :: (List.replicate 8 (univ.toList.map (k.family le_add_self K))).flatten)).flatten, ?_, ?_, fun E m => ?_⟩
    · simp [-List.reduceReplicate]
    · simp only [List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate, List.map_cons, List.sum_cons, List.map_map, sum_map_toList, Function.comp,
        deg, ← smul_sum, Lines.Fits.ends]; module
    obtain ⟨_, u, m⟩ := List.mem_flatten.1 m
    simpa [List.eq_of_mem_replicate u, -Prod.exists] using m
  obtain ⟨g, def'⟩ : ∃ g, g = (d' + 1) • (𝔸.h - (k.up 𝔹.h + (8 * K : ℝ) • k.ends)) := ⟨_, rfl⟩
  have mid : k.mid g = 0 := by simp [def', e]
  have wide i : f.breadth i g = (d' + 1) * (f.breadth i 𝔸.h - 16 * K) := by simp [def', -mul_eq_mul_left_iff]; ring
  let Δ (j : ℕ) (a : Deg H') := (∃ n ≤ j, k.mid a = k.mid c + n • 𝔹.h) ∧ ∀ i, f.breadth i c ≤ f.breadth i a ∧ f.breadth i a ≤ f.breadth i c + j * f.breadth i 𝔸.h
  refine (flaw_le_exactFamilyConstant_mul (l := l) (g := g) (s := X'.self.all.of g 1) (η := Fintype.card ι * ((d' + 1) * δ) / (T : ℕ) * m + (d + 2) * (regularDefectConstantCost d * η))
    (fun w m => mem_span (𝔸 := X'.self.all.axes H') am.nef
    (by rw [sum, def', ← smul_add, sub_add_cancel, sub_self]; exact zero_mem _) (SetLike.mul_mem_graded (of_mem g 1) m)) (by positivity) fun j top =>
    After.of (Δ := Δ) (j := 0) (fun j a ⟨⟨n, o, u⟩, v⟩ E m => ?_) (fun j top a ⟨⟨n, o, u⟩, v⟩ p small => ?_) ⟨⟨0, by simp⟩, by simp⟩ ((zero_add j).trans_le top)).trans ?_
  · obtain rfl | ⟨e, rfl⟩ := mem E m
    · exact ⟨⟨n + 1, by simpa, by rw [map_add, deg, k.mid_up, u]; module⟩, fun i => by rw [map_add, deg, k.breadth_up]; push_cast; constructor <;> linarith [v i, br i]⟩
    refine ⟨⟨n, by omega, by simp [u]⟩, fun i => ?_⟩
    rw [map_add, map_smul, k.breadth_tip_eq_ite, smul_eq_mul]; push_cast; split <;> constructor <;> linarith [v i, br i]
  · rw [length] at top
    have room : j + p + (d' + 1) + (d + 1) + steps d ≤ reach d d' (Fintype.card ι) := by unfold reach; omega
    have here : k.mid (a + p • 𝔸.h) = k.mid c + (n + p : ℤ) • 𝔹.h := by rw [map_add, map_nsmul, u, e]; module
    have fit i : 2 * K ≤ f.breadth i (a + p • 𝔸.h) ∧ f.breadth i (a + p • 𝔸.h) + (d' + 1) * f.breadth i 𝔸.h ≤ (T : ℕ) := by
      have z : 0 ≤ f.breadth i 𝔸.h := by linarith [br i]
      have := mul_le_mul_of_nonneg_right (show (j + p + (d' + 1) : ℝ) ≤ reach d d' (Fintype.card ι) by norm_cast; omega) z
      rw [map_add, map_nsmul, nsmul_eq_mul]; constructor <;> linarith [v i, row i, mul_nonneg p.cast_nonneg z]
    generalize a + p • 𝔸.h = b at here fit
    have pos i := And.intro (mul_nonneg d'.cast_nonneg (sub_nonneg.2 (br i).1)) (mul_nonneg d'.cast_nonneg K0)
    refine ⟨fun E m => ?_, shiftDefect_rowModule_eq_isoError.trans_le (ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg ?_ (by positivity)))⟩
    · obtain rfl | ⟨e, rfl⟩ := mem E m
      exacts [(gap _ η fun q _ r _ => (reg (n + p - q + r) (abs_le.2 (by omega)) _ (by rw [here]; module)).1).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))), (QuaternionForms.Gauge.eq_zero _ (S.gap_line k T W _ (fit _).1 (by linarith [fit e.1, br e.1, pos e.1]))).trans_le zero_le]
    grw [S.isoError_free k (by rw [def']; exact nsmul_nonneg le _) (fun i => by constructor <;> linarith [fit i, br i, pos i])
      (fun i => by rw [map_add, wide]; constructor <;> linarith [fit i, br i, pos i]), mid, of_one, isoError_one W (add_zero _).symm,
      (reg _ (abs_le.2 (by omega)) _ here).2, sum_le_card_nsmul _ _ ((d' + 1) * δ) fun i _ => ?_]
    · simp
    rw [wide, abs_of_nonneg (by linarith [pos i, br i])]; gcongr; linarith [br i]
  rw [length, freeCostModuleDefectConstant_def, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have : 0 ≤ Fintype.card ι * (d' + 1) * η + (d + 2) * regularDefectConstantCost d * (δ / (T : ℕ) * m) := by positivity
  push_cast; linear_combination this

end Shift
end FormsAsCovers.Summit.Far.Line
