import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.ApproximateRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Grand.GradedComplexes Transport Filter Topology Finset Tests.Filtration Tests.Sec Robustness.Hodge GenericFibreTheory.Rational
open Summit.Model.Over hiding IsOver loss thin ground
open RamanujanBound (Axes GrMod BigLength Koszul.coef)
open Transport.Frame (rowModuleFunctor)
open Robustness.Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂)
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex)
open scoped ENNReal

section
variable {G B S G' B' S' α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 𝔸₁ 𝔸₂ : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] (M : GrMod 𝒜 (Spaces R)) {a : G} {η : ℝ} [Fintype α]

def commutingSectionsDefect (x : Fin (r + 1) → B) (ρ : ℤ → G) : ℝ≥0∞ :=
  letI δ (p q : ℤ) := Model.block ((rowModuleFunctor R 𝒜).obj M) (fun _ : Idx r p => ρ p) (fun _ : Idx r q => ρ q) fun U T => signed x U.1 T.1
  ∑ p ∈ range (r + 2), ParametrisedFamilies.gauge R (δ p (p + 1)).ker (δ (p - 1) p).range

theorem map_coef (φ : B' →+* B) (x : Fin (r + 1) → Subring.center B') (U T) : φ (Koszul.coef x U T).1 = signed (φ <| x ·) U T := by
  simp [Koszul.coef, signed, ← sum_filter]

theorem block_restrict (deg : G' →+ G) (φ : B' →+* B) (mem) {a b : G'} {x : β → α → B'} (m : ∀ j i, x j i ∈ 𝒜' (b - a)) :
    Model.block ((rowModuleFunctor R 𝒜').obj (M.restrict deg φ mem)) (fun _ => a) (fun _ => b) x =
      Model.block ((rowModuleFunctor R 𝒜).obj M) (fun _ => deg a) (fun _ => deg b) fun j i => φ (x j i) :=
  congrArg LinearMap.pi (funext fun j => sum_congr rfl fun i _ => congr(((Frame.points R).map ($(M.restrict_act deg φ mem (m j i))).hom).hom ∘ₗ _))

theorem flaw_restrict_eq_commutingSectionsDefect (𝔸 : Axes 𝒜' r) (deg : G' →+ G) (φ : B' →+* B) (mem c) :
    .ofReal (koszulHomologyLength₃ 𝔸 (M.restrict deg φ mem) c) = commutingSectionsDefect M (φ <| 𝔸.x ·) fun p => deg (p • 𝔸.h + c) := by
  refine (koszulHomologyLength_eq_sum_homology ..).trans (sum_congr rfl fun p _ => ?_)
  have m {a b} (e : b - a = 𝔸.h) U T : (Koszul.coef 𝔸.cen U T).1 ∈ 𝒜' (b - a) := e ▸ (Family.koszul le_rfl 𝔸.cen 𝔸.mem).mem U T
  rw [show c + p • 𝔸.h = (p : ℤ) • 𝔸.h + c by module, homol, bounds_eq (sub_add_cancel ..) (a := (p - 1 : ℤ) • 𝔸.h + c) (by module), Robustness.Hodge.cycles,
    show (p : ℤ) • 𝔸.h + c + 𝔸.h = (p + 1 : ℤ) • 𝔸.h + c by module, delta, delta, block_restrict M deg φ mem fun _ _ => m (by module) ..,
    block_restrict M deg φ mem fun _ _ => m (by module) ..]
  simp only [map_coef]

variable {M}

theorem gauge_kos_le (h : ∀ p ≤ r + 1, koszulHomologyLength₃ 𝔸 M (a - p • 𝔸.h) ≤ η) :
    ParametrisedFamilies.gauge R (kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) a (a + 𝔸.h)).ker (kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) (a - 𝔸.h) a).range ≤ .ofReal ((r + 2) • η) := by
  refine ((ParametrisedFamilies.gauge R).anti_right (Y' := ⨅ p : Fin (r + 2), (bounds 𝔸 ((rowModuleFunctor R 𝒜).obj M) p.1 a).comap (Robustness.Hodge.part _ _ a)) fun v m => ?_).trans
    (((ParametrisedFamilies.gauge R).iInf_le_sum ..).trans ((sum_le_card_nsmul _ _ (.ofReal η) fun p _ => ?_).trans (by rw [ENNReal.ofReal_nsmul, card_fin])))
  · have (p : ℕ) (l : p ≤ r + 1) : ∃ w, ∀ T : KoszulIndex r, #T = p → kos 𝔸 ((rowModuleFunctor R 𝒜).obj M) (a - 𝔸.h) a w T = v T := by
      obtain ⟨w, e⟩ := (Submodule.mem_iInf _).1 m ⟨p, by omega⟩
      obtain ⟨w, rfl⟩ := part_surjective _ _ w
      exact ⟨w, fun T c => congrFun ((delta_part (sub_add_cancel ..) (sub_add_cancel ..) w).symm.trans e) ⟨T, by simpa⟩⟩
    choose! w e using this
    refine ⟨fun T => w (#T + 1) T, funext fun T => .trans ?_ (e _ (by simpa using T.card_le_univ) T rfl)⟩
    rw [kos_apply, kos_apply]; exact sum_congr rfl fun i m => by rw [card_erase_add_one m]
  have := (homology_le_koszulDefect (𝔸 := 𝔸) (M := M) (c := a - p.1 • 𝔸.h) p).trans (ENNReal.ofReal_le_ofReal (h p p.is_le))
  rw [sub_add_cancel] at this
  refine ((ParametrisedFamilies.gauge R).mono_left fun v z => ?_).trans (((ParametrisedFamilies.gauge R).comap_le ..).trans this)
  exact (delta_part rfl rfl v).trans ((congrArg _ z).trans (map_zero _))

theorem defect_le_of_same_degree [Module ℝ G] {A : Language.Rich 𝔸} [Same 𝔸 𝔸₂] (nef : 𝔸₂.h ∈ A.nef) (e : 𝔸₁.h = 𝔸₂.h) (h : ∀ k ≤ steps r, koszulHomologyLength₃ 𝔸₁ M (a + k • 𝔸₁.h) ≤ η) :
    koszulHomologyLength₃ 𝔸₂ M a ≤ (flawCostConstant r (r + 1) * (1 + 2 ^ (r + 1) * (r + 2)) : ℕ) * η :=
  (koszulDefect_larger_polarisation_le (e := 1) nef ((add_zero _).trans e) (fun _ _ _ _ j _ => by
    rw [show (1 : Axes.Form 𝒜).x ^ j = 1 from one_pow j, isoError_one _ (by rw [e])]; exact koszulHomologyLength_nonneg₂.trans (h 0 (by simp))) h).trans (le_of_eq (by push_cast; ring))

theorem commute_rees {A : Type} [Ring A] {T : G → AddSubgroup A} [SetLike.GradedMonoid T] {x} (o : x ∈ Rees.deg T a) (comm : ∀ m, ∀ a ∈ T m, Commute (Rees.val T x) a) (b) :
    Commute x b := by
  induction b using DirectSum.Decomposition.inductionOn (Rees.deg T) with
  | zero => simp
  | @homogeneous m b => exact Rees.ext (SetLike.mul_mem_graded o b.2) (add_comm m a ▸ SetLike.mul_mem_graded b.2 o) (by simpa using! comm m _ (Rees.val_mem b.2))
  | add _ _ a b => exact a.add_right b

theorem commutingSectionsDefect_le {A : Type} [Ring A] (T : ℤ → AddSubgroup A) [SetLike.GradedMonoid T] (φ : Rees T →+* B) (mem : ∀ m, ∀ b ∈ Rees.deg T m, φ b ∈ 𝒜 (m • 𝔸.h))
    {x y : Fin (r + 1) → A} (p : ∀ j, x j ∈ T 1) (q : ∀ j, y j ∈ T 1) (eq : ∀ j, φ (.of T 1 _ (q j)) = 𝔸.x j) (central : ∀ j a, Commute (y j) a)
    (comm : ∀ j m, ∀ a ∈ T m, Commute (x j) a) (sum : ∀ a ∈ T (r + 1), ∃ b : _ → A, (∀ j, b j ∈ T r) ∧ ∑ j, b j * x j = a)
    (h : ∀ k : ℤ, |k| ≤ steps r → koszulHomologyLength₃ 𝔸 M (k • 𝔸.h) ≤ η) : commutingSectionsDefect M (fun j => φ (.of T 1 _ (p j))) (· • 𝔸.h) ≤ .ofReal (exactFamilyCostConstant r (2 ^ (r + 1)) (r + 1) * (r + 2) • η) := by
  let 𝔹 : Axes (Rees.deg T) r := ⟨1, fun j => .of T 1 _ (p j), fun _ => Rees.of_mem .., fun j => commute_rees (Rees.of_mem ..) (by simpa using comm j),
    fun g _ => ⟨0, Ideal.subset_span (Set.mem_iUnion.2 ⟨-g, by simpa using SetLike.one_mem_graded (Rees.deg T)⟩)⟩⟩
  let F : Family (Rees.deg T) _ := .koszul (g := 1) le_rfl (fun j => ⟨.of T 1 _ (q j), Subring.mem_center_iff.2 fun _ =>
    (Rees.central (Rees.of_mem ..) (by simpa using central j) _).symm⟩) fun _ => Rees.of_mem ..
  have e := flaw_restrict_eq_commutingSectionsDefect M 𝔹 (zmultiplesHom _ 𝔸.h) φ mem 0
  refine le_of_eq_of_le (.trans (by simp [𝔹]) e.symm) (ENNReal.ofReal_le_ofReal ?_)
  refine (flaw_le_exactFamilyConstant_mul (l := .replicate (r + 1) F) (s := 1) (g := 0) (fun w m => ?_) (nsmul_nonneg (koszulHomologyLength_nonneg₂.trans (h 0 (by simp))) (r + 2)) fun k l =>
    After.of (Δ := fun j a => a = j) (j := 0) (m := k) (by simp +contextual [F]) ?_ rfl (by simp)).trans (by rw [List.length_replicate])
  · replace m : w ∈ Rees.deg T (r + 1) := by simpa [F] using m
    obtain ⟨b, k, e⟩ := sum _ (Rees.val_mem m)
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun j => .of T _ _ (k j),
      Rees.ext (sum_mem fun _ _ => SetLike.mul_mem_graded (Rees.of_mem ..) (Rees.of_mem ..)) m (by simpa [𝔹])⟩)
  rintro j o _ rfl p m
  refine ⟨fun _ m => List.eq_of_mem_replicate m ▸ ?_, by rw [shiftDefect_rowModule_eq_isoError, isoError_one _ (add_zero _).symm]; simp⟩
  have := gauge_kos_le (𝔸 := 𝔸) (M := M) (a := (j + p • 𝔹.h : ℤ) • 𝔸.h) fun i n => by
    simpa [𝔹, sub_smul] using h (j + p - i) (by rw [List.length_replicate] at l; rw [steps]; grind)
  generalize (j + p • 𝔹.h : ℤ) = a at this
  rw [show a • 𝔸.h + 𝔸.h = (a + 1) • 𝔸.h by module, show a • 𝔸.h - 𝔸.h = (a - 1) • 𝔸.h by module, Frame.kos_eq, Frame.kos_eq] at this
  have k U T : φ (F.D U T).1 = (Koszul.coef 𝔸.cen U T).1 := (map_coef ..).trans ((congrArg (signed · U T) (funext eq)).trans (map_coef (.id B) 𝔸.cen U T).symm)
  rw [Family.gap, Family.op, Family.op, block_restrict M _ φ _ (by simpa using F.mem), block_restrict M _ φ _ (by simpa using F.mem)]
  simpa only [k] using! this

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

theorem exists_toric_params {g : P → ℝ} {Q} (near : X.Near g Q) : ∃ (s : ∀ n, Finset (X.E n)) (c : Fin (d + 1) → Coefficients X),
    (∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G) ∧ ∀ Y : X.Over, ∃ y : ∀ n, Fin (d + 1) → Cen (Y.variety n), (∀ n, IsParams _ (Q n) (y n)) ∧
      ∀ i, (fun n => (y n i).1) = toric Y s (c i) := by
  choose s le ge using fun n => isPolytope_iff.1 (near.2 n)
  replace ge n (G : Val _) : ∃ φ ∈ s n, Q n G ≤ G φ := (ge n G).imp fun _ h => ⟨h.1, by simp [h.2]⟩
  choose x h m using fun n => Summit.Model.exists_plain_params (X.chart n).variety (near.2 n) (le n) (ge n)
  have this (i : Fin (d + 1)) (n : ℕ) : ∃ c : X.E n → ℕ → X.k, (x n i).1 = ∑ φ ∈ s n, (X.chart n).variety.unit φ * emb _ _ (UltraPower.mk late (c φ)) := by
    obtain ⟨f, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (m n i)
    choose c k using fun φ => (UltraPower.mk_surjective late).exists.1 (f φ).2
    exact ⟨c, by rw [← e, AddSubmonoidClass.coe_finsetSum]; exact sum_congr rfl fun φ _ => ((X.chart n).variety.commute_unit φ _).symm.trans (congrArg _ (k φ).symm)⟩
  choose c e using this
  refine ⟨s, c, le, fun Y => ?_⟩
  let f := UltraPower.map late Y.change.hom
  have fix : ∀ n i (g : 𝔖), g • (x n i).1 = (x n i).1 := fun n i g =>
    congrFun (X.self.hasSwaps.fix g ⟨fun _ => (x n i).1, Subring.mem_center_iff.2 fun z => funext fun k => Subring.mem_center_iff.1 (x n i).2 (z k)⟩) 0
  have cen : ∀ n i, f (x n i).1 ∈ Subring.center _ := fun n i => Subring.mem_center_iff.2 fun _ =>
    (Apart.commute (.of_fixed fun g => (map_smul f g _).symm.trans (congrArg f (fix n i g)))).symm
  have mem {n D z} (m : z ∈ (X.chart n).variety.𝒜 D) : f z ∈ (Y.variety n).𝒜 D := ((X.chart n).change Y.change).mem (X.chart n).axioms m
  refine ⟨fun n i => ⟨_, cen n i⟩, fun n => Cover.Model.isParams_of_reaches (φ := ((↑) : s n → _)) (near.2 n) (fun i => mem ((h n).mem i)) (fun φ => le n φ φ.2)
    (fun G => let ⟨φ, m, e⟩ := ge n G; ⟨⟨φ, m⟩, e⟩) fun φ => ?_, fun i => funext fun n => ?_⟩
  · obtain ⟨b, m, e⟩ := Cover.Model.reaches (h n) (le n φ φ.2)
    exact ⟨(f <| b ·), (mem <| m ·), ((map_sum f ..).trans (sum_congr rfl fun _ _ => map_mul ..)).symm.trans ((congrArg f e).trans (UltraPower.map_mk ..))⟩
  · refine (congrArg f (e i n)).trans ((map_sum ..).trans (sum_congr rfl fun φ _ => (map_mul ..).trans (congrArg₂ _ (UltraPower.map_mk ..) ?_)))
    simp only [f, emb_mk, UltraPower.map_mk, Function.comp_def, Y.change.const]

theorem exists_section_eventually_eq {Y : X.Over} {n Q s} (q : IsPolytope Q) (h : s ∈ (Y.variety n).𝒜 Q) : ∃ t ∈ Y.all.sec (Q ∘ X.val n), ∀ᶠ m in late, t m = s := by
  have (m : ℕ) : ∃ R t, IsPolytope R ∧ t ∈ (Y.variety m).𝒜 R ∧ (n ≤ m → R ∘ X.val m = Q ∘ X.val n ∧ t = s) := by
    by_cases l : n ≤ m
    · obtain ⟨f, k, e⟩ := X.mono l
      have k : ((X.chart n).map Y.change).Maps ((X.chart m).map Y.change) id f := Chart.Maps.map (c := .id ..) k Y.change
      exact ⟨_, s, q.comp f, k.mem h, fun _ => ⟨funext fun p => congrArg Q (e p), rfl⟩⟩
    · exact ⟨_, 0, .zero, zero_mem _, fun h => (l h).elim⟩
  choose R t r k e using this
  have l := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨t, (Tests.Tower.mem_sec (T := Y.tower) (show X.Near _ R from .of_eq r (l.mono fun m l => (e m l).1))).2 (.of_mem k), l.mono fun m l => (e m l).2⟩

theorem mem_wide_of_terms {Y : X.Over} {D Q} (q : X.Near D Q) {z : Y.flat.Ring} (h : ∀ n, UltraPower.diag late (z n) ∈ Y.wideSec (Q n ∘ X.val n)) : Y.flat.fn z ∈ Y.wideSec D := by
  choose a e using fun n => mk₂_surjective (z n)
  refine .inr ⟨D, q.1, le_rfl, fun q => a q.1 q.2, congrArg Y.flat.fn (funext e), fun V v => eventually_threefoldUltrafilter.2 ((eventually_mem_near q v).mono fun n v => ?_)⟩
  obtain ⟨b, f, t⟩ := (mem_wideSec (X.isConvex (q.2 n))).1 (h n)
  exact (eventually_threefoldUltrafilter.1 (nearby_congr (b := fun q : ℕ × ℕ × ℕ => a n q.2) t (mk₃_eq_iff.1 (f.trans (congrArg (UltraPower.diag late) (e n).symm))) v)).exists.choose_spec

namespace Moving
variable {f : Product ι X X'} {Y : X'.Over} {Z : Shifts Y.C (ι → ℚ)} (M : Moving (Y := f.hom.under Y) f Z (f.powerOn Y .univ)) {H : (Summit.convex P').Convex}

abbrev twisted (W : WideMod Y H R) : GrMod (X'.self.all.deg H) (Spaces R) := Map.res ⟨.id _, M.ring, M.mem_all⟩ W

def twistCostConstant (r : ℕ) : ℕ := letI c := flawCostConstant r (r + 1) * (1 + 2 ^ (r + 1) * (r + 2)); c * exactFamilyCostConstant r (2 ^ (r + 1)) (r + 1) * (r + 2) * c

def sums {n} (Q : Val (X'.E n) → ℝ) (m : ℤ) : AddSubgroup (UltraPower Y.flat.F late) :=
  .closure {z | ∃ k : ℕ, k = m ∧ ∃ s ∈ (X'.self.variety n).𝒜 (k • Q), ∃ w, ultraMap M.ψ M.norm s * UltraPower.diag late (slides Y.Fn Z w) = z}

theorem commute_slides (s : UltraPower X'.F late) (w) : Commute (ultraMap M.ψ M.norm s) (UltraPower.diag late (slides Y.Fn Z w)) := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  rw [ultraMap_mk, show slides Y.Fn Z w = M.ψ (f.x w) * spread Y.Fn Z fun _ => f.powerOn Y .univ (-w) by
    rw [M.new, mul_assoc, ← map_mul]; simp [Pi.mul_def, ← AddChar.map_add_eq_mul, ← Pi.one_def], spread_const]
  exact Commute.map (.pi fun k => ((f.commute ..).symm.map M.ψ).mul_right (Apart.commute (.of_fixed fun g =>
    (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ (smul_central ..)))).symm) (UltraPower.mk late)

variable {n : ℕ} {Q : Val (X'.E n) → ℝ}

theorem mem_sums {k : ℕ} {s} (m : s ∈ (X'.self.variety n).𝒜 (k • Q)) : ultraMap M.ψ M.norm s ∈ M.sums Q k := AddSubgroup.subset_closure ⟨k, rfl, s, m, 0, by simp⟩

theorem mul_mem_sums {i j a b} (p : a ∈ M.sums Q i) (q : b ∈ M.sums Q j) : a * b ∈ M.sums Q (i + j) := by
  refine (AddSubgroup.closure_le ((M.sums Q _).comap (.mulRight b))).2 ?_ p
  rintro _ ⟨i, rfl, s, m, v, rfl⟩
  refine (AddSubgroup.closure_le ((M.sums Q _).comap (.mulLeft _))).2 ?_ q
  rintro _ ⟨j, rfl, t, k, w, rfl⟩
  exact AddSubgroup.subset_closure ⟨i + j, rfl, _, add_smul i j Q ▸ (X'.self.variety n).mul_mem m k, v + w, by
    rw [AddChar.map_add_eq_mul, map_mul, map_mul]; exact (M.commute_slides ..).mul_mul_mul_comm ..⟩

theorem exists_sum {x} (h : IsParams (X'.self.variety n) Q x) {a} (m : a ∈ M.sums Q (d' + 1)) :
    ∃ b : _ → _, (∀ j, b j ∈ M.sums Q d') ∧ ∑ j, b j * ultraMap M.ψ M.norm (x j).1 = a := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨k, e, s, m, w, rfl⟩ := m
    obtain rfl : k = d' + 1 := by omega
    obtain ⟨b, o, e⟩ := (X'.self.variety n).exists_solution (g := fun (_ : Unit) i => x i) (a := fun _ => s) (D := fun _ => d' • Q) <| .of_forall fun j ξ k =>
      (h.onto ((X'.self.variety n).isPolytope_narrow j) (add_comm ((d' + 1) • Q) _ ▸ m _ ξ k)).imp fun _ h => ⟨add_comm (d' • Q) _ ▸ h.1, fun _ => h.2⟩
    refine ⟨_, fun j => AddSubgroup.subset_closure ⟨d', rfl, _, o j, w, rfl⟩, ?_⟩
    rw [← e (), map_sum, sum_mul]
    exact sum_congr rfl fun j _ => by rw [← Subring.mem_center_iff.1 (x j).2, map_mul]; exact (M.commute_slides ..).symm.right_comm _
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ p q => obtain ⟨⟨a, u, rfl⟩, b, v, rfl⟩ := And.intro p q; exact ⟨a + b, fun j => add_mem (u j) (v j), by simp [add_mul, sum_add_distrib]⟩
  | neg _ _ p => obtain ⟨a, p, rfl⟩ := p; exact ⟨-a, by simpa⟩

theorem sums_mem {D Q} (q : X'.Near D Q) {m} {z : Y.flat.Ring} (h : ∀ n, z n ∈ M.sums (Q n) m) : Y.flat.fn z ∈ Y.wideSec (m • D) := by
  obtain k | k := m
  · rw [Int.ofNat_eq_natCast, natCast_zsmul]
    replace q : X'.Near (k • D) (k • Q) := Tests.Tower.near_nsmul (T := Y.tower) q k
    refine mem_wide_of_terms q fun n => (AddSubgroup.closure_le ((Y.wideSec ((k • Q) n ∘ X'.val n)).comap
      (UltraPower.diag (F := UltraPower Y.flat.F late) late).toRingHom.toAddMonoidHom)).2 ?_ (h n)
    rintro _ ⟨_, ⟨⟩, s, m, w, rfl⟩
    obtain ⟨t, m, e⟩ := exists_section_eventually_eq (q.2 n) m
    have := mul_mem_wideSec (M.mem_all m) (const_mem_wide (Y := Y) (mk₂ fun _ => od (Z.op w)))
    rw [add_zero, emb_mk₂, map_oddEmbedding, show M.ring t = UltraPower.diag late (ultraMap M.ψ M.norm s) from
      UltraPower.mk_congr late (e.mono fun _ => congrArg (ultraMap M.ψ M.norm))] at this
    exact AddSubgroup.mem_comap.2 (show UltraPower.diag late (_ * _) ∈ _ by rwa [map_mul])
  · rw [show z = 0 from funext fun n => by simpa [sums] using h n, map_zero]; exact zero_mem _

theorem commute_sums {z m a} (c : z ∈ Subring.center (UltraPower X'.F late)) (k : a ∈ M.sums Q m) : Commute (ultraMap M.ψ M.norm z) a := AddSubgroup.closure_induction
  (by rintro _ ⟨-, -, s, -, w, rfl⟩; exact (Commute.map (Subring.mem_center_iff.1 c s).symm _).mul_right (M.commute_slides ..)) (by simp) (fun _ _ _ _ => .add_right)
  (fun _ _ => .neg_right) k

theorem exists_charts {D} (cv : IsConvex D) : ∃ (Q : _) (x : ∀ n, Fin (d' + 1) → Cen (X'.self.variety n)) (x' y' : _), X'.Near D Q ∧ (∀ n, IsParams _ (Q n) (x n)) ∧
    X'.self.all.IsChart D x' ∧ (∀ j, (x' j).1 = fun n => (x n j).1) ∧ Y.flat.all.IsChart D y' ∧ ∀ j n, (y' j).1 n ∈ M.sums (Q n) 1 := by
  obtain ⟨Q, near⟩ := X'.exists_near cv
  obtain ⟨s, u, le, all⟩ := exists_toric_params near
  obtain ⟨⟨x, p, a⟩, y, q, b⟩ := And.intro (all X'.self) (all Y.flat)
  obtain ⟨x', first, ex⟩ : ∃ z, X'.self.all.IsChart D z ∧ ∀ j, (z j).1 = fun n => (x n j).1 := ⟨_, ⟨Q, x, near, p, rfl⟩, fun _ => rfl⟩
  obtain ⟨y', second, ey⟩ : ∃ z, Y.flat.all.IsChart D z ∧ ∀ j, (z j).1 = toric Y.flat s (u j) := ⟨_, ⟨Q, y, near, q, rfl⟩, b⟩
  refine ⟨Q, x, x', y', near, p, first, ex, second, fun j n => ?_⟩
  have k φ (m : φ ∈ s n) : ultraMap M.ψ M.norm ((X'.self.variety n).unit φ * emb _ _ (UltraPower.mk late (u j n φ))) *
      UltraPower.diag late (slides Y.Fn Z (-(f.weight n · φ))) ∈ M.sums (Q n) 1 := AddSubgroup.subset_closure ⟨1, rfl, _, (X'.self.variety n).𝒜_mono (by simp)
    ((X'.self.variety n).mul_mem ((X'.self.variety n).unit_mem (le n φ m)) ((X'.self.variety n).const_mem _)), _, rfl⟩
  refine Set.mem_of_eq_of_mem (.symm ?_) ((M.sums (Q n) 1).sum_mem k)
  obtain ⟨g, copy⟩ := exists_copy TestsBoundedBy.even (Set.countable_singleton ((y' j).1 n))
  refine .trans (b := ev ((y' j).1 n)) ?_ ((copy _ rfl).trans (congrFun (Y.flat.hasSwaps.fix g (y' j)) n))
  simp only [ey, toric_eq, ← sum_fn, map_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [map_mul, (M.commute_slides ..).right_comm, emb_mk, show (X'.self.variety n).unit φ = UltraPower.mk late fun _ => (X'.chart n).x φ from rfl, ultraMap_mk, ultraMap_mk, ev_mk]
  refine (map_mul (UltraPower.mk late) .. |>.trans (congrArg (· * _) (map_mul ..))).symm.trans (congrArg _ (funext fun k => show M.ψ _ * slides _ Z _ * M.ψ _ = _ from ?_))
  obtain ⟨a, e⟩ := f.const (u j n φ k)
  rw [map_mul ev, ← Y.flat.change.const]; beta_reduce
  rw [← e, ← f.hom.change.const, M.old, f.scalar, f.commute, map_mul, map_mul, map_mul, M.old, M.new, ← spread_shift Z _ fun _ => _, mul_assoc (ev _), mul_assoc (spread _ Z _),
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one, spread_const, ← ev_central, map_ev]
  simp only [Product.powerOn, mem_univ, ite_true]; rfl

set_option maxHeartbeats 800000 in
theorem flaw_twisted_le {W : WideMod Y H R} {𝔸 : Axes (Y.wide.deg H) d'} {𝔹} [Same (X'.self.all.axes H) 𝔹] (am : IsAmple (Y.wide.rich H) 𝔸.h) (deg : 𝔸.h = 𝔹.h) {c η}
    (h : ∀ k : ℤ, |k| ≤ 3 * steps d' → koszulHomologyLength₃ 𝔸 W (c + k • 𝔸.h) ≤ η) : koszulHomologyLength₃ 𝔹 (M.twisted W) c ≤ twistCostConstant d' * η := by
  obtain ⟨Q, x, x', y', near, p, first, ex, second, plain⟩ := M.exists_charts (D := 𝔸.h.1) am.nef
  obtain ⟨𝔸', e, _, eq⟩ := exists_wideAxes am second
  have pos := koszulHomologyLength_nonneg₂.trans (h 0 (by simp))
  refine (defect_le_of_same_degree (A := X'.self.all.rich H) (𝔸₁ := axesOf (Y := X'.self) am x') (deg ▸ am.nef) deg
    (η := exactFamilyCostConstant d' (2 ^ (d' + 1)) (d' + 1) * (d' + 2) • ((flawCostConstant d' (d' + 1) * (1 + 2 ^ (d' + 1) * (d' + 2)) : ℕ) * η)) fun i o => ?_).trans
    (le_of_eq (by simp [twistCostConstant]; ring))
  let T m : AddSubgroup Y.flat.Ring := .pi .univ fun n => M.sums (Q n) m
  have : SetLike.GradedMonoid T := {
    one_mem n _ := by simpa using M.mem_sums (Q := Q n) (k := 0) (s := 1) (by simpa using (X'.self.variety n).const_mem 1)
    mul_mem _ _ _ _ a b n m := M.mul_mem_sums (a n m) (b n m) }
  have wide m z (k : z ∈ Rees.deg T m) : Y.flat.fn.comp (Rees.val T) z ∈ Y.wide.part H (zmultiplesHom _ 𝔸.h m) := M.sums_mem near (Rees.val_mem k · trivial)
  let φ : Rees T →+* Y.wide.Alg H := (Ideal.Quotient.mk _).comp (Rees.lift _ _ _ _ wide)
  have mem m z (k : z ∈ Rees.deg T m) : φ z ∈ Y.wide.deg H (m • 𝔸.h) := ⟨_, Rees.lift_mem _ _ _ _ wide m z k, rfl⟩
  have val z k : φ (.of T 1 z k) = Y.wide.of 𝔸.h (Y.flat.fn z) := (of_value (one_zsmul 𝔸.h ▸ mem 1 _ (Rees.of_mem 1 z k))).symm.trans <| congrArg _ <|
    (Rees.val_lift _ _ _ _ wide _).trans (congrArg Y.flat.fn (Rees.val_of ..))
  have := commutingSectionsDefect_le (𝔸 := 𝔸') (M := W.twist (c + i • 𝔸.h)) T φ (e ▸ mem) (x := fun j n => ultraMap M.ψ M.norm (x n j).1)
    (fun j n _ => M.mem_sums (k := 1) (by simpa using (p n).mem j)) (fun j n _ => plain j n) (fun j => by rw [val, eq])
    (fun j _ => (Subring.mem_center_iff.1 (y' j).2 _).symm)
    (fun j m a k => .pi fun n => M.commute_sums (x n j).2 (k n trivial))
    (fun a k => by
      choose b m e using fun n => M.exists_sum (p n) (k n trivial)
      exact ⟨fun j n => b n j, fun j n _ => m n j, funext fun n => (Finset.sum_apply ..).trans (e n)⟩)
    fun k l => koszulHomologyLength_twist.trans_le (defect_le_of_same_degree (A := Y.wide.rich H) (e ▸ am.nef) e.symm fun j m =>
      le_of_eq_of_le (congrArg _ (by rw [e]; module)) (h (k + i + j) (by grind)))
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((flaw_restrict_eq_commutingSectionsDefect W _ _ _ (Map.alg_mem _) _).trans_le (le_of_eq_of_le ?_ this))
  simp only [val, e]
  exact congrArg (commutingSectionsDefect W · _) (funext fun j => (Map.alg_of _ (mem_of_isChart first j)).trans (by rw [ex]; rfl))

end Moving
end FormsAsCovers.Summit.Far.Line
