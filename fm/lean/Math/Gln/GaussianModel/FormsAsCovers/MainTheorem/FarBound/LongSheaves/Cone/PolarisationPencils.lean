import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.WordsOnNarrowLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ThickComplexes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset _root_.FormsAsCovers.Summit.Far.Line Robustness.Ranks Tests.Filtration
open GaussianFoundations.Laurent (OpField Lies)
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Lift (Frac numbers)
open scoped Grand.GradedComplexes

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Ring R] [BigLength R] {Q : 𝔸.Mod R}

theorem isIso_of_kills [Module ℝ G] {A : Language.Rich 𝔸} (c : Lift.Chart A) (h : ∀ j, c.s j = c.u ∨ Kills (c.s j) (𝟙 Q.obj)) : IsIso (Shear.sec c.u.cen c.u.g Q) :=
  (ObjectProperty.isIso_hom_iff _).1 <| (Tests.Mods.avoids_iff (y := c.u) (E := Q.obj)).2 <| Large.isZero_of_nil c.noZero <| Set.forall_mem_range.2 fun j => ⟨_, rfl, (h j).elim
    (· ▸ Grand.GradedComplexes.nil_cone ..) fun k => Grand.GradedComplexes.nil_cone' ⟨1, by rw [pow_one, one_smul]; exact Grand.GradedComplexes.kills_id.1 k⟩ _⟩

end

variable {P P' ι V K Φ N κ B : Type} [Divisors P] {d d' n L : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} [Fintype V] [OpField K] [OpField Φ]
  [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ}

theorem lies_act {𝔽 : Type} [OpField 𝔽] {sec : V → V → AddSubgroup 𝔽} (F : Λ.Frame sec) {v w} (s : Subring.center 𝔽) (m : s.1 ∈ sec v w) : Lies F.S (F.act v w s) := by
  have key J := QuaternionForms.lies_move (evenMap J) (F.isRing.lies (F.mem m))
  simp only [move_act F m, move_central s.2] at key
  refine ((key GaussianFoundations.TestsBoundedBy.even).inter (key GaussianFoundations.TestsBoundedBy.odd)).mono ?_
  have fix {J t} (m : t ∈ F.S) : evenMap J t ∈ F.S := by obtain ⟨t, rfl⟩ := F.isRing.subset m; simpa using m
  rintro _ ⟨⟨_, m | ⟨t, rfl⟩, rfl⟩, _, k | ⟨u, rfl⟩, e⟩
  exacts [fix m, fix m, e ▸ fix k, (GaussianFoundations.TestsBoundedBy.even_ne_odd t u (by simpa using e.symm)).elim]

section
variable {g A : Deg H} {F : Λ.Frame fun v w => sectionsOfDegree X H (centred n g w - centred n g v)} {W : Widths Φ} (ρ : Ray n (centred n g) g F)

variable (A W) in
structure Widens : Prop where
  row : ∀ j : ℤ, |j| ≤ n → (ρ.row j).1 = j + n
  nonneg : 0 ≤ A.1
  bounded : W.Bounded Λ
  spans (v w) : sectionsOfDegree X H (centred n (g + A) w - centred n (g + A) v) ≤ .closure (products F Fin.val W v w)
  left {v w s} : s ∈ sectionsOfDegree X H (centred n (g + A) w - centred n (g + A) v) → IsUnit s → ∃ r, r * F.act v w s = F.act v v 1

include ρ in
theorem lies_one (v) : Lies F.S (F.act v v 1) := ρ.lies 1 ((sub_self (centred n g v)).symm ▸ ρ.one)

variable {ρ} (h : Widens A W ρ)

abbrev Widens.frame : Λ.Frame fun v w => sectionsOfDegree X H (centred n (g + A) w - centred n (g + A) v) := Wide.frame (lies_one ρ) h.bounded h.spans

def Widens.ray : Ray n (centred n (g + A)) (g + A) h.frame :=
  have pos : 0 ≤ (g + A).1 := add_nonneg ρ.nonneg h.nonneg
  have deg {j : ℤ} (l : |j| ≤ n) : centred n (g + A) (ρ.row j) = j • (g + A) := by rw [centred, h.row j l, add_sub_cancel_right]
  { ρ with
    top := ρ.row n, last := Fin.last _, left := h.left, nonneg := pos, deg_row := deg, high := deg (by simp), lies := fun _ _ => lies_act h.frame
    le := fun v => Diagonal.sections_mono₂ (by rw [← sub_smul, ← sub_smul]; exact zsmul_le_zsmul_left pos (by have := h.row n (by simp); rw [Fin.val_last]; omega))
    mem := fun i => by simpa using X.self.all.mul (ρ.mem i) (X.self.all.one h.nonneg) }

theorem Widens.list_eq : h.ray.list = ρ.list := rfl

include h in
theorem Widens.list_subset [Nonempty P] (am : IsAmple (X.self.all.rich H) g) (big : IsAmple (X.self.all.rich H) (g + A)) (W') : ρ.list ⊆ ring F Fin.val W' :=
  fun _ m => mem_of_rises (ρ.list_subset am m) (rises_of_mem (h.ray.list_subset big m))

end

variable [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [NeZero d'] {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'}
  {deg : V → Deg H} {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {h : Deg H'} {T : ℕ+} {δ η m C e : ℝ} [Fintype κ]
  {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {ρ : Ray n deg (k.mid h) F} {𝒦 : Set (Form (X'.self.all.deg H'))} {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))}
  {ξ : Frac (X'.self.all.rich H') → Submonoid.center Φ} {𝓒 𝓓 s : Set Φ} {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱}

local notation "𝐀" => X'.self.all.rich H'

variable (k F 𝓒 𝓓) in
def ActsByAnnihilator (y : Form (X'.self.all.deg H')) : Prop := ∃ ζ : Submonoid.center Φ, ζ.1 ∈ 𝓒 ∩ 𝓓 ∧ ∃ u ∈ sectionsOfDegree X H (k.mid y.g),
  ∀ v w t t', F.act v w (t * f.low H' y.x * t') = ζ * F.act v w (t * u * t')

omit [NeZero d'] in
theorem free_kill {M : SecMod 𝒱.R X H} {y : Form (X'.self.all.deg H')} (z : ∀ ⦃a b⦄, y.g = b - a → M.act (k.mid a) (k.mid b) (f.low H' y.x) = 0) (a b) : (M.free k T).act a b y.x = 0 := by
  obtain e | e := ne_or_eq (y.g + a) b
  · exact GrMod.act_of_ne _ y.mem e
  replace e := eq_sub_of_add_eq e
  exact zero_of_comp_mono ((M.corner k T).incl.app b) (by rw [GrMod.Hom.comm, (M.lowered_act k (e ▸ y.mem)).trans (z e)]; exact comp_zero)

omit [NeZero d'] in
theorem ActsByAnnihilator.act {y} (dead : ActsByAnnihilator k F 𝓒 𝓓 y) (good : IsGood 𝓒 F s 𝓓 m η φ W) {g} (ρ : Ray n deg g F) ⦃a b⦄ (e : y.g = b - a) :
    (ρ.mod good.word).act (k.mid a) (k.mid b) (f.low H' y.x) = 0 :=
  let ⟨ζ, both, _, sec, ratio⟩ := dead
  (good.word.ends_act ρ.toLate (x := ⟨ζ, good.sends _ both.1⟩) (low_mem k (e ▸ y.mem)) (by rwa [e, map_sub] at sec) ratio).symm.trans
    ((good.word.ends_zero _ (good.kills _ both.2) _ =≫ _).trans zero_comp)

variable (n k h F 𝒰 𝒦 ξ 𝓒 𝓓) in
structure AreCharts : Prop where
  small : ∀ y ∈ Lift.Chart.u '' 𝒰 ∪ 𝒦, Dom 𝐀 ((n : ℝ)⁻¹ • h) y.g
  base {q : Frac 𝐀} : q.1 ∈ 𝒰 → (ξ q).1 ∈ 𝓒 ∧ ∀ v w t t', F.act v w (t * f.low H' (q.1.s q.2).x * t') = ξ q * F.act v w (t * f.low H' q.1.u.x * t')
  dead : ∀ y ∈ 𝒦, ActsByAnnihilator k F 𝓒 𝓓 y

variable (𝒰 𝒦 ξ 𝓓) in
structure IsInside {R : Type} [Ring R] [BigLength R] (Q : (X'.self.all.axes H').Mod R) : Prop where
  inv : Lift.Inv 𝒰 Q
  kill : ∀ y ∈ 𝒦, Kills y (𝟙 Q.obj)
  nil {q : Frac 𝐀} {j : ℕ} : q.1 ∈ 𝒰 → (ξ q).1 ^ j ∈ 𝓓 → Kills (q.1.s q.2 ^ j) (𝟙 Q.obj)

variable (charts : AreCharts n k h F 𝒦 𝒰 ξ 𝓒 𝓓) (good : IsGood 𝓒 F ρ.list 𝓓 m η φ W) (p : HasRounds ι d d' L n C) (long : IsLong n k h T δ) (m0 : 0 ≤ m)
include charts good p long m0

theorem AreCharts.exists_rounds : ∃ Q, ρ.Rounds T m (C * (δ / (T : ℕ) * m + η)) φ W 𝒰 ξ L Q ∧ IsInside 𝒦 𝒰 ξ 𝓓 Q :=
  (p ρ long (𝒰 := 𝒰) (ξ := ξ) good.word m0 good.generic ⟨fun m => good.sends _ (charts.base m).1, fun m => (charts.base m).2⟩ fun c m => charts.small _ (.inl ⟨c, m, rfl⟩)).imp
    fun _ q => ⟨q, q.inv, fun y m => q.kill good.word (charts.small y (.inr m)) (free_kill ((charts.dead y m).act good ρ)), fun m z => q.nil m (good.kills _ z)⟩

theorem AreCharts.weighs (far : (numbers d').N < L) {parts : κ → Lift.Worlds.Part 𝐀} (w : κ → B → ℤ) {a : ℕ → ℝ} (same : ∀ i, (parts i).D.h = h) (sub : ∀ i, (parts i).D.charts ⊆ 𝒰)
    (has : ∀ Q, IsInside (R := 𝒱.R) 𝒦 𝒰 ξ 𝓓 Q → ∀ i, (parts i).D.Has Q)
    (sum : ∀ {V Q}, (∀ i, (parts i).D.Has Q) → ∑ i, ((Lift.charge h Q).re + (parts i).t V Q) = ∑ j ∈ Ico 1 L, a j * Q.obj.chi (j • h)) :
    Weighs (pencilLiftConstant κ d' L a * (C * (δ / (T : ℕ) * m + η))) ((∑ j ∈ Ico 1 L, a j * ρ.weight T j) * m) (ρ.weight T 1 * m) parts w (W.ops (φ <| ρ.arrow T ξ ·)) := by
  obtain ⟨Q, q, inside⟩ := charts.exists_rounds good p long m0
  simp only [sum_mul, mul_assoc (a _)]
  exact weighs_of w (x := (ρ.weight T · * m)) same sub sum far (has Q inside) (spaces_ops W (φ <| ρ.arrow T ξ ·) ▸ q.carries.some) fun j m =>
    ⟨le_of_add_le_of_nonneg_left (q.reg j m) (kerLen_nonneg ..), by simpa only [Ray.weight, mul_assoc] using q.len j (Ico_subset_Icc_self m)⟩

end FormsAsCovers.Summit.Far.Wide
