import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.CriterionProof

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Orders Filter Topology
open Boxes (Surface Cross Sheet Reference Joined AreSimple)
open Lift.Worlds (ruleOf)
open scoped NNReal

variable {K F P Arr B J I E α : Type} [OpField K] [OpField F] [Consts K F] [Grand.Variety.Serves K F] [Algebra ℚ F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {Q : Set Site}
  {T : ℕ → Stage S r D₀} {c C : ℝ≥0} {𝒩 : Set F} (count : Q.Countable) (b : Blocks Q) (part : Fin 3 → Option B)

theorem Stage.one_le (T : Stage S r D₀) : (1 : ℝ) ≤ T.M := mod_cast Nat.succ_le_of_lt (T.contracted.bound.big.trans_lt' (by positivity))

theorem tendsto_root : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n / 40)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (Nat.tendsto_div_const_atTop (by simp))

namespace AreSlow
variable (h : AreSlow T)
include h

theorem le (a : ℝ) : ∀ᶠ n in atTop, a * (T n).M ^ 6 ≤ 2 ^ (n / 40) := by
  obtain ⟨k, h⟩ := h
  have lim := ((tendsto_pow_const_div_const_pow_of_one_lt (k * 6) one_lt_two).const_mul (|a| * 80 ^ (k * 6))).comp (Nat.tendsto_div_const_atTop (n := 40) (by simp))
  filter_upwards [h, eventually_ge_atTop 40, lim.eventually_le_const (u := 1) (by simp)] with n h big small
  rw [Function.comp_apply, ← mul_div_assoc, div_le_one (by positivity), mul_assoc, ← mul_pow] at small
  refine (mul_le_mul (le_abs_self a) ?_ (by positivity) (abs_nonneg a)).trans small
  rw [pow_mul]; gcongr; exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega) k)

theorem small (a : ℝ) {i j : ℕ} (hi : i ≤ 6) (hj : j ≤ 6) : ∀ᶠ n in atTop, a / 2 ^ n * (T n).M ^ i * steps n ^ j ≤ ((2 : ℝ) ^ (n / 40))⁻¹ ^ 3 := (h.le |a|).mono fun n l => by
  have big : ((2 : ℝ) ^ (n / 40)) ^ 28 ≤ 2 ^ n := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
  grw [le_abs_self a, pow_le_pow_right₀ (T n).one_le hi, pow_le_pow_right₀ (Nat.one_le_cast.2 NeZero.one_le) hj, div_mul_eq_mul_div, l, ← big, steps]
  exact le_of_eq (by push_cast; field_simp)

theorem eventually (a : ℝ) {i : ℕ} (hi : i ≤ 6) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, a / 2 ^ n * (T n).M ^ i ≤ ε := by
  filter_upwards [h.small a hi (Nat.zero_le _), (tendsto_root.inv_tendsto_atTop.pow 3).eventually_le_const (u := ε) (by simpa)] with n x y
  simpa using x.trans y

end AreSlow

namespace Stage
variable (T : Stage S r D₀)

def cells (a : ℕ) : Set (Lat T.ρ.cross.degrees) := {W | ∃ (B : Sheet S r D₀) (U V : _) (h : T.ρ.cross.Piece B a a 0 U V), a * (a * B.rows.u) ≤ T.M ∧ h.on.lat = W}

def pieces : Filter (Lat T.ρ.cross.degrees) := atTop.bind (𝓟 <| T.cells ·)

theorem eventually_inside (n) : ∀ᶠ W in T.pieces, ∃ (B : Boxes.Rows S r D₀ _) (a : ℕ), n ≤ a ∧ a * (a * B.u) ≤ T.M ∧ T.ρ.cross.Inside 0 a a W B :=
  eventually_bind.2 <| (eventually_ge_atTop n).mono fun a l => by
    rintro _ ⟨B, _, _, h, k, rfl⟩; exact ⟨B.rows, a, l, k, h.flat, le_rfl, Gauge.eq_zero _ (h.hi_on.trans_le h.hi), Gauge.eq_zero _ h.lo⟩

theorem le_boxed : T.pieces ≤ T.ρ.cross.boxed r D₀ T.M := le_iInf fun n => le_principal_iff.2 ((T.eventually_inside n).mono fun _ ⟨B, a, h⟩ => ⟨B, 0, a, a, h⟩)

theorem exists_deep (kills : T.ρ.cross.Kills r D₀ 𝒩) : ∃ m, T.pieces ≤ Lat.deep _ {A | T.ρ.cross.degrees.IsTame A} 𝒩 m := by
  choose B U V h area eq using fun i : Σ a, T.cells a => i.2.2
  have deep := ((Boxes.isDeep (l := atTop.comap Sigma.fst) (B := (B · |>.rows)) (fun _ => zero_mem _) (fun i => T.ρ.cross.thin _ (h i).flat) tendsto_comap
    (.of_forall fun i => ⟨le_rfl, area i⟩)).quot fun i => (h i).between le_rfl (h i).le (h i).stable.2).sub (h · |>.upper)
  refine deep.bounded.imp fun m size s mem => eventually_bind.2 ?_
  exact (eventually_comap.1 (((Lat.tendsto_deep fun _ => id).2 ⟨deep, size.mono fun i l => ⟨l, fun x n => (kills x n i.1 i.1).imp fun _ l =>
    ((h i).hi_on.trans_le (h i).hi).trans ((l (B i) 0 (zero_mem _)).trans (Submodule.comap_mono (h i).lo))⟩⟩).eventually mem)).mono
      fun a k W m => Set.mem_of_eq_of_mem (eq ⟨a, W, m⟩).symm (k ⟨a, W, m⟩ rfl)

end Stage

variable (low : ∀ n, Letters Arr I E (T n).ρ.cross.degrees Q) (R : ℕ → Rule Arr B)

variable (J c C) in
def AreJoined : Prop := ∃ a : ℝ, ∀ k, ∀ᶠ n in atTop, Joined k (a / 2 ^ n * (T n).M) 1 c C (T n).ρ ((low n).setup J b part) ((low n).setup J b part) (R n) (R n)

variable (T) in
def IteratedLimitFilter (l : Filter α) (n : α → ℕ) (W : ∀ i, Lat (T (n i)).ρ.cross.degrees) : Prop :=
  ∀ ⦃p : ∀ n, Lat (T n).ρ.cross.degrees → Prop⦄, (∀ᶠ n in atTop, ∀ᶠ W in (T n).pieces, p n W) → ∀ᶠ i in l, p (n i) (W i)

variable (J c) in
def AreDominated (o : I) : Prop := ∀ ⦃α : Type⦄ ⦃𝒰 : Ultrafilter α⦄ ⦃n : α → ℕ⦄ ⦃W μ M 𝒲⦄, IteratedLimitFilter T 𝒰.toFilter n W → 0 < μ → (∀ᶠ i in 𝒰, (W i).base.space.len ∈ Set.Icc μ M) →
  Case.IsLimit (J := J) c count b part (.map (fun i => ⟨_, low (n i), R (n i), W i, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩) 𝒰) 𝒲 → ∀ l : Site,
    Dominates (meanRank (𝒲.map (.comap (.op <| .own ·)))) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·)

variable {b part low R} in
theorem AreJoined.flat {ring arrow} (joined : AreJoined J c C b part low R) (h : AreSimple c C (T · |>.ρ.cross.degrees) 𝒩 ring arrow R) (slow : AreSlow T) (pos : 0 < (c : ℝ))
    (eq : ∀ n, (low n).ring = ring ∧ (low n).arrow = arrow n n) (kills : ∀ n, (T n).ρ.cross.Kills r D₀ 𝒩) (M : ℝ) :
    Case.Flat (J := J) c C count b part (atTop.bind fun n => ((T n).pieces ⊓ 𝓟 {W | W.base.space.len ≤ M}).map
      fun W => ⟨_, low n, R n, W, 0, fun _ => zero_mem _, fun _ _ _ => .zero_left _⟩) := fun k j U y _ δ p => by
  obtain ⟨⟨D, holds⟩, a, joined⟩ := And.intro (Setup.exists_holds pos C k j) joined
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p D
  have each (y) : ∀ᶠ n in atTop, ∀ᶠ W : Lat _ in (T n).ρ.cross.boxed r D₀ (T n).M, ∀ ⦃Z⦄ (z : W.Between Z),
      letI q := Boxes.corank ((low n).setup J b part) (R n) k j (Letters.late k U) y; q z.sub + q z.quot ≤ q W + η := by
    obtain ⟨A, adds⟩ := Boxes.exists_adds (K := K) (L := layout part) pos C k j y
    filter_upwards [joined (k + j), slow.eventually (A * a) (i := 2) (by simp) q] with n h less
    exact (adds h (by rintro _ ⟨m, i, a, rfl⟩; exact (List.mem_range'_1.1 i).1) _).mono fun W h Z z => (h z).trans (add_le_add_right (le_of_eq_of_le (by ring) less) _)
  rw [eventually_bind]
  filter_upwards [h.simple (k + j) M η q, each 0, each y] with n simple zero adds
  obtain ⟨m, deep⟩ := (T n).exists_deep (kills n)
  refine eventually_map.2 <| ((holds (y := y) (η := η) (h.bounded n) (Boxes.closed_inf (Boxes.closed_inf (Lat.closed_deep (fun _ => id) (h.nil n)) (Boxes.closed_short M)) Cross.closed_boxed)
    ((low n).cut b part k j U) small.le (.filter_mono inf_le_left (eventually_inf_principal.2 (simple (𝓐 := {A | (T n).ρ.cross.degrees.IsTame A}) _ (eq n).1 (eq n).2 (fun _ => id)
      ⟨(eq n).1 ▸ (low n).isRing.tame, fun s => (((low n).setup J b part).rings s).tame⟩ m))) (((zero.and adds).filter_mono inf_le_right).mono fun _ h => by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] using h)).filter_mono
        (le_inf (inf_le_inf_right _ deep) (inf_le_of_left_le (T n).le_boxed))).mono fun W h => h _ fun g i => ?_
  split
  exacts [i.elim, rfl]

omit [Algebra ℚ F] in
theorem corank_zero {Λ : Degrees K F} {G} {L : Layout G Arr B} (σ : Setup Λ L) (R U) (W : Lat Λ) : Boxes.corank σ R 0 0 U 0 W = W.base.space.len := by
  have eq (Z : Submodule W.V.R W.N) : times W.φ (⊥ : Subring F) Z = Z :=
    (times_le.2 fun _ m => (bot_le (a := subspaceStabilizer₂ W.φ Z)) m).antisymm (le_times (Subring.one_mem _))
  refine (congrArg₂ (· - ·) Ops.type_one (type_zero ..)).trans ((sub_zero _).trans (congrArg ENNReal.toReal ?_))
  exact ((Gauge.closure_left ..).trans (Gauge.closure_right ..)).trans (congrArg₂ (length W.V · ·) (eq _) (eq _))

end FormsAsCovers.Summit.Far.Cone
