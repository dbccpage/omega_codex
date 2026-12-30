import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.BranchMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.ContractedRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SixPartsCriterion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ArbitraryDimension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ChartsAbsorbPoles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Steady
open Finset Filter Grand.Limit
open Wild.Base (surface Fn ConstantUltraPower dot)
open Boxes (Cross Sheet)

section
variable {K F P : Type} [GaussianFoundations.Laurent.OpField K] [GaussianFoundations.Laurent.OpField F] [Grand.Variety.Consts K F] {S : Boxes.Surface K F P} {r : ℕ} {D₀ : S.Excess} {f G v : P → ℝ} (X : Cross S f)

theorem shares_self : X.Shares X := ⟨rfl, rfl, le_add_of_nonneg_left X.z_nonneg, 1, (le_add_of_nonneg_right X.z_nonneg).trans (one_smul ..).ge⟩

theorem top_le_bot (B : Sheet S r D₀) (flat : G ∈ X.flat) (m : ℕ) : X.top B (G - ((r + 1) * m) • (X.U ⊓ X.z)) ≤ X.bot B m m G := iSup_le fun n => by
  obtain ⟨t, mem, -⟩ := flat
  have key := B.rows.skoda (add_mem mem (nsmul_mem X.mem n)) (nsmul_mem X.band.2 m) (nsmul_mem X.fibre.2 m)
  rw [show m • (1 • X.A - X.U) ⊔ m • (1 • X.A - X.z) = m • (X.A - X.U ⊓ X.z) by ext; simp [← max_sub_sub_left, mul_max_of_nonneg]] at key
  have pos := nsmul_nonneg (le_inf X.U_nonneg X.z_nonneg) (r * m)
  refine (B.rows.mono ((le_add_of_nonneg_right (nsmul_nonneg X.nonneg (t + (r + 1) * m))).trans_eq (by module))).trans (key.trans (sup_le_sup ?_ ?_)) <;>
    exact B.rows.bundle.row_le_loc X.toChart (t + n + (r + 1) * m) ((le_add_of_nonneg_right pos).trans_eq (by module))

variable {X} in
theorem nil_of_le {x c} (h : X.Scalar v x) (l : X.U ⊓ X.z ≤ (c : ℕ) • (v + X.A)) (b m) : ∃ j : ℕ, ∀ B : Sheet S r D₀, ∀ G ∈ X.flat, X.top B G ≤ (X.bot B b m G).comap (B.φ (x ^ j)) :=
  ⟨_, fun B _ flat => (h.top_le l ((r + 1) * (b + m))).trans <| Submodule.comap_mono <| (top_le_bot X B flat _).trans <|
    sup_le_sup (X.hi_mono B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg le_self_add) _)) (X.hi_mono B.rows.bundle (sub_le_sub_left (nsmul_le_nsmul_left X.z_nonneg le_add_self) _))⟩

end

variable {P E : Type} [Graph.Meets 1 P] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {X : Summit.Model P 2}

structure Foot (T : Strip Ω) (τ : Torus E X) where
  vol : X.vol = Tests.volume
  slow : E
  meet : 0 < dot (-τ.ord slow)⁺ (-τ.ord T.ξ)⁺
  A : P → ℝ
  convex : IsConvex A
  le : (-τ.ord slow)⁺ ≤ A
  K : ℕ
  on (p : P) : (∀ i, 0 < τ.ord (T.u i) p) → A p ≤ K * (-τ.ord T.ξ)⁺ p ∧ ∀ i, τ.ord T.y p ≤ τ.ord (T.u i) p + K * (-τ.ord T.ξ)⁺ p

namespace Foot
variable {T : Strip Ω} {τ : Torus E X} (B : Foot T τ) (Y : X.Over) {j Λ M r : ℕ}

set_option quotPrecheck false
local notation "𝐲" => τ.ord T.y
local notation "𝐳" => (-τ.ord T.ξ)⁺

def q : P → ℝ := univ.sup' ⟨T.j₀, mem_univ _⟩ (fun i => -τ.ord (T.cut 0 (.inr i))) ⊔ (2 • B.A - 𝐲)

abbrev R (j : ℕ) : P → ℝ := (-𝐲 + (2 * j) • 𝐳) ⊔ B.q

theorem cases (p) : B.A p ≤ B.K * 𝐳 p ∧ B.q p + 𝐲 p ∈ Set.Icc 0 (2 * (B.K * 𝐳 p)) ∨ |𝐲 p| ≤ B.q p ∧ B.A p ≤ B.q p := by
  have A0 : 0 ≤ B.A p := (posPart_nonneg _).trans B.le p
  have le {a} : B.q p ≤ a ↔ (∀ i, 𝐲 p - 2 * τ.ord (T.u i) p ≤ a) ∧ 2 * B.A p - 𝐲 p ≤ a := by simp [q, Strip.cut]
  obtain ⟨x, y⟩ := le.1 le_rfl
  by_cases! on : ∀ i, 0 < τ.ord (T.u i) p
  · obtain ⟨a, b⟩ := B.on p on
    exact .inl ⟨a, by linarith only [y, A0], le_sub_iff_add_le.1 (le.2 ⟨fun i => by linarith only [b i], by linarith only [a]⟩)⟩
  obtain ⟨i, l⟩ := on
  refine .inr ⟨abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith only [x i, y, l, A0]

theorem convex_q : IsConvex B.q := Divisors.sup_mem (sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun _ _ => Divisors.unit_mem (neg_mem (τ.unit _)))
  (by rw [two_smul]; exact Divisors.add_mem (Divisors.add_mem B.convex B.convex) (Divisors.unit_mem (neg_mem (τ.unit _))))

theorem crosses : Long.Crosses (surface Y ⊤) (-𝐲) (-τ.ord T.ξ) B.q (τ.fn Y T.y) (τ.fn Y T.ξ) := by
  have scalar (φ) : Long.IsScalar (surface Y ⊤) (-τ.ord φ) (τ.fn Y φ) := have h := τ.isMonomial Y φ; ⟨h.central, ⟨h.convex, h.mem⟩, h.inv.convex, h.inv_mem⟩
  have pencil := Boxes.isPencil (Y := Y) (neg_mem (τ.unit T.ξ))
  refine ⟨scalar _, scalar _, B.convex_q, fun p neg _ => ?_, by rw [← posPart_sub_negPart (-τ.ord T.ξ), map_sub, pencil.same, sub_self], pencil.null⟩
  have z : 𝐳 p = 0 := max_eq_right neg.le
  obtain ⟨-, -, l⟩ | ⟨l, -⟩ := B.cases p
  · rw [z] at l; dsimp; linarith
  exact sub_nonneg.2 (le_of_abs_le l)

theorem R_cases (l : B.K ≤ j) (p) : B.R j p = -𝐲 p + 2 * j * 𝐳 p ∨ |𝐲 p| ≤ B.q p := (B.cases p).imp (fun h => by
  have z : 0 ≤ 𝐳 p := le_max_right ..; have := h.2.2; grw [l] at this
  simp only [R, Pi.sup_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul (α := ℝ)]; push_cast; exact max_eq_left (by dsimp only [Pi.neg_apply]; linarith only [this])) And.left

theorem R_le (l : B.K ≤ j) : B.R j ≤ -𝐲 + (2 * j) • 𝐳 + 2 • (B.R j)⁺ := fun p => by
  have : 0 ≤ j * 𝐳 p := mul_nonneg j.cast_nonneg (le_max_right ..); have : B.q p ≤ B.R j p := le_max_right ..
  have : B.R j p ≤ (B.R j)⁺ p ∧ 0 ≤ (B.R j)⁺ p := max_le_iff.1 le_rfl
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul (α := ℝ)]; push_cast
  obtain h | h := B.R_cases l p <;> linarith [le_abs_self (𝐲 p), this.1, this.2]

theorem isBranch (l : B.K ≤ j) : Long.IsBranch (-𝐲) (-τ.ord T.ξ) (B.R j) (2 * j) :=
  ⟨Divisors.sup_mem (Divisors.add_mem (τ.isMonomial X.self _).convex ((τ.isMonomial X.self _).poles _)) B.convex_q, le_sup_left, 2, B.R_le l⟩

theorem le_R (i) : -τ.ord (T.cut j i) ≤ B.R j := fun p => neg_le.1 <| le_trans (Strip.le_core.2 ⟨neg_le.1 (le_max_of_le_left (by simp [sub_eq_neg_add])), fun i =>
  neg_le.1 (le_max_of_le_right (le_max_of_le_left (le_of_eq_of_le (by simp [Strip.cut]) (le_sup' (fun i => -τ.ord (T.cut 0 (.inr i))) (mem_univ i) p))))⟩) (Strip.core_le i p)

theorem le_poles (l : B.K ≤ Λ) : B.A ≤ ((B.crosses Y).cross Λ).A := fun p => by
  have z : 0 ≤ 𝐳 p := le_max_right ..
  change _ ≤ max _ 0 + max _ 0 + Λ • 𝐳 p
  obtain ⟨h, -⟩ | ⟨-, h⟩ := B.cases p
  exacts [le_add_of_nonneg_of_le (by positivity) (by grw [h, l, nsmul_eq_mul]), le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_max_of_le_left h) (le_max_right ..)) (by positivity)]

abbrev cross (l : B.K ≤ Λ) : Cross (surface Y ⊤) (Λ • 𝐳) :=
  Cone.widen ((B.crosses Y).cross Λ) (Fibres.Finer.convex_pos (neg_mem (τ.unit B.slow))) ⟨posPart_nonneg _, B.le.trans (B.le_poles Y l)⟩

theorem le_chart (l : B.K ≤ Λ) : ((B.crosses Y).cross Λ).A ≤ (B.cross Y l).A := le_add_of_nonneg_right (posPart_nonneg _)

theorem R_add_le (l : B.K ≤ j) (lt : 2 * j ≤ Λ) : B.R j + ((B.crosses Y).cross Λ).U ≤ ((B.crosses Y).cross Λ).A := fun p => by
  have z : 0 ≤ 𝐳 p := le_max_right ..
  have h : 0 ≤ 2 * j * 𝐳 p ∧ 2 * j * 𝐳 p ≤ Λ * 𝐳 p := ⟨by positivity, by gcongr; exact mod_cast lt⟩
  have c := B.R_cases l p
  change B.R j p + (max (max (B.q p) 0 + -𝐲 p) 0 - (max (B.q p) 0 + -𝐲 p)) ≤ max (B.q p) 0 + max (max (B.q p) 0 + -𝐲 p) 0 + Λ • 𝐳 p
  rw [show B.R j p = max (-𝐲 p + 2 * j * 𝐳 p) (B.q p) by simp] at c ⊢
  rw [nsmul_eq_mul]; rw [abs_le] at c
  generalize 2 * j * 𝐳 p = x, Λ * 𝐳 p = y, B.q p = q, 𝐲 p = u at h c; clear * - h c; grind only [max_def]

theorem on_curve (l : B.K ≤ Λ) {p} (pos : 0 < (B.cross Y l).U p) : (B.cross Y l).U p ≤ 𝐲 p ∧ ∀ i, 0 < τ.ord (T.u i) p := by
  have le (i) : 𝐲 p - 2 * τ.ord (T.u i) p ≤ B.q p := le_max_of_le_left (le_of_eq_of_le (by simp [Strip.cut]) (le_sup' (fun i => -τ.ord (T.cut 0 (.inr i))) (mem_univ i) p))
  rw [show (B.cross Y l).U p = max (max (B.q p) 0 + -𝐲 p) 0 - (max (B.q p) 0 + -𝐲 p) from rfl] at pos ⊢
  generalize B.q p = q, 𝐲 p = u at le pos
  have : q < u := by clear * - pos; grind only [max_def]
  exact ⟨by clear * - pos; grind only [max_def], fun i => by linarith only [le i, this]⟩

theorem framed (l : B.K ≤ Λ) : (B.cross Y l).Framed (-τ.ord B.slow) (Λ • -τ.ord T.ξ) (τ.fn Y T.ξ ^ Λ) :=
  have e (v : P → ℝ) : (Λ • v)⁺ = Λ • v⁺ := funext fun _ => by simp [posPart_def, mul_max_of_nonneg]
  ⟨(τ.isMonomial Y _).pow Λ, e _, by
    change _ = Λ • (𝐳 - -τ.ord T.ξ)
    rw [smul_sub, ← e, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', posPart_sub_negPart], B.le.trans ((B.le_poles Y l).trans (B.le_chart Y l))⟩

theorem meets (pos : 0 < Λ) (l : B.K ≤ Λ) : 0 < dot (-τ.ord B.slow)⁺ (Λ • -τ.ord T.ξ)⁺ := by rw [(B.framed X.self l).poles, map_nsmul]; exact nsmul_pos B.meet pos.ne'

theorem exists_size (r : ℕ) : ∃ C : ℕ, 100 * (r + 1) ^ 2 ≤ C ∧ 1 ≤ C * dot (-τ.ord B.slow)⁺ 𝐳 ∧ ∀ ⦃Λ⦄ (l : B.K ≤ Λ), 0 < Λ →
    dot (B.cross Y l).A (B.cross Y l).A ≤ (C * Λ : ℕ) ∧ (B.cross Y l).width ≤ (C * Λ : ℕ) := by
  obtain ⟨A, e⟩ : ∃ A, ∀ {Λ} (l : B.K ≤ Λ), (B.cross Y l).A = A + Λ • 𝐳 := ⟨_, fun _ => add_right_comm ..⟩
  have large := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (((eventually_ge_atTop _).and ((large.atTop_mul_const B.meet).eventually_ge_atTop 1)).and ((large.eventually_ge_atTop (|dot A A| + dot A 𝐳 + dot 𝐳 A)).and
    (large.eventually_ge_atTop (dot ((B.crosses Y).cross 0).U 𝐳)))).exists.imp fun C ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, fun Λ l pos => ?_⟩
  change _ ∧ dot ((B.crosses Y).cross 0).U (Λ • 𝐳) ≤ _
  simp only [e, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, show dot 𝐳 𝐳 = 0 from (B.crosses Y).null, nsmul_eq_mul (α := ℝ), Nat.cast_mul]
  exact ⟨by linear_combination (Λ : ℝ) * c + (le_abs_self (dot A A)).trans (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 pos)), by grw [d, mul_comm]⟩

def size (r : ℕ) : ℕ := (B.exists_size Y r).choose

variable (j Λ M r) in
structure Allows : Prop where
  deep : B.K ≤ j
  long : 2 * j < Λ
  large : B.size Y r * Λ ≤ M
  two : 2 ≤ r

theorem allows (l : B.K ≤ j) (two : 2 ≤ r) : B.Allows Y j (2 * j + 1) (B.size Y r * (2 * j + 1)) r := ⟨l, by simp, le_rfl, two⟩

variable {B Y} (h : B.Allows Y j Λ M r) (D₀ : (surface Y ⊤).Excess)

include h in
theorem Allows.le : B.K ≤ Λ := by have := h.1; have := h.2; omega

include h in
theorem Allows.pos : 0 < Λ := h.2.pos

theorem Allows.bounds : (B.R j)⁺ ≤ (B.cross Y h.le).A ∧ 𝐳 ≤ (B.cross Y h.le).A :=
  have l := ((B.crosses Y).bounds h.long).1.trans (B.le_chart Y h.le)
  ⟨le_of_add_le_of_nonneg_left l (posPart_nonneg _), le_of_add_le_of_nonneg_right l (posPart_nonneg _)⟩

set_option maxHeartbeats 1000000 in
abbrev stage : Cone.Stage (surface Y ⊤) r D₀ where
  ρ := ((B.framed Y h.le).reference B.vol (τ.isMonomial Y B.slow) (B.meets h.pos h.le)).weaken D₀ h.two
  s := (-τ.ord B.slow)⁺
  ξ := τ.fn Y T.ξ
  M := M
  𝔠 := Cone.contracted (surface Y ⊤) (B.R j)
  Θ w := Cone.twists (B.R j) (B.cross Y h.le) (w + 1)
  twists _ := Cone.areTwists h.bounds.1
  const a := ⟨0, Wild.Base.sec_mono (by simp) ((B.cross Y h.le).degrees.const 0 a)⟩
  width := ((B.exists_size Y r).choose_spec.2.2 h.le h.pos).2.trans (mod_cast h.large)
  reached := (Boxes.areReached (fun _ => B.framed Y h.le) (fun _ => B.framed Y h.le) (fun _ => shares_self _)
    B.vol (τ.isMonomial Y B.slow) (B.meets h.pos h.le) ⟨_, fun _ => le_rfl⟩).1.weaken D₀ h.two
  skoda := (eventually_ge_atTop 2).mono fun w l => Cone.generates (k := Λ) (c := 6) (e := 2 * Λ) (τ.isMonomial Y T.ξ)
    ⟨∅, le_rfl, by simp, fun γ _ => FormsAsCovers.Near.Lift.fixed_of_central (Submonoid.mem_center_iff.2 fun b => ((τ.isMonomial Y T.ξ).central b).symm) γ⟩ (B.isBranch h.deep).convex
    (show _ = _ - Λ • (𝐳 - -τ.ord T.ξ) by module) h.bounds.2 h.bounds.1 (by
      have l := ((B.crosses Y).bounds h.long).2.1
      exact (add_le_add l ((B.le.trans (B.le_poles Y h.le)).trans l)).trans_eq (by module)) (by omega)
  contracted := by
    obtain ⟨big, meet, small⟩ := (B.exists_size Y r).choose_spec
    have more := (Nat.le_mul_of_pos_right _ h.pos).trans h.large
    replace big := big.trans more
    have a : (B.cross Y h.le).Under 1 (-τ.ord B.slow)⁺ := ⟨Fibres.Finer.convex_pos (neg_mem (τ.unit _)), by
      exact (surface Y ⊤).congr ((B.crosses Y).cross Λ).mem (by dsimp only [cross, Cone.widen]; module)⟩
    have base := Cone.isContracted (Z := B.cross Y h.le) (M := M) (.of B.vol (τ.isMonomial Y B.slow) (B.framed Y h.le).fast (B.meets h.pos h.le)) B.vol
      ⟨2, by simpa only [Wild.Base.Pencils.deg, one_smul, two_smul] using add_le_add (B.framed Y h.le).slow ((B.framed Y h.le).poles.trans_le (B.cross Y h.le).fast.2.2.2)⟩
      ((B.framed Y h.le).zeros ▸ Fibres.Finer.convex_pos (neg_mem (B.framed Y h.le).fast.unit)) (B.framed Y h.le).eq (B.framed Y h.le).poles (B.framed Y h.le).slow a
      ⟨(B.cross Y h.le).fast.1, (surface Y ⊤).congr (add_mem ((B.crosses Y).cross 0).mem a.1) (by dsimp only [cross, Cone.widen, Long.Crosses.cross]; module)⟩
      (le_trans (by grw [← h.two]; rfl) big) ((small h.le h.pos).1.trans (mod_cast h.large)) (by
        have := B.meet
        change _ ≤ _ * dot (-τ.ord B.slow)⁺ (Λ • -τ.ord T.ξ)⁺
        grw [(B.framed Y h.le).poles, map_nsmul, ← le_self_nsmul B.meet.le h.pos.ne', ← more]; exact meet)
      (Cone.contracts _ (B.crosses Y) (B.isBranch h.deep) h.long _ _ (by nlinarith only [big, h.two]))
    exact ⟨{ base.bound with big }, Cone.contracts a.1 (B.crosses Y) (B.isBranch h.deep) h.long ⟨posPart_nonneg _, B.le.trans (B.le_poles Y h.le)⟩ _ (by nlinarith only [big]),
      base.row, base.area⟩

theorem cross_le_ord_cut_add (i) : (B.cross Y h.le).U ≤ τ.ord (T.cut j i) + (B.cross Y h.le).A :=
  neg_add_le_iff_le_add.1 ((add_le_add (B.le_R i) le_rfl).trans ((B.R_add_le Y h.deep h.long.le).trans (B.le_chart Y h.le)))

theorem divides (i) : (B.cross Y h.le).Divides (B.cross Y h.le).U (τ.ord (T.u i)) := ⟨1, one_pos, fun p => by
  have x := cross_le_ord_cut_add h (.inr i) p; have y := cross_le_ord_cut_add h (.inl false) p
  generalize (B.cross Y h.le).U = U, (B.cross Y h.le).A = A at x y
  simp [Strip.cut] at x y ⊢; linarith only [x, y]⟩

theorem dead {m : ℕ} {t : ℚ} (l : m ≤ t) (i) (Z : Sheet (surface Y ⊤) r D₀) : (B.cross Y h.le).top Z 0 ≤ ((B.cross Y h.le).bot Z m m 0).comap (Z.φ (τ.fn Y (t • (T.cut j i).1))) := by
  have x := τ.isMonomial Y (t • (T.cut j i).1); have le := cross_le_ord_cut_add h i
  generalize B.cross Y h.le = C at le ⊢
  refine Submodule.map_le_iff_le_comap.1 ((Z.rows.bundle.map_loc C.toChart x.convex x.mem 0).trans (le_sup_of_le_left (Z.rows.bundle.loc_le C.toChart ⌈(t : ℝ)⌉₊ fun p => ?_)))
  replace l : (m : ℝ) ≤ t := mod_cast l
  have : 0 ≤ C.A p := C.nonneg p; have : 0 ≤ C.U p := C.U_nonneg p; have := m.cast_nonneg.trans l
  rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ m, ← Nat.cast_smul_eq_nsmul ℝ ⌈(t : ℝ)⌉₊]
  change 0 + -(t * _) ≤ 0 - m * C.U p + _ * C.A p
  replace le : C.U p ≤ τ.ord (T.cut j i) p + C.A p := le p
  linear_combination (t : ℝ) * le + C.U p * l + C.A p * Nat.le_ceil (t : ℝ)

theorem mem_contracted {m : ℕ} {φ} (l : -τ.ord φ ≤ m • (T.core τ.ord j)⁻) : (τ.fn Y φ).1 ∈ (stage h D₀).𝔠 ∧ (τ.fn Y φ).1 ∈ (B.cross Y h.le).degrees.sec m :=
  have mem := Wild.Base.sec_mono (l.trans (nsmul_le_nsmul_right (posPart_mono (neg_le.2 (le_inf' _ _ fun i _ => neg_le.1 (B.le_R i)))) m)) (τ.isMonomial Y φ).mem
  ⟨⟨m, mem⟩, Wild.Base.sec_mono (nsmul_le_nsmul_right h.bounds.1 m) mem⟩

end Foot
end FormsAsCovers.Summit.Far.Steady
