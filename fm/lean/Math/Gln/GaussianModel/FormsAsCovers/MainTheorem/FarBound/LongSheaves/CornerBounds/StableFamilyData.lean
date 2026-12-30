import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.ConeErrorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.SimplicityAndGenericity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.StableLattices.TopClass.LevelData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Long
open Ser (C)
open Cone (StableLatticeDatum steps Variable induced graded)
open Wild.Base (surface Fn ConstantUltraPower)
open scoped NNReal ENNReal FormsAsCovers.Summit.Far.Cone

variable {P Ω₀ Arr Γ J I E α : Type} [Graph.Meets 1 P] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X : Summit.Model P 2} {T : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X} {Y : X.Over}
  [Algebra ℚ (Fn Y)] {r n w : ℕ} {D₀ : (surface Y ⊤).Excess} {Q : Set Site}

variable (T τ Y r) in
structure Stairs where
  foot : Far.Steady.Foot T τ
  (j Λ M G : ℕ → ℕ)
  allows (n : ℕ) : foot.Allows Y (j n) (Λ n) (M n) r

namespace Stairs
variable (s : Stairs T τ Y r)

abbrev stage (D₀) (n : ℕ) := Far.Steady.Foot.stage (s.allows n) D₀

abbrev cross (n : ℕ) := (s.foot.crosses Y).cross (s.Λ n)

theorem fits (n) : TwistedSubquotient.Fits (s.foot.R (s.j n)) (s.foot.cross Y (s.allows n).le) (s.cross n).A (-τ.ord T.ξ) (s.Λ n + s.foot.K) 4 := by
  have h := s.allows n
  refine ⟨⟨(s.cross n).mem, (s.foot.crosses Y).mem_branch, (s.foot.crosses Y).fast.2.1⟩, ⟨s.foot.le_chart Y h.le, h.bounds⟩, Nat.add_pos_left h.pos _, ?_⟩
  have slow : s.foot.A ≤ s.foot.K • (-τ.ord T.ξ)⁺ + (s.foot.R (s.j n))⁺ := fun p => (s.foot.cases p).elim
    (fun l => le_add_of_le_of_nonneg (l.1.trans (nsmul_eq_mul ..).ge) le_sup_right) fun l => le_add_of_nonneg_of_le (nsmul_nonneg le_sup_right _) (le_sup_of_le_left (le_sup_of_le_right l.2))
  exact (add_le_add ((s.foot.crosses Y).bounds h.long).2.1 (s.foot.le.trans slow)).trans_eq (by module)

variable (J D₀ Q n w) in
structure StableSubquotientData : Type 1 where
  B : Boxes.Sheet (surface Y ⊤) r D₀
  {k : ℕ}
  β : TwistedSubquotient B.rows.bundle (s.cross n).A (s.foot.R (s.j n)) k
  (b b' : Submodule B.V.R B.N)
  δ : ℝ≥0
  steady : β.IsSteady (-τ.ord T.ξ) b b' (s.G n * k * s.Λ n) (4 * (s.G n * k) + 3 * (polesPerDepth r + 8) * k) δ
  divides : β.Y.Divides (-τ.ord T.ξ) ∧ β.N.Divides (-τ.ord T.ξ)
  side : s.G n * k ∈ Set.Icc (4 * (steps n ^ 6 * (w + 1))) (5 * (steps n ^ 6 * (w + 1)))
  size : (steps n ^ 6 * (w + 1)) ^ 2 * B.rows.u ≤ s.M n
  [var : Variable B.φ]
  box : Cone.Graded (surface Y ⊤) r D₀ (induced B.φ)
  rank : box.rows.u = B.rows.u
  rel (i a : ℕ) : letI X := s.foot.cross Y (s.allows n).le; box.rel i a X = graded B.φ fun j => if j < i then X.bot B a a 0 else X.top B 0
  wild : J → Long.wilds B Q
  keeps (j : J) (D : P → ℝ) : (β.Y.row D).map (wild j).1 ≤ β.Y.row D ∧ (β.N.row D).map (wild j).1 ≤ β.N.row D

attribute [instance] StableSubquotientData.var

namespace StableSubquotientData
variable {s} (x : s.StableSubquotientData J n w D₀ Q)

abbrev twist (_ : s.StableSubquotientData J n w D₀ Q) (i : ℕ) : ℕ := i * (w + 1) * (s.Λ n + s.foot.K)

abbrev hi (i : ℕ) : Submodule x.B.V.R x.B.N := x.β.Y.piece (s.foot.R (s.j n)) (x.twist i • (-τ.ord T.ξ)⁺)

abbrev lo (i : ℕ) : Submodule x.B.V.R x.B.N := x.β.N.piece (s.foot.R (s.j n)) (x.twist i • (-τ.ord T.ξ)⁺)

theorem twist_le {i} (l : i ≤ steps n ^ 6) : 2 * x.twist i ≤ s.G n * x.k * s.Λ n := by grw [twist, l, (s.allows n).le, ← x.side.1]; exact le_of_eq (by ring)

def IsSpare (o : ℕ →o ℕ) : Prop := ∀ (b : Blocks Q) ⦃A j δ⦄, (∀ i < steps n ^ 6, length x.B.V (x.hi i) (x.hi 0 ⊔ x.lo i) ≤ (δ : ℝ≥0)) →
  (∀ J, ∀ o ∈ (Finset.range j).powerset.insertNone, ∀ i < steps n ^ 6, length x.B.V (x.hi i ⊓ word (length x.B.V) (x.B.φ.comp (moveHom J)) (Wide.rings b A o) (x.lo i)) (x.lo i) ≤ δ) →
    IsSlim A (3 * (25 * s.M n ^ 2) + (steps n ^ 6 : ℕ) * δ) ((steps n ^ 6 : ℕ) * (25 * s.M n ^ 2)) b j (w / steps n ^ 7) (x.β.chain (steps n ^ 6) w (s.fits n) o).lat

abbrev chain := x.β.chain (steps n ^ 6) w (s.fits n) (Classical.epsilon x.IsSpare)

theorem unit_pos : (0 : ℝ≥0) < ((steps n ^ 6 : ℕ) : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos _))

def loss (i : ℕ) : ℝ≥0∞ := letI a := steps n ^ 6 * (w + 1); length x.B.V (x.hi i ⊓ (s.foot.cross Y (s.allows n).le).bot x.B a a 0) (x.lo i)

theorem length_le {i} (l : i < steps n ^ 6) : length x.B.V (x.hi i) (x.lo i) ≤ length x.B.V x.b' ⊥ :=
  (gauge_trans _ (x.steady.spans _ (by have := x.twist_le l.le; omega))).trans (Gauge.anti_right _ bot_le)

theorem finite : length x.B.V x.b' ⊥ ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top x.steady.near,
  x.B.rows.bundle.ne_top (add_mem (zero_mem _) (nsmul_mem (s.cross n).mem _)) (x.steady.le.trans (x.β.top (zero_mem _))) ⊥⟩) (Gauge.triangle ..)

structure Lifts where
  map : J → Module.End x.B.V.R (Cone.Amb x.B.φ)
  same (j : J) (i : ℕ) (v : x.B.N) : map j (Cone.into x.B.φ i v) = Cone.into x.B.φ i ((x.wild j).1 v)
  comm (j : J) (y : Ser (Fn Y)) : Laurent.Lies Qᶜ y → Commute (map j) (induced x.B.φ y)

theorem exists_lifts {S : Set J} {a : J → Fn Y} (h : ∀ j ∈ S, Laurent.Lies Q (a j) ∧ (x.wild j).1 = x.B.φ (a j)) : ∃ ω : x.Lifts, ∀ j ∈ S, ω.map j = induced x.B.φ (C (a j)) := by
  classical
  refine ⟨⟨fun j => if j ∈ S then induced x.B.φ (C (a j)) else (x.wild j).2.choose, fun j => ?_, fun j => ?_⟩, fun _ m => by simp only [m, ↓reduceIte]⟩ <;> split_ifs with m
  exacts [fun _ => (h j m).2 ▸ Cone.C_into _, (x.wild j).2.choose_spec.1, fun _ l => ((Cone.lies_C.2 (h j m).1).apart l disjoint_compl_right).commute.map _, (x.wild j).2.choose_spec.2]

abbrev item (ω : x.Lifts) (L : Words.Letters Arr I E (s.stage D₀ n).ρ.cross.degrees Q) (arrow : ∀ a, L.arrow a ∈ L.ring ∨ L.arrow a ∈ (s.stage D₀ n).𝔠) (R : Rule Arr Γ) : StableLatticeDatum Arr Γ J I E Q (s.stage D₀) where
  n := n
  w := w
  L := L
  arrow := arrow
  R := R
  Y := x.chain.lat.scale ((steps n ^ 6 : ℕ) : ℝ≥0)⁻¹
  wild := ω.map
  keeps j := x.β.keeps _ _ _ _ (ω.same j) (x.keeps j)
  comm := ω.comm
  box := Cone.Graded.scale (Y := x.chain.lat) unit_pos x.box
  η := _
  inside := (x.β.inside _ _ _ _ x.rel (e := (x.loss · |>.toNNReal)) fun _ l =>
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top x.finite ((Gauge.mono_left _ inf_le_left).trans (x.length_le l)))).ge).scale unit_pos
  size := le_of_eq_of_le (by change _ * (_ * x.box.rows.u) = _; have := NeZero.pos (steps n); rw [x.rank]; push_cast; field_simp) x.size

theorem len_le {m : ℝ≥0} (l : length x.B.V x.b' ⊥ ≤ m) : (x.chain.lat.scale ((steps n ^ 6 : ℕ) : ℝ≥0)⁻¹).base.space.len ≤ m := by
  rw [Lat.len_scale, NNReal.coe_inv, inv_mul_le_iff₀ (NNReal.coe_pos.2 (inv_pos.1 unit_pos))]
  refine ENNReal.toReal_le_coe_of_le_coe (b := _ * m) ((congrArg (length x.B.V · (graded x.B.φ x.chain.cut)) x.chain.hi_eq).trans_le ?_)
  refine (Cone.gauge_graded (φ := x.B.φ) (n := steps n ^ 6) fun i l => Gauge.eq_zero _ (ite_eq_right l.not_gt).ge).trans_le
    ((Finset.sum_le_card_nsmul _ _ (m : ℝ≥0∞) fun i k => ?_).trans (by simp))
  exact (Gauge.mono _ (x.β.chain_hi ..).le (ite_eq_left (Finset.mem_range.1 k)).ge).trans ((x.length_le (Finset.mem_range.1 k)).trans l)

theorem kills {z} {e : ℕ} (m : z ∈ (surface Y ⊤).sec (x.k • s.foot.R (s.j n) + e • (s.foot.R (s.j n))⁺)) (i) : x.hi i ≤ (x.lo i).comap (x.B.φ z) := iSup_le fun a => Submodule.map_le_iff_le_comap.1 <|
  (x.β.Y.keeps _ (add_mem (nsmul_mem (s.fits n).mem.2.1 _) (nsmul_mem (show (s.foot.R (s.j n))⁺ ∈ _ from (surface Y ⊤).sup_mem (s.fits n).mem.2.1 (zero_mem _)) e)) m).trans <|
    x.β.Y.congr.trans <| (x.β.kill ((s.fits n).cone (x.twist i) (a + e))).trans (iSup_le fun c => x.β.N.le_piece (a + e + c))

theorem contracted {z} (m : z ∈ Cone.contracted (surface Y ⊤) (s.foot.R (s.j n))) (i) : x.hi i ≤ (x.hi i).comap (x.B.φ z) ∧ x.lo i ≤ (x.lo i).comap (x.B.φ z) := by
  obtain ⟨c, m⟩ := m
  have key (Z : Twisted x.B.rows.bundle) (D) := Submodule.map_le_iff_le_comap.1 <|
    (Z.map_piece (D := D) (s.fits n).mem.2.1 (zero_mem _) ((surface Y ⊤).mono (zero_add _).ge m)).trans (Z.piece_mono (add_zero _).le)
  exact ⟨key x.β.Y _, key x.β.N _⟩

theorem dead {z} {e : ℕ} (m : z ∈ (surface Y ⊤).sec (x.k • s.foot.R (s.j n) + e • (s.foot.R (s.j n))⁺)) : x.chain.lat.hi ≤ x.chain.lat.lo.comap (x.chain.lat.φ (C z)) :=
  x.chain.hi_eq.trans_le <| Cone.graded_le.2 fun i v k => Set.mem_of_eq_of_mem (s := graded x.B.φ x.chain.cut) (Cone.C_into (φ := x.B.φ) (n := i) z v) <|
      Cone.into_mem (φ := x.B.φ) (X := x.chain.cut) <| by
    replace k := x.kills m i ((x.β.chain_hi ..).le k)
    unfold Cone.Chain.cut; split_ifs; exacts [k, x.chain.le i k]

variable (s J D₀ Q n) in
theorem eventually_spare (wide : 5 ≤ s.G n) (many : 5 ≤ steps n) : ∀ᶠ w in atTop, ∀ x : s.StableSubquotientData J n w D₀ Q, x.IsSpare (Classical.epsilon x.IsSpare) := by
  have long := (tendsto_add_atTop_nat 1).const_mul_atTop' (NeZero.pos (steps n ^ 6))
  filter_upwards [long.eventually_gt_atTop r, long.eventually (D₀.slow (nsmul_mem (s.foot.cross Y (s.allows n).le).mem 7) one_half_pos)] with w big large x
  have f := s.fits n; have short : x.k ≤ steps n ^ 6 * (w + 1) := by nlinarith only [x.side.2, wide]
  refine Classical.epsilon_spec ((x.β.exists_cone_error_bound f (s.foot.crosses Y).fast x.divides.1 ?_ (NeZero.pos _) ?_).imp fun _ h => @h Q)
  swap
  · grw [← mul_assoc, show 4 + 1 ≤ _ from many, ← pow_succ, Nat.mul_div_le]; omega
  refine (Gauge.mono_left _ ((x.β.top (f.cone ..)).trans (x.B.rows.mono (?_ : _ ≤ (7 * (steps n ^ 6 * (w + 1))) • (s.foot.cross Y (s.allows n).le).A)))).trans
    ((x.B.rows.small (nsmul_mem (s.foot.cross Y _).mem _)).trans (ENNReal.ofReal_le_of_le_toReal ?_))
  · have fast : (s.Λ n + s.foot.K) • (-τ.ord T.ξ)⁺ ≤ 2 • (s.foot.cross Y (s.allows n).le).A :=
      ((nsmul_le_nsmul_left (posPart_nonneg _) (by have := (s.allows n).le; omega)).trans_eq (mul_smul 2 (s.Λ n) _)).trans (nsmul_le_nsmul_right (s.foot.cross Y _).fast.2.2.2 2)
    refine (add_le_add (add_le_add ((mul_smul ..).trans_le (nsmul_le_nsmul_right fast _)) (nsmul_le_nsmul_right f.le.2.1 _)) (nsmul_le_nsmul_right f.le.1 _)).trans ?_
    rw [smul_smul, ← add_nsmul, ← add_nsmul]
    exact nsmul_le_nsmul_left (s.foot.cross Y _).nonneg (by linarith only [short, big, Nat.le_mul_of_pos_left (w + 1) (NeZero.pos (steps n ^ 6))])
  have dot := (s.stage D₀ n).contracted.bound.dot; have one := (s.stage D₀ n).one_le; have u0 := x.B.rows.pos
  have size : ((steps n ^ 6 * (w + 1) : ℕ) : ℝ) ^ 2 * x.B.rows.u ≤ s.M n := mod_cast x.size
  generalize steps n ^ 6 * (w + 1) = a at size large big
  have a1 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  grw [D₀.le, (congrArg D₀.lower (mul_nsmul ..)).trans_le large]
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul (α := ℝ), ENNReal.coe_toReal]; push_cast
  calc _ ≤ x.B.rows.u * (50 * s.M n * a ^ 2) / 2 := by
        gcongr; nlinarith only [mul_le_mul_of_nonneg_left dot (sq_nonneg (a : ℝ)), mul_le_mul_of_nonneg_left one (sq_nonneg (a : ℝ))]
    _ ≤ _ := by nlinarith only [size, one]

end StableSubquotientData

variable {s} {l : Filter α} {n w : α → ℕ} (x : ∀ i, s.StableSubquotientData J (n i) (w i) D₀ Q) {m : ℝ≥0}

variable (l m) in
structure IsScaleLevelFamily : Prop where
  late : Tendsto (fun i => (n i, w i)) l (atTop.curry atTop)
  slow : Cone.AreSlow (s.stage D₀)
  long : Tendsto s.Λ atTop atTop ∧ Tendsto s.G atTop atTop
  size : ∀ᶠ i in l, length (x i).B.V (x i).b' ⊥ ≤ m
  small : Tendsto (x · |>.δ) l (𝓝 0)

namespace IsScaleLevelFamily
variable {x} (h : IsScaleLevelFamily l x m)
include h

theorem pure {A : Set (Fn Y)} (tame : ∀ n, (s.stage D₀ n).ρ.cross.degrees.IsTame A) (one : 1 ∈ A) {η : ℝ≥0} (pos : 0 < η) : ∀ᶠ i in l, ∀ a < steps (n i) ^ 6,
    (∀ J, length (x i).B.V ((x i).hi a ⊓ (length (x i).B.V).closure (times ((x i).B.φ.comp (moveHom J)) A
      ((x i).β.N.piece (s.foot.R (s.j (n i))) ((s.G (n i) * (x i).k * s.Λ (n i)) • (-τ.ord T.ξ)⁺)))) ((x i).lo a) ≤ η) ∧
    ((x i).twist a + (4 * (x i).k + 1) * s.Λ (n i) ≤ steps (n i) ^ 6 * (w i + 1) * s.Λ (n i) → (x i).loss a ≤ η) := by
  have each n := eventually_atTop.1 <| (s.foot.crosses Y).eventually_steady r D₀ (s.allows n).long (s.foot.R_le (s.allows n).deep) (𝓐 := A) (fun e l => (tame n e l).elim fun c k =>
    ⟨2 * c, fun _ _ _ _ _ G φ Z => (k G φ Z).trans (mul_le_mul' le_rfl (G.mono_left (times_mono (fun _ => ((surface Y ⊤).mono
      ((nsmul_le_nsmul_right (add_le_add le_rfl (s.foot.le.trans (s.foot.le_poles Y (s.allows n).le))) c).trans_eq (by module)) ·)) le_rfl)))⟩) one (s.G n)
      (ε := (η / 5 : ℝ≥0) / s.M n) (div_pos (by positivity) (one_pos.trans_le (s.stage D₀ n).one_le))
  choose least each using each
  filter_upwards [eventually_of_tendsto_curry h.late (.of_forall fun n => eventually_ge_atTop (s.G n * least n)), h.small.eventually_le_const (by positivity : 0 < η / 5),
    (h.long.2.comp (tendsto_fst.comp (h.late.mono_right curry_le_prod))).eventually_ge_atTop 5] with i late small (wide : 5 ≤ s.G (n i)) a lt
  have size : ENNReal.ofReal ((η / 5 : ℝ≥0) / s.M (n i) * ((x i).k ^ 2 * (x i).B.rows.u)) ≤ (η / 5 : ℝ≥0) := by
    have := (x i).B.rows.pos; have M1 : (1 : ℝ) ≤ s.M (n i) := (s.stage D₀ (n i)).one_le
    grw [← ENNReal.ofReal_coe_nnreal, show ((x i).k : ℝ) ≤ steps (n i) ^ 6 * (w i + 1) by norm_cast; nlinarith only [(x i).side.2, wide], (x i).size, div_mul_cancel₀ _ (by positivity)]
  replace each := each (n i) (x i).k (by nlinarith only [(x i).side.1, late, NeZero.pos (steps (n i) ^ 6)])
  have top : (x i).twist a ≤ s.G (n i) * (x i).k * s.Λ (n i) := by have := (x i).twist_le lt.le; omega
  have sum : 2 * (x i).δ + 3 * ENNReal.ofReal ((η / 5 : ℝ≥0) / s.M (n i) * ((x i).k ^ 2 * (x i).B.rows.u)) ≤ η := by grw [size, small]; norm_cast; exact le_of_eq (by ring)
  exact ⟨fun J => (each (β := (x i).β.move J) { (x i).steady with } top).1.trans (le_trans (add_le_add le_rfl (mul_le_mul' (by norm_num) le_rfl)) sum),
    fun early => (congrArg (fun Z => length (x i).B.V ((x i).hi a ⊓ Z) _) (Cone.bot_widen ..)).trans_le (((each (x i).steady top).2 _ (by have := (x i).side.1; omega) early).trans sum)⟩

variable (ω : ∀ i, (x i).Lifts) (L : ∀ i, Words.Letters Arr I E (s.stage D₀ (n i)).ρ.cross.degrees Q) (arrow : ∀ i a, (L i).arrow a ∈ (L i).ring ∨ (L i).arrow a ∈ (s.stage D₀ (n i)).𝔠) (R : α → Rule Arr Γ)

theorem inside : Tendsto (fun i => ((x i).item (ω i) (L i) (arrow i) (R i)).η) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)), fun ε ε0 => ?_⟩
  obtain ⟨p, p0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (1 + 3 * m : ℝ)).eventually_lt_const ε0)).exists
  have first := tendsto_fst.comp (h.late.mono_right curry_le_prod)
  filter_upwards [h.pure (A := {1}) (fun n _ l => ⟨0, fun _ _ _ _ _ G _ _ => (G.mono_left (times_mono (Set.singleton_subset_iff.2 (by simpa using (s.stage D₀ n).ρ.cross.degrees.const 0 1)) le_rfl)).trans
    (le_mul_of_one_le_left' l.le)⟩) rfl (η := (p : ℝ≥0)⁻¹) (by positivity), h.size, (h.long.1.comp first).eventually_ge_atTop (p * s.foot.K),
    (h.long.2.comp first).eventually_ge_atTop (25 * p), (tendsto_steps.comp first).eventually_ge_atTop p] with i pure size (long : _ ≤ s.Λ (n i)) (wide : _ ≤ s.G (n i)) (many : _ ≤ steps (n i))
  replace many := many.trans (Nat.le_self_pow (by simp : 6 ≠ 0) _)
  have side := (x i).side
  have each (a) (k : a ∈ Finset.range (steps (n i) ^ 6)) :
      ((x i).loss a).toNNReal ≤ (p : ℝ≥0)⁻¹ + if a ∈ Finset.Ico (steps (n i) ^ 6 - (2 * steps (n i) ^ 6 / p + 1)) (steps (n i) ^ 6) then m else 0 := by
    rw [Finset.mem_range] at k
    refine ENNReal.toNNReal_mono (b := ENNReal.ofNNReal _) ENNReal.coe_ne_top ?_
    split_ifs with last
    · exact ((Gauge.mono_left _ inf_le_left).trans (((x i).length_le k).trans size)).trans (by simp)
    refine ((pure a k).2 (Nat.le_of_mul_le_mul_left ?_ p0)).trans (by rw [add_zero])
    generalize steps (n i) ^ 6 = q at *
    have early : p * a + 2 * q ≤ p * q := by grw [(Nat.lt_mul_div_succ (2 * q) p0).le, ← mul_add]; gcongr; rw [Finset.mem_Ico] at last; omega
    have k0 : 0 < (x i).k := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos four_pos (Nat.mul_pos (by omega) (w i).succ_pos)) side.1)
    have short : p * (4 * (x i).k + 1) ≤ q * (w i + 1) := by nlinarith only [side.2, Nat.mul_le_mul_right (x i).k wide, Nat.le_mul_of_pos_right p k0]
    linarith only [Nat.mul_le_mul_right ((w i + 1) * s.Λ (n i)) early, Nat.mul_le_mul_right (s.Λ (n i)) short, Nat.mul_le_mul_right (w i + 1) (Nat.mul_le_mul k.le long)]
  refine lt_of_le_of_lt ?_ small
  have sum := Finset.sum_le_sum each
  grw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_le_card Finset.inter_subset_right, Nat.card_Ico, tsub_tsub_le] at sum
  change (((steps (n i) ^ 6 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * ((∑ a ∈ _, ((x i).loss a).toNNReal : ℝ≥0) : ℝ) ≤ _
  grw [sum]
  generalize steps (n i) ^ 6 = q at many
  have := p0.trans_le many
  simp only [nsmul_eq_mul]; push_cast
  grw [Nat.cast_div_le]; push_cast; field_simp
  nlinarith only [(Nat.cast_le (α := ℝ)).2 many, m.coe_nonneg]

theorem stableFamily_norm_bound (b : Blocks Q) {A : Subring (Fn Y)} (tame : ∀ n o, (s.stage D₀ n).ρ.cross.degrees.IsTame (Wide.rings b A o)) : ∃ m : ℕ → ℝ≥0, ∀ k, ∀ η > 0, ∀ᶠ i in l,
    IsSlim A η (m (n i)) b k (w i / steps (n i) ^ 7) ((x i).item (ω i) (L i) (arrow i) (R i)).Y := by
  refine ⟨fun n => ((steps n ^ 6 : ℕ) : ℝ≥0)⁻¹ * ((steps n ^ 6 : ℕ) * (25 * s.M n ^ 2)), fun k η pos => ?_⟩
  have first := tendsto_fst.comp (h.late.mono_right curry_le_prod)
  filter_upwards [eventually_of_tendsto_curry h.late (((h.long.2.eventually_ge_atTop 5).and (tendsto_steps.eventually_ge_atTop 5)).mono fun n l => StableSubquotientData.eventually_spare J n D₀ Q s l.1 l.2),
    (eventually_all_finset (Finset.range k).powerset.insertNone).2 fun o _ => h.pure (tame · o) (one_mem _) (half_pos pos), h.small.eventually_le_const (half_pos pos),
    first.eventually (h.slow.le (150 / η))] with i spare pure small (slow : 150 / η * (s.M (n i) : ℝ) ^ 6 ≤ 2 ^ (n i / 40))
  have key := (spare (x i) b (A := A) (j := k) (δ := η / 2) (fun a l => (Gauge.anti_right _ (sup_le_sup_right ((x i).steady.le.trans ((x i).β.Y.le_piece 0 (by simp))) _)).trans
      (((x i).steady.fills (by have := (x i).twist_le l.le; omega)).trans (ENNReal.coe_le_coe.2 small))) fun J o m a l =>
    (Gauge.mono_left _ (inf_le_inf_left _ (word_mono le_rfl ((x i).β.N.piece_mono (nsmul_le_nsmul_left (posPart_nonneg _) (by have := (x i).twist_le l.le; omega)))))).trans
      ((pure o m a l).1 J)).scale b (StableSubquotientData.unit_pos (n := n i))
  suffices le : _ from ⟨key.size, key.narrow.trans (ENNReal.coe_le_coe.2 le), key.shift.trans (ENNReal.coe_le_coe.2 le), (key.pure · · · |>.trans (ENNReal.coe_le_coe.2 le))⟩
  have q0 := NeZero.pos (steps (n i)); have M1 : (1 : ℝ) ≤ s.M (n i) := (s.stage D₀ (n i)).one_le
  replace slow : 150 / η * (s.M (n i) : ℝ) ^ 2 ≤ steps (n i) ^ 6 := by
    grw [pow_le_pow_right₀ M1 (by simp : 2 ≤ 6), slow]; exact mod_cast (Nat.le_self_pow four_ne_zero _).trans (Nat.le_self_pow (by simp : 6 ≠ 0) (steps (n i)))
  rw [← NNReal.coe_le_coe]; push_cast; field_simp at slow ⊢; linarith only [slow]

end FormsAsCovers.Summit.Far.End.Stairs.IsScaleLevelFamily
