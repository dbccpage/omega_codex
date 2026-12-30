import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.StrictModels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.LowPart

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines Set
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneObj)
open Infinity.True.Inverse (Down.all Down.plain Down.rl Down.gradedHomologyLength_eq_elength_part Down.tri_cone Down.cone_exact)
open Blur.Letters (high)
open scoped ENNReal NNReal

variable {R : Type} [Ring R] [BigLength R] {r b : ℕ} {x : ℝ≥0∞}

local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

section

variable {X Y Q : (space r).Large R} {M : GrMod (spaceDeg r) (ModuleCat.{0} R)}

def IsFaint (b : ℕ) (x : ℝ≥0∞) (q : X ⟶ Q) : Prop := ∀ n ≤ b, ∑' j : Iio (0 : ℤ), Q.hl n j ≤ x ∧ hrank q n 0 ≤ x

def given (ι : ((space r).of R).obj M ⟶ X) (a : ℤ) := ((toSec (space r) R a).app M ≫ (Sec (space r) R a).map ι).hom.range

variable (M Y) in
structure Fills (b : ℕ) (x : ℝ≥0∞) : Prop where
  low : ∀ a < 0, elen (M.obj a) = 0
  finite : ∀ a ≤ (b : ℤ), elen (M.obj a) ≠ ∞
  flaw : ∀ a : ℤ, r < a → a ≤ b → total (Down.all (Down.plain r)) (one.obj M) a ≤ x
  size : ∀ n ≤ b, Y.hl n 0 ≤ elen (M.obj n) + x
  out : ∃ (X Q : _) (p : Y ⟶ X) (q : X ⟶ Q) (ι : ((space r).of R).obj M ⟶ X), IsTri p q ∧ ∀ n ≤ b, (∀ j < 0, X.hl n j = 0 ∧ Q.hl n j = 0) ∧
    𝔤 (given ι n) ⊥ = elen (M.obj n) ∧ 𝔤 (given ι n) ((Sec (space r) R n).map q).hom.ker = 0

theorem gauge_given {K} (u : K ⟶ one.obj M) (ι : _ ⟶ X) (a) : 𝔤 (given ι a) (rng (((space r).Q R).map u ≫ ι) a) ≤ Down.rl (CochainComplex.mappingCone u) a 0 := by
  obtain ⟨g, _, _, _, _, e, -⟩ := Down.cone_exact ((part _ R a).map u) 0
  let κ := (complexToSections (space r) R a).app (one.obj M) ≫ (Sec (space r) R a).map ι
  refine ((𝔤).mono (X' := .map κ.hom ⊤) (Y' := ((PartCohomology _ R a 0).map u).hom.range.map κ.hom) (by rintro _ ⟨v, e⟩; exact ⟨_, trivial, e⟩) ?_).trans (((𝔤).map_le ..).trans ?_)
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [rng, Functor.map_comp]
    exact ⟨(complexToSections (space r) R a).app K v, congr((Sec (space r) R a).map ι ($((complexToSections (space r) R a).naturality u) v)).symm⟩
  · exact (congrArg _ e.moduleCat_range_eq_ker).trans_le (by grw [← (𝔤).map_bot, Submodule.map_top, ← erank_eq, imageLength_le_tgt, Infinity.True.Inverse.Down.gradedHomologyLength_cone])

theorem Fills.exists_roof_homologyLength_le (h : Fills Y M b x) (l : r ≤ b) : ∃ (K : (space r).Mod R) (Z Q W : _) (z : Z ⟶ K.obj) (c : _ ⟶ Q) (y : Z ⟶ Y) (w : _ ⟶ W),
    IsTri z c ∧ IsTri y w ∧ IsFaint b (6 * (b + 1) ^ (r + 2) * x) c ∧ IsFaint b (6 * (b + 1) ^ (r + 2) * x) w ∧
      ∀ n ≤ b, (∀ j < 0, Q.hl n j = 0) ∧ ∑' j : Ioi (0 : ℤ), K.obj.hl n j ≤ 6 * (b + 1) ^ (r + 2) * x := by
  obtain ⟨K, u, fin, k⟩ := exists_finite h.low (fun a _ => h.finite a (by omega)) h.flaw
  obtain ⟨X, Q, p, q, ι, t, o⟩ := h.out
  have first : x ≤ (b + 1) ^ (r + 2) * x := le_mul_of_one_le_left' (one_le_pow₀ le_add_self)
  rw [mul_assoc]
  generalize (b + 1) ^ (r + 2) * x = δ at *
  have near n (l : n ≤ b) := (gauge_given u ι n).trans ((le_total (l := []) 0).trans (k n l).2)
  have le (n : ℕ) (l : n ≤ b) j := ((k n l).1 j).trans_le ((Down.tri_cone u).le_left [] n j)
  generalize ((space r).Q R).map u ≫ ι = g at near
  generalize ((space r).Q R).obj K = E at *
  have rest n (l : n ≤ b) : ∑' j, indicator {0}ᶜ (E.hl n) j ≤ δ := le_trans (ENNReal.tsum_le_tsum fun j => indicator_apply_le' (fun m =>
    (le n l j).trans_eq ((congrArg _ (rl_one_obj_eq_ite.trans (ite_eq_right m))).trans (add_zero _))) fun _ => zero_le) (((Equiv.subRight 1).tsum_eq _).trans_le (k n l).2)
  have size n (l : n ≤ b) : E.hl n 0 ≤ δ + elen (M.obj n) := (le n l 0).trans (add_le_add ((le_total _).trans (k n l).2) rl_one_obj_eq_ite.le)
  have rank n (l : n ≤ b) : elen (M.obj n) ≤ δ + hrank g n 0 := by grw [← (o n l).2.1, ← near n l, ← gauge_rng, ← (𝔤).triangle]
  have dies n (l : n ≤ b) : hrank (g ≫ q) n 0 ≤ 2 * δ := ENNReal.le_of_add_le_add_right (h.finite n (by omega)) <| by
    grw [← gauge_rng, rng_comp, (𝔤).map_bot, (𝔤).triangle _ (given ι n), (o n l).2.2, add_zero, ← (o n l).2.1, (𝔤).swap bot_le bot_le, near n l, gauge_rng,
      hrank_le_src, size n l, (o n l).2.1, two_mul, add_assoc]
  obtain ⟨Z, z, tz⟩ := IsTri.cocone (g ≫ q)
  obtain ⟨y, w, ty⟩ : IsExt Z Y (cone g) :=
    ((ext_comp (f := g) (g := q) rfl).of_iso (.refl _) tz.coneIso' t.coneIso').rot.shift (-1) |>.of_iso (shiftShiftNeg ..) (shiftShiftNeg ..) (shiftShiftNeg ..)
  obtain ⟨d, td⟩ := (tri_cone g).inv
  obtain ⟨e, te⟩ := td.inv
  have neg n (l : n ≤ b) j (p : j < 0) : (cone g).hl n j ≤ hrank d n (j + 1) := by
    simpa [((o n l).1 j p).1] using (cohomologyLength_eq_hrank_add te n (j + 1)).trans_le (add_le_add (hrank_le_src ..) le_rfl)
  have ker n (l : n ≤ b) : (cone g).hl n (-1) ≤ 2 * δ := (neg n l _ (by simp)).trans <| ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ fin n 0) (hrank_le_src g ..)) (by grw [neg_add_cancel, ← cohomologyLength_eq_hrank_add td, size n l, rank n l, two_mul, add_assoc])
  have six (m : ℕ) (l : m ≤ 6) : m * δ ≤ 6 * δ := mul_le_mul' (mod_cast l) le_rfl
  refine ⟨⟨E, fin⟩, Z, Q, _, z, _, y, w, tz, ty, fun n l => ⟨(ENNReal.tsum_eq_zero.2 fun j => ((o n l).1 _ j.2).2).trans_le zero_le, (dies n l).trans (six 2 (by simp))⟩,
    fun n l => ⟨?_, ?_⟩, fun n l => ⟨fun j p => ((o n l).1 j p).2, ?_⟩⟩
  · grw [tsum_subtype, ENNReal.tsum_le_tsum (g := fun j => (if j = -1 then 2 * δ else 0) + indicator {0}ᶜ (E.hl n) (j + 1)) fun j =>
      indicator_apply_le' (fun m => ?_) fun _ => zero_le, ENNReal.tsum_add, tsum_ite_eq, ← six 3 (by simp)]
    · exact (add_le_add le_rfl (((Equiv.addRight 1).tsum_eq _).trans_le (rest n l))).trans_eq (by ring)
    split_ifs with e
    exacts [le_add_right (e ▸ ker n l), by grw [neg n l j m, hrank_le_tgt]; simp [show j + 1 ≠ 0 by omega]]
  · obtain ⟨v, tv⟩ := ty.inv
    obtain rfl | f := eq_or_ne δ ∞
    · simp
    have size := (h.size n l).trans (add_le_add le_rfl first)
    refine ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h.finite n (by omega), f⟩) ((hrank_le_tgt y n 0).trans size)) ?_
    grw [← cohomologyLength_eq_hrank_add ty, size, rank n l, hrank_le_src g, cohomologyLength_eq_hrank_add tz, dies n l, hrank_le_src z, cohomologyLength_eq_hrank_add tv, hrank_le_src v, cohomologyLength_shift₂, zero_add, ker n l]
    exact le_of_eq (by ring)
  · grw [← six 1 (by simp), Nat.cast_one, one_mul, ← rest n l, ← tsum_subtype]
    exact ENNReal.tsum_mono_subtype _ fun _ p => ne_of_gt p

end

theorem hl_cone_comp_le {L Z V Y W : (lines r).Large R} {f : Z ⟶ Y} {g : Y ⟶ W} {i : L ⟶ Z} {v : Z ⟶ V} (t : IsTri f g) (ti : IsTri i v) {c a} (le : BoxCohomologyVanishesAbove c 0 L)
    (ge : BoxCohomologyVanishesBelow c 1 V) (m : a ∈ box r c) :
    (∀ j < 0, (cone (i ≫ f)).hl a j ≤ W.hl a j) ∧ (cone (i ≫ f)).hl a 0 ≤ hrank g a 0 ∧ ∀ j ≥ 0, (cone (i ≫ f)).hl a j ≤ Y.hl a j := by
  obtain ⟨d, td⟩ := (tri_cone (i ≫ f)).rot
  have onto j (l : 0 ≤ j) : (cone (i ≫ f)).hl a j ≤ hrank (toCone (i ≫ f)) a j := by
    grw [cohomologyLength_eq_hrank_add td, hrank_le_tgt d, cohomologyLength_shift₂, le a m _ (by omega), add_zero]
  refine ⟨fun j l => ?_, ?_, fun j l => (onto j l).trans (hrank_le_src ..)⟩
  · grw [cohomologyLength_le_add (ext_comp rfl), cohomologyLength_congr₂ ti.coneIso, cohomologyLength_congr₂ t.coneIso, ge a m j (by omega), zero_add]
  · grw [onto 0 le_rfl, hrank_le_comp_add' t, hrank_le_comp_add' ti, ← Category.assoc, (tri_cone _).zero, hrank_le_tgt v, ge a m 0 one_pos]; simp

theorem tsum_three (f : ℤ → ℝ≥0∞) : ∑' j, f j = ∑' j : Iio (0 : ℤ), f j + f 0 + ∑' j : Ioi (0 : ℤ), f j := by
  rw [← tsum_singleton 0 f, tsum_subtype, tsum_subtype, tsum_subtype, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  exact tsum_congr fun j => by obtain l | rfl | l := lt_trichotomy j 0 <;> simp [*, le_of_lt, ne_of_lt, ne_of_gt]

variable (r b) in
theorem exists_rows : ∃ C : ℕ, ∀ {R : Type} [Ring R] [BigLength R] {A B T : (lines r).Mod R}, IsExt A B T → ∀ n ≤ b, ∀ j,
    |(A.obj.hl (fun _ => n) j).toReal - (B.obj.hl (fun _ => n) j).toReal| ≤ C * ‖T‖ := by
  choose C h using fun n : ℕ => (lines r).exists_tsum_cohomologyLength_le fun _ => n
  refine ⟨(Finset.Iic b).sup C, fun {R _ _ A B T} t n l j => ?_⟩
  have le j : (T.obj.hl (fun _ => n) j).toReal ≤ (Finset.Iic b).sup C * ‖T‖ := by
    have := T.norm_nonneg
    grw [← Finset.le_sup (Finset.mem_Iic.2 l), ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) T.2.ne) ((ENNReal.le_tsum j).trans (h n R T.obj))]; simp [FinPart.norm_def]
  have t := FinPart.isExt_iff.1 t
  have := ENNReal.toReal_le_add (Box.le₁ t (fun _ => n) j) (cohomologyLength_ne_top₂ T.2 _ _) (cohomologyLength_ne_top₂ B.2 _ _)
  have := ENNReal.toReal_le_add (Box.le₂ t (fun _ => n) j) (cohomologyLength_ne_top₂ A.2 _ _) (cohomologyLength_ne_top₂ T.2 _ _)
  exact abs_le.2 ⟨by linarith [le j], by linarith [le (j - 1)]⟩

variable [NeZero r] (s : Scale r) (z : 0 ≤ s.b₀) (l : s.b₁ ≤ b)
include z l

theorem exists_high : ∃ C : ℝ, ∀ {R : Type} [Ring R] [BigLength R] {Y M} {η : ℝ≥0}, Fills (R := R) Y M b η →
    ∀ {L : (lines r).Mod R} {V}, IsExt L.obj (((space r).U R).obj Y) V → BoxCohomologyVanishesAbove s.far 0 L.obj → BoxCohomologyVanishesBelow s.far 1 V →
      high (s.lines R) L ≤ C * η ∧ ∀ n : ℕ, n ≤ s.b₀ → ∀ j > 0, (L.obj.hl (fun _ => n) j).toReal ≤ C * η := by
  have := s.le_far; have := s.far_le; have := s.pos; have := s.le; have := s.one_le_C; have := s.cost_one_le_constant
  obtain ⟨⟨A, rows⟩, ⟨B, size⟩, U, top⟩ := And.intro (exists_rows r b) (And.intro (exists_esize_le r s.far) (exists_cohomologyLength_up_le r))
  obtain ⟨x, ex⟩ : ∃ x : ℕ, 6 * (b + 1 : ℝ≥0∞) ^ (r + 2) = x := ⟨6 * (b + 1) ^ (r + 2), by simp⟩
  let m := (Finset.Icc s.b₀ s.b₁).card * x
  let u := (exists_hrank_up_le r).choose * m
  let D := B * (box r s.far).card * 3 * u
  refine ⟨max (4 * s.C * D + 2 * (s.cost * (s.K * (s.K * m)))) (2 * A * D + U * (r + 1) * x), fun {R _ _ Y M η} h L V ⟨i', v', t'⟩ le' ge' => ?_⟩
  obtain ⟨K, Z, Q, W, k, c, y, w, tk, ty, fc, fw, pos⟩ := h.exists_roof_homologyLength_le (by omega)
  rw [ex] at fc fw pos
  have all {f : ℤ → ℝ≥0∞} (h : ∀ n ≤ b, f n ≤ x * η) : ∑ n ∈ .Icc s.b₀ s.b₁, f (n • (space r).h) ≤ m * η :=
    (Finset.sum_le_card_nsmul _ _ (x * η : ℝ≥0∞) fun n m => by
      rw [Finset.mem_Icc] at m
      lift n to ℕ using by omega
      exact (congrArg f (mul_one _)).trans_le (h n (by omega))).trans (by simp [m, mul_assoc])
  have part {X : (space r).Large R} {J : Set ℤ} (h : ∀ n ≤ b, ∑' j : J, X.hl n j ≤ x * η) {a} (o : a ∈ box r s.far) : ∑' j : J, (((space r).U R).obj X).hl a j ≤ u * η := by
    grw [tsum_U_le s X J (.inr rfl) o, Large.hsum, all (f := fun n => ∑' j : J, X.hl n j) h]; simp [u, mul_assoc]
  have zero {X X' : (space r).Large R} {g : X ⟶ X'} (h : IsFaint b (x * η) g) {a} (o : a ∈ box r s.far) : hrank (((space r).U R).map g) a 0 ≤ u * η := by
    grw [hrank_U_le s g (.inr rfl) o, all (f := (hrank g · 0)) fun n l => (h n l).2]; simp [u, mul_assoc]
  have small (T : (lines r).Mod R) (h : ∀ a ∈ box r s.far, ∑' j : Iio (0 : ℤ), T.obj.hl a j ≤ u * η ∧ T.obj.hl a 0 ≤ u * η ∧ ∑' j : Ioi (0 : ℤ), T.obj.hl a j ≤ u * η) :
      ‖T‖ ≤ D * η := by
    obtain ⟨_, _, p, q⟩ := Box.exists_bounds T.2 s.far
    refine ENNReal.toReal_le_coe_of_le_coe (b := D * η) ?_
    grw [size R _ _ _ p q, Finset.sum_le_card_nsmul _ _ _ fun a m => (tsum_three _).trans_le (add_le_add_three (h a m).1 (h a m).2.1 (h a m).2.2)]
    exact le_of_eq (by simp only [D, nsmul_eq_mul]; push_cast; ring)
  obtain ⟨T, _, i, _, t, le, ge⟩ := exists_trunc s.far 0 (((space r).U R).obj Z)
  have one {a} := hl_cone_comp_le (a := a) (tk.map ((space r).U R)) t le ge
  have two {a} := hl_cone_comp_le (a := a) (ty.map ((space r).U R)) t le ge
  let K' := (FinPart.map ((space r).U R)).obj K
  have f : isFin _ (cone (i ≫ ((space r).U R).map k)) := Box.isFin_of_le (c := s.far) K'.2 fun a m j => by
    obtain p | p := lt_or_ge j 0
    · refine ((one m).1 j p).trans ((cohomologyLength_underlying_eq_zero s (J := Iio 0) (Finset.sum_eq_zero fun n m => ENNReal.tsum_eq_zero.2 fun j => ?_) (.inr rfl) m p).trans_le zero_le)
      rw [Finset.mem_Icc] at m
      lift n to ℕ using by omega
      exact (congrArg (Q.hl · j) (mul_one _)).trans ((pos n (by omega)).1 _ j.2)
    exact (one m).2.2 j p
  let T' : (lines r).Mod R := ⟨T, (ext_cone (i ≫ ((space r).U R).map k)).esize_left_le_add.trans_lt (ENNReal.add_lt_top.2 ⟨by first | exact f | exact K'.2, by first | exact f | exact K'.2⟩)⟩
  have e : IsExt T' K' ⟨_, f⟩ := FinPart.isExt_iff.2 (ext_cone _)
  have first := small ⟨_, f⟩ fun a m => ⟨(ENNReal.tsum_le_tsum fun j => (one m).1 _ j.2).trans (part (fun n l => (fc n l).1) m), (one m).2.1.trans (zero fc m),
    (ENNReal.tsum_le_tsum fun j => (one m).2.2 _ (le_of_lt j.2)).trans (part (fun n l => (pos n l).2) m)⟩
  obtain ⟨g, eq⟩ := t'.lift (i ≫ ((space r).U R).map y) (le.perp ge' one_pos _)
  let C : (lines r).Mod R := ⟨cone g, (ext_cone g).esize_right_le_add.trans_lt (ENNReal.add_lt_top.2 ⟨by first | exact T'.2 | exact L.2, by first | exact T'.2 | exact L.2⟩)⟩
  have e' : IsExt T' L C := FinPart.isExt_iff.2 (ext_cone _)
  have low {a} (m : a ∈ box r s.far) {j} (p : j ≤ 0) : (cone g).hl a j ≤ (cone (i ≫ ((space r).U R).map y)).hl a j := by
    grw [Box.le₁ (ext_comp eq), cohomologyLength_congr₂ t'.coneIso, ge' a m _ (by omega), zero_add]
  have second := small C fun a m => ⟨(ENNReal.tsum_le_tsum fun j => (low m (le_of_lt j.2)).trans ((two m).1 _ j.2)).trans (part (fun n l => (fw n l).1) m),
    (low m le_rfl).trans ((two m).2.1.trans (zero fw m)),
    (ENNReal.tsum_eq_zero.2 fun j => Box.zero₃ (ext_cone g) (le' a m _ j.2) (le a m _ (j.2.out.trans (lt_add_one _)))).trans_le zero_le⟩
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) η.2), fun n o j p => le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) η.2)⟩
  · have p := Blur.Letters.abs_high_sub_le (s.lines R) e
    have q := Blur.Letters.abs_high_sub_le (s.lines R) e'
    have k := mass_hi_U s K
    grw [s.mass_lines_le, first] at p; grw [s.mass_lines_le, second] at q
    grw [ENNReal.toReal_le_coe_of_le_coe (a := K.obj.hsum s (Ioi 0)) (b := m * η) (all (f := fun n => ∑' j : Ioi (0 : ℤ), K.obj.hl n j) fun n l => (pos n l).2)] at k
    have := Blur.Letters.high_le (s.lines R) ((s.lines R).isExt (s.ε / 2) K')
    grw [Blur.Letters.high_eq_zero (A := (s.lines R).lo _ _) _ ((s.lines R).below_lo ..).mono, Blur.Letters.high_le_mass _ ((s.lines R).hi _ _)] at this
    push_cast at k ⊢; linarith [(abs_le.1 p).2, (abs_le.1 q).1]
  have a := rows e n (by omega) j
  have b := rows e' n (by omega) j
  grw [first] at a; grw [second] at b
  have : (K'.obj.hl (fun _ => n) j).toReal ≤ (U * ((r + 1) * (x * η)) : ℝ≥0) := ENNReal.toReal_le_coe_of_le_coe <| (top R _ n j _ (by simp [box])).trans <|
    mul_le_mul' le_rfl ((Finset.sum_le_card_nsmul (.range (r + 1)) _ (x * η : ℝ≥0∞) fun k m => (Hom.cohomologyLength_push₂ ..).trans_le <| (congrArg (K.obj.hl · j) (mul_one _)).trans_le <|
      (ENNReal.le_tsum (⟨j, p⟩ : Ioi (0 : ℤ))).trans (pos (n + k) (by rw [Finset.mem_range] at m; omega)).2).trans
        (show _ ≤ (((r + 1) * (x * η) : ℝ≥0) : ℝ≥0∞) by simp))
  push_cast at this ⊢; linarith [(abs_le.1 a).2, (abs_le.1 b).1]

theorem exists_core : ∃ C : ℝ≥0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
    {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {Y M} {η : ℝ≥0}, Standard s σ → Fills ((𝔸.toSpace.push R).obj Y) M b η →
      ∀ a : Descent.Low s σ Y, ∀ n : ℕ, n ≤ s.b₀ → ∀ j > 0, (σ.lo (2 / 5) a.A).obj.hl (n • 𝔸.h) j ≤ C * η := by
  have := s.one_le_C; have := Blur.Letters.one_le_κ
  obtain ⟨⟨A, rows⟩, C, h⟩ := And.intro (exists_rows r b) (exists_high s z l)
  refine ⟨(C + 5 * A * s.C * Blur.Letters.κ * C).toNNReal, fun {_ _ _ _ _ _ _ _ _ _ 𝔸 R _ _ σ Y _ η} st f a n o j p => ?_⟩
  obtain ⟨V, ⟨i, _, t⟩, le, ge⟩ := Blur.Letters.isTrunc a.toTame
  obtain ⟨k, -, m, m'⟩ := Blur.Letters.exists_compare st a t ge
  obtain ⟨u, v⟩ := h f (t.isExt.of_iso (.refl _) ((𝔸.toSpace.pushCompUnderlyingIso R).app Y).symm (.refl _)) le ge
  have o' : n ≤ b := by have := s.le_far; have := s.far_le; omega
  have x := rows (ext_cone k) n o' j
  have y := rows ((σ.isExt (2 / 5) a.A).map (FinPart.map (𝔸.U R))) n o' j
  grw [s.norm_le_mass_lines, m, u] at x; grw [s.norm_le_mass_lines, st.mass_U_le, m', u] at y
  refine (le_of_eq ?_).trans ((cohomologyLength_le_up ((𝔸.toSpace.push R).obj (σ.lo (2 / 5) a.A).obj) n j).trans
    ((ENNReal.toReal_le_toReal (cohomologyLength_ne_top₂ ((FinPart.map (𝔸.U R)).obj (σ.lo (2 / 5) a.A)).2 _ _) (by finiteness)).1 ?_))
  · rw [Hom.cohomologyLength_push₂, ← natCast_zsmul]; rfl
  grw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, ← Real.le_coe_toNNReal]
  linarith [(abs_le.1 x).2, (abs_le.1 y).2, v n o j p]

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
