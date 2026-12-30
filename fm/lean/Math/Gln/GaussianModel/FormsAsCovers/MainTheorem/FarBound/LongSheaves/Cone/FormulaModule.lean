import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.RayRowControl

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open Submodule (map_le_iff_le_comap comap_mono)
open Robustness.Ranks (koszulHomologyLength₃)
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open QuaternionForms (Gauge)
open Words (Pair length)
open scoped NNReal ENNReal Grand.GradedComplexes

variable {N A : Type} {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] {e η ν : ℝ≥0} {W W' : Pair N 𝒱} {y : Bool → Module.End 𝒱.R N} {a : Module.End 𝒱.R N}

abbrev part (s : ∀ b, Sends W W (y b)) : Pair N 𝒱 := ⟨W.hi.map (y true) ⊔ W.hi.map (y false), W.hi.map (y false) ⊔ W.lo,
  ne_top_of_le_ne_top W.finite ((length 𝒱).mono (sup_le (map_le_iff_le_comap.2 (s _).hi) (map_le_iff_le_comap.2 (s _).hi)) le_sup_right)⟩

theorem length_image {f : N →ₗ[𝒱.R] A} {U V} {Y Z} (a : Y ≤ Z) (b : V ≤ Submodule.comap f Z) : length 𝒱 (Submodule.map f U ⊔ Y) Z ≤ length 𝒱 U V :=
  (Gauge.sup_le_add ..).trans (by rw [Gauge.eq_zero _ a, add_zero, Gauge.map_left]; exact Gauge.anti_right _ b)

theorem keeps_map {Z : Submodule 𝒱.R N} {b} (c : Commute b a) (l : Z ≤ Z.comap a) : Z.map b ≤ (Z.map b).comap a := map_le_iff_le_comap.2 fun v m => ⟨_, l m, congr($c.eq v)⟩

theorem keeps_part (s : ∀ b, Sends W W (y b)) (k : Sends W W a) (c : ∀ b, Commute (y b) a) : Sends (part s) (part s) a :=
  have sup {U V : Submodule 𝒱.R N} (u : U ≤ U.comap a) (v : V ≤ V.comap a) : U ⊔ V ≤ (U ⊔ V).comap a := sup_le (u.trans (comap_mono le_sup_left)) (v.trans (comap_mono le_sup_right))
  ⟨sup (keeps_map (c _) k.hi) (keeps_map (c _) k.hi), sup (keeps_map (c _) k.hi) k.lo⟩

theorem Close.part (h : Close ν W W' .id) (s : ∀ b, Sends W W (y b)) (t : ∀ b, Sends W' W' (y b)) : Close (2 * ν) (part s) (part t) .id := by
  have mono b := Submodule.map_mono (f := y b) (show W.hi ≤ W'.hi from h.hi)
  have image b : length 𝒱 (W'.hi.map (y b)) (W.hi.map (y b) ⊔ W'.lo) ≤ length 𝒱 W'.hi (W.hi ⊔ W'.lo) := (Gauge.map_left ..).trans_le <|
    Gauge.anti_right _ (sup_le (map_le_iff_le_comap.1 le_sup_left) ((t b).lo.trans (comap_mono le_sup_right)))
  have sub b := map_le_iff_le_comap.2 (s b).hi; have le := h.le
  refine ⟨sends_id (sup_le_sup (mono _) (mono _)) (sup_le_sup (mono _) h.lo), ?_⟩
  simp only [Submodule.map_id, Submodule.comap_id] at le ⊢
  push_cast; rw [two_mul]
  refine add_le_add (le_trans ((length_via (W.hi.map (y false) ⊔ W'.lo)).trans ((add_comm ..).trans_le (add_le_add ?_ ?_))) le) (le_trans ?_ ((image true).trans (le_add_self.trans le)))
  · refine (Gauge.mono_left _ (inf_le_inf_right _ (inf_le_left.trans (sup_le (sub _) (sub _))))).trans ?_
    grw [inf_comm, sup_inf_assoc_of_le _ (sub _), Gauge.sup_sup, Gauge.self, zero_add, inf_comm]
  · grw [Gauge.mono_left _ inf_le_right, Gauge.sup_le_add, image, Gauge.eq_zero (X := W'.lo) (Y := _ ⊔ W'.lo) _ le_sup_right, add_zero]
  grw [Gauge.sup_le_add, Gauge.eq_zero (X := W'.hi.map (y false)) _ (le_sup_of_le_right le_sup_left), add_zero]
  exact Gauge.anti_right _ (sup_le_sup le_sup_left le_sup_right)

abbrev rowOf (s : Sends W W a) : Pair N 𝒱 := ⟨W.hi, W.lo.comap a, ne_top_of_le_ne_top W.finite ((length 𝒱).anti_right s.lo)⟩

theorem Close.rowOf (h : Close ν W W' .id) (s : Sends W W a) (t : Sends W' W' a) : Close ν (rowOf s) (rowOf t) .id :=
  ⟨sends_id h.hi (comap_mono h.lo), le_trans (add_le_add ((Gauge.map_left ..).ge.trans (Gauge.mono_left _ (map_le_iff_le_comap.2 (inf_le_inf_right _ s.hi))))
    (Gauge.anti_right _ (sup_le_sup_left t.lo _))) h.le⟩

theorem Close.trans {Q S : Pair A 𝒱} {f} (h : Close e W Q f) (k : Close η Q S .id) : Close (e + η) W S f := h.comp k

section
variable {D V K Φ 𝔽 : Type} [AddCommGroup D] [Fintype V] [OpField K] [OpField Φ] [OpField 𝔽] [Grand.Variety.Consts K Φ] {Λ : Degrees K Φ} {S : D → AddSubgroup 𝔽} {deg : V → D}
  {F : Λ.Frame fun v w => S (deg w - deg v)} (T : Late S deg F) {φ : Φ →+* Module.End 𝒱.R N} {v w : V} {ξ : Submonoid.center Φ}

theorem vector_orth {t} (v s x) (ne : t ≠ w) : T.vector φ t (φ (F.act v w s) x) = 0 :=
  AddMonoidHom.ext fun r => show (φ (F.act _ _ r) * φ (F.act _ _ s)) _ = 0 by rw [← φ.map_mul, F.orth _ _ _ _ ne, φ.map_zero]; rfl

theorem vector_ratio {s u} (e : ∀ v w t t', F.act v w (t * s * t') = ξ * F.act v w (t * u * t')) (x) :
    translate 𝒱 N 𝔽 u (T.vector φ v (φ ξ x)) = translate 𝒱 N 𝔽 s (T.vector φ v x) := AddMonoidHom.ext fun t => by
  specialize e v T.top t 1
  rw [mul_one, mul_one, ← Submonoid.mem_center_iff.1 ξ.2] at e
  rw [Late.vector_apply, Late.vector_apply, e, φ.map_mul]; rfl

theorem vector_mem (h : IsWord F φ W) (s : Sends W W (φ ξ)) {a b x} (m : T.vector φ v x ∈ (h.pair T a).hi ⊔ (h.pair T b).lo) :
    T.vector φ v (φ ξ x) ∈ (h.pair T a).hi ⊔ (h.pair T b).lo := by
  have e := IsWord.after_vector T (φ := φ) ξ v 1 x
  simp only [RingHom.map_one, Module.End.one_apply] at e
  exact e ▸ sup_le ((h.sends_after T ⟨ξ, s⟩ a).hi.trans (comap_mono le_sup_left)) ((h.sends_after T ⟨ξ, s⟩ b).lo.trans (comap_mono le_sup_right)) m

end

variable {P V K Φ : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {H : (Summit.convex P).Convex} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ Λ' : Degrees K Φ} {deg deg' : V → Deg H} {g : Deg H} {G : Λ'.Frame fun v w => sectionsOfDegree X H (deg' w - deg' v)} (σ : Ray n deg' g G) {φ : Φ →+* Module.End 𝒱.R N} {i j : ℤ}

theorem exists_between {M : Sheet A X H 𝒱} {b c D : Deg H} {pos : 0 ≤ D.1} {l : b.1 ≤ (c + D).1} (h : Close η (M.row b) (between M l) .id ∧ Close η ((relax M pos).row c) (between M l) .id) :
    ∃ B, Close η (M.row b) B .id ∧ Close η ((relax M pos).row c) B .id ∧ B.lo = ((relax M pos).row c).lo ∧ B.lo ≤ ((relax M pos).row c).hi := ⟨_, h.1, h.2, rfl, le_sup_right⟩

abbrev sheet (w : IsWord G φ W) : Sheet (X.self.Fn →+ N) X H 𝒱 where
  u := translate 𝒱 N _
  action := by constructor <;> intros <;> simp
  row := w.pair σ.toLate
  sends m := w.sends _ m

theorem vector_act {v w s} (m : s ∈ sectionsOfDegree X H (deg' w - deg' v)) (x) : σ.vector φ w (φ (G.act v w s) x) = translate 𝒱 N _ s (σ.vector φ v x) :=
  AddMonoidHom.ext fun t => show _ = φ (G.act v σ.top (t * s)) x by rw [← G.mul _ _ m, φ.map_mul]; rfl

include σ in
theorem one_sec (a : Deg H) : 1 ∈ sectionsOfDegree X H (a - a) := (sub_self a).symm ▸ σ.one

theorem close_sheet (w : IsWord G φ W) (l : |j| ≤ n) : Close 0 (rowOf (w.keeps (G.mem (v := σ.row j) (one_sec σ _)))) ((sheet σ w).row (j • g)) (σ.vector φ (σ.row j)) := by
  have s := σ.deg_row l ▸ w.sends_vector σ.toLate (σ.row j)
  have t : Sends (rowOf (w.keeps (G.mem (v := σ.row j) (one_sec σ _)))) ((sheet σ w).row (j • g)) (σ.vector φ (σ.row j)) :=
    ⟨s.hi, fun x m => by have := s.lo m; rwa [Submodule.mem_comap, vector_act σ (one_sec σ _), RingHom.map_one] at this⟩
  obtain ⟨i, split, -⟩ := σ.exists_section w ⟨l, rfl⟩
  have a := rank_comp_le_right i (σ.toRow w j (j • g)); have b := σ.len_eq w ⟨l, rfl⟩
  rw [split, show rank (σ.toRow w j (j • g)) = _ from rank_pairs s, rank_id] at a; rw [rank_pairs (w.keeps (G.mem (one_sec σ _)))] at b
  rw [close_iff t, isoError_eq, rank_pairs t, len_pair, NNReal.coe_zero]
  exact sub_nonpos.2 ((add_le_add (b.ge.trans a) a).trans (two_mul _).ge)

variable (G φ W' y) in
structure IsFormula : Prop where
  word : IsWord G φ W'
  sends (b : Bool) : Sends W' W' (y b)
  comm (b : Bool) {x : Φ} : x ∈ G.ring → Commute (y b) (φ x)

variable (big : IsFormula W' y G φ)

theorem IsFormula.isWord : IsWord G φ (part big.sends) where
  keeps m := keeps_part _ (big.word.keeps m) (big.comm · m)
  finite := by
    obtain ⟨Z, fin, null⟩ := big.word.finite
    refine ⟨Z.map (y true), ne_top_of_le_ne_top fin (le_trans (Gauge.mono _ (times_le.2 fun x m => map_le_iff_le_comap.2 (fun v k => ?_) |> (show Z.map (y true) ≤ Submodule.comap (φ x) _ from ·))
      (Submodule.map_bot _).le) (Gauge.map_le _ (f := y true) ..)), bot_unique ?_⟩
    · exact ⟨_, mem_times m k, congr($((big.comm true m).eq) v)⟩
    grw [Gauge.sup_le_add, Gauge.eq_zero (X := W'.hi.map (y false)) _ (le_sup_of_le_right le_sup_left), add_zero, Gauge.map_left]
    exact (Gauge.anti_right _ (sup_le (map_le_iff_le_comap.1 le_sup_left) ((big.sends _).lo.trans (comap_mono (le_sup_of_le_right le_sup_right))))).trans null.le

variable {P' ι : Type} [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d' n' L : ℕ} {X' : Summit.Model P' d'} {f : Product ι X X'} {H' : (Summit.convex P').Convex}
  {k : f.lines.Fits H H'} {h : Deg H'} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} (ρ : Ray n' deg (k.mid h) F) {o : ℤ}

variable (φ W W' y ν L o) in
structure IsUnder : Prop where
  big : IsFormula W' y G φ
  act : F.act = G.act
  comm (b : Bool) {v w s} : s ∈ sectionsOfDegree X H (deg w - deg v) → Commute (y b) (φ (F.act v w s))
  le : (k.mid h).1 ≤ g.1
  range : o.natAbs + L ≤ n ∧ L ≤ n'
  row : ∀ j ∈ Icc 1 (L : ℤ), ρ.row j = σ.row (o + j)
  word : IsWord F φ W
  lo : W.lo ≤ W.hi
  sends (b : Bool) : Sends W W (y b)
  close : Close ν W W' .id

namespace IsUnder
variable {σ ρ} (under : IsUnder ν W W' y σ φ L ρ o) {𝒰 : Set (Lift.Chart (X'.self.all.rich H'))} {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Φ} {M : Sheet A X H 𝒱}

theorem keeps {v w s} (m : s ∈ sectionsOfDegree X H (deg w - deg v)) : Sends (part under.sends) (part under.sends) (φ (F.act v w s)) :=
  keeps_part _ (under.word.keeps (F.mem m)) (under.comm · m)

abbrev rows (j : ℤ) : Pair N 𝒱 := rowOf (under.keeps (v := ρ.row j) (one_sec σ _))

theorem sends_rows {s} (m : s ∈ sectionsOfDegree X H (deg (ρ.row j) - deg (ρ.row i))) : Sends (under.rows i) (under.rows j) (φ (F.act (ρ.row i) (ρ.row j) s)) :=
  ⟨(under.keeps m).hi, fun x k => Set.mem_of_eq_of_mem (s := (part under.sends).lo) (show (φ _ * φ _) x = (φ _ * φ (F.act (ρ.row i) (ρ.row i) 1)) x by
    rw [← map_mul, ← map_mul, F.mul _ _ m, F.mul _ _ (one_sec σ _), one_mul, mul_one]) ((under.keeps m).lo k)⟩

include under in
theorem vector_act {v w s} (m : s ∈ sectionsOfDegree X H (deg w - deg v)) (x) : σ.vector φ w (φ (F.act v w s) x) = translate 𝒱 N _ s (σ.vector φ v x) :=
  AddMonoidHom.ext fun t => show φ (G.act w σ.top t) _ = φ (G.act v σ.top (t * s)) x by rw [← under.act, ← F.mul _ _ m, φ.map_mul]; rfl

theorem close_row (m : j ∈ Icc 1 (L : ℤ)) {b} (e : b = (o + j) • g) : Close (2 * ν) (under.rows j) ((sheet σ under.big.isWord).row b) (σ.vector φ (ρ.row j)) := by
  have := under.range
  simp only [rows, under.act, under.row j m, e]
  simpa using ((under.close.part under.sends under.big.sends).rowOf (under.act ▸ under.keeps (one_sec σ _)) _).comp (close_sheet σ under.big.isWord (j := o + j) (by grind))

local notation "𝐈" => Submodule.map (y false) (Pair.hi W)

set_option maxHeartbeats 800000 in
theorem formulaModule_koszulDefect_le_and_len_le (c : Codes ρ φ W 𝒰 ξ L e 𝐈 (W.hi.map (y true) ⊔ 𝐈) M) {𝔸 𝔹 : Axes (X.self.all.deg H) d} (small : 𝔸.h = k.mid h) (large : 𝔹.h = g) (same : coords 𝔹 = coords 𝔸)
    (mem : 2 ≤ j ∧ j + d + 2 ≤ L) : koszulHomologyLength₃ 𝔹 (sheet σ under.big.isWord).mod.ground ((o + j) • g) ≤ koszulHomologyLength₃ 𝔸 M.mod.ground (j • k.mid h) + rayRowConstant d * (4 * e + 2 * ν) ∧
      len ((sheet σ under.big.isWord).mod.obj ((o + j) • g)) ≤ len (M.mod.obj (j • k.mid h)) + (4 * e + 2 * ν) := by
  let R (i : ℤ) : Pair N 𝒱 := ⟨c.U, (under.rows i).lo.comap c.den ⊓ (M.row (i • k.mid h)).lo.comap (c.coord i.toNat), ne_top_of_le_ne_top c.finite ((length 𝒱).anti_right bot_le)⟩
  have mid (i : ℕ) : k.mid (i • h) = (i : ℤ) • k.mid h := by rw [map_nsmul, natCast_zsmul]
  have close i (m : i ∈ Icc 1 (L : ℤ)) {a} (eq : a = i • k.mid h) : Close (e + e) (R i) (M.row a) (c.coord i.toNat) ∧ Close (e + e) (R i) (under.rows i) c.den := by
    subst eq; lift i to ℕ using by grind
    replace m : i ∈ Icc 1 L := by grind
    have inside := c.inside i m; have onto := c.onto i m; have sound := c.sound i m; have complete := c.complete i m
    rw [mid] at inside onto sound complete
    exact ⟨⟨⟨inside, inf_le_right⟩, (add_le_add (complete.trans' (length_on fun _ a b => by exact ⟨b, a.2⟩)) onto).trans_eq (ENNReal.coe_add ..).symm⟩,
      ⟨map_le_iff_le_comap.1 (le_sup_right.trans c.le.1), inf_le_left⟩, (add_le_add (sound.trans' (length_on fun _ a b => by exact ⟨a.2, b⟩))
        ((Gauge.anti_right _ (sup_le_sup_left (under.keeps (one_sec σ _)).lo _)).trans c.fills)).trans_eq (ENNReal.coe_add ..).symm⟩
  have step i i' (a : i ∈ Icc 1 (L : ℤ)) (b : i' ∈ Icc 1 (L : ℤ)) (eq : i' - i = 1) {s} (m : s ∈ sectionsOfDegree X H (k.mid h)) : letI x := φ (F.act (ρ.row i) (ρ.row i') s)
      s ∈ sectionsOfDegree X H (deg (ρ.row i') - deg (ρ.row i)) ∧ Sends (R i) (R i') x ∧ c.den ∘ₗ x = x ∘ₗ c.den ∧ c.coord i'.toNat ∘ₗ x = M.u s ∘ₗ c.coord i.toNat := by
    replace m : s ∈ sectionsOfDegree X H (i' • k.mid h - i • k.mid h) := by rwa [← sub_smul, eq, one_smul]
    have := under.range.2
    have sec := ρ.act_mem (i := i) (j := i') ⟨by grind, rfl⟩ ⟨by grind, rfl⟩ m
    lift i to ℕ using by grind
    lift i' to ℕ using by grind
    obtain ⟨u, -, comm, coord⟩ := c.acts (i := i) (j := i') (s := s) (by grind) (by grind) (by rwa [mid, mid])
    exact ⟨sec, ⟨u, fun x k => ⟨Set.mem_of_eq_of_mem (s := (under.rows i').lo) congr($comm.eq x) ((under.sends_rows sec).lo k.1),
      Set.mem_of_eq_of_mem (s := (M.row _).lo) (coord x) ((M.sends m).lo k.2)⟩⟩, comm.eq, LinearMap.ext coord⟩
  have index {p} (m : p ∈ Icc (-1 : ℤ) (d + 2)) : j + p ∈ Icc 1 (L : ℤ) := by clear * - m mem; grind
  replace step p (m : p ∈ Icc (-1 : ℤ) (d + 1)) s := step (j + p) (j + (p + 1)) (s := s) (index (by clear * - m; grind)) (index (by clear * - m; grind)) (by ring)
  have sec i : (coords 𝔸 i).1 ∈ sectionsOfDegree X H (k.mid h) := small ▸ sub_zero 𝔸.h ▸ coords_mem (sub_zero _) i
  have next {s a b D} (m : s ∈ sectionsOfDegree X H D) (e : b - a = D) : s ∈ sectionsOfDegree X H (b - a) := e ▸ m
  let u (p q : ℤ) s := φ (F.act (ρ.row (j + p)) (ρ.row (j + q)) s)
  have x := defect_near (u := u) (v := fun _ _ => M.u) (Q := fun p => M.row (j • k.mid h + p • 𝔸.h)) _ (fun p m => (close _ (index m) (by rw [small, add_smul])).1) _ sec
    fun p m s k => ⟨(step p m s k).2.1, M.sends (next k (by rw [small]; module)), (step p m s k).2.2.2⟩
  have y := defect_near (u := u) (v := u) _ (fun p m => (close _ (index m) rfl).2) _ sec fun p m s k => ⟨(step p m s k).2.1, under.sends_rows (step p m s k).1, (step p m s k).2.2.1⟩
  have z := defect_near (u := u) (v := fun _ _ => (sheet σ under.big.isWord).u) (Q := fun p => (sheet σ under.big.isWord).row ((o + j) • g + p • 𝔹.h)) _
    (fun p m => under.close_row (index m) (by rw [large]; module)) _ sec fun p m s k => ⟨under.sends_rows (step p m s k).1,
      Sheet.sends _ (next (D := g) (Diagonal.sections_mono₂ under.le k) (by rw [large]; module)), LinearMap.ext (under.vector_act (step p m s k).1)⟩
  rw [← flaw_ground_eq_defect] at x; nth_rw 2 [← same] at z; rw [← flaw_ground_eq_defect] at z
  have here : j ∈ Icc 1 (L : ℤ) := by clear * - mem; grind
  have a := (close j here rfl).1.len_le; have b := (close j here rfl).2.len_le; have c := (under.close_row here rfl).len_le
  push_cast at x y z a b c
  exact ⟨by linarith only [le_of_abs_le x, neg_le_of_abs_le y, neg_le_of_abs_le z], by linarith only [le_of_abs_le a, neg_le_of_abs_le b, neg_le_of_abs_le c]⟩

variable [NeZero d']

set_option maxHeartbeats 600000 in
theorem codes_of (first : d' + 1 ∈ Icc 1 L) (vec : V → N →ₗ[𝒱.R] A) (act : ∀ ⦃v w s⦄, s ∈ sectionsOfDegree X H (deg w - deg v) → ∀ x, vec w (φ (F.act v w s) x) = M.u s (vec v x))
    (orth : ∀ {t w} (v s x), t ≠ w → vec t (φ (F.act v w s) x) = 0)
    (near : ∀ j ∈ Icc 1 L, ∃ B, Close e (under.rows j) B (vec (ρ.row j)) ∧ Close η (M.row (k.mid (j • h))) B .id ∧ B.lo = (M.row (k.mid (j • h))).lo ∧ B.lo ≤ (M.row (k.mid (j • h))).hi)
    (fracs : ∀ q : Lift.Frac _, q.1 ∈ 𝒰 → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ Sends W W (φ (ξ q)) ∧ (∀ b, Commute (y b) (φ (ξ q))) ∧
      ∀ v x, M.u (f.low H' q.1.u.x) (vec v (φ (ξ q) x)) = M.u (f.low H' (q.1.s q.2).x) (vec v x) ∧ ∀ c, vec v x ∈ (M.row c).hi → vec v (φ (ξ q) x) ∈ (M.row c).hi) :
    Nonempty (Codes ρ φ W 𝒰 ξ L (e + L * η) 𝐈 (W.hi.map (y true) ⊔ 𝐈) M) := by
  have : Nonempty (Pair A 𝒱) := ⟨M.row 0⟩
  choose! B close near same full using near
  have low j (m : j ∈ Icc 1 L) : 𝐈 ⊔ W.lo ≤ (B j).lo.comap (vec (ρ.row j)) := (under.keeps (one_sec σ _)).lo.trans (close j m).lo
  have down : W.lo ≤ (𝐈 ⊔ W.lo).comap (y true) := (under.sends _).lo.trans (comap_mono le_sup_right)
  have swap {a} (c : Commute (y true) a) x : y true (a x) = a (y true x) := LinearMap.congr_fun c.eq x
  obtain ⟨Z, fin, null⟩ := under.word.finite
  obtain ⟨T, eq⟩ : ∃ T, T = W.hi ⊓ (Icc 1 L).inf fun j : ℕ => (M.row (k.mid (j • h))).hi.comap (vec (ρ.row j) ∘ₗ y true) := ⟨_, rfl⟩
  have mem {x} : x ∈ T ↔ x ∈ W.hi ∧ ∀ j ∈ Icc 1 L, vec (ρ.row (j : ℕ)) (y true x) ∈ (M.row (k.mid (j • h))).hi := by rw [eq, Submodule.mem_inf, Submodule.mem_finsetInf]; rfl
  obtain ⟨U, meet⟩ : ∃ U, U = times φ F.ring Z ⊓ T := ⟨_, rfl⟩
  have sub : U ≤ T := meet.trans_le inf_le_right
  replace null : length 𝒱 T (U ⊔ W.lo) = 0 := by
    rw [meet, sup_comm, ← sup_inf_assoc_of_le _ (show W.lo ≤ T from fun x k => mem.2 ⟨under.lo k, fun j m => full j m (@low j m (y true x) (down k))⟩), Gauge.inf_self, sup_comm]
    exact nonpos_iff_eq_zero.1 ((Gauge.mono _ (eq.trans_le inf_le_left) (sup_le_sup_right (le_times F.ring.one_mem) _)).trans null.le)
  have most : length 𝒱 W.hi (U ⊔ W.lo) ≤ ↑(L * η) := by
    refine (Gauge.triangle _ _ T _).trans ?_
    rw [null, add_zero, eq, Gauge.self_inf]
    refine (Gauge.finsetInf_le ..).trans ((sum_le_card_nsmul _ _ (η : ℝ≥0∞) fun j m => ?_).trans_eq (by simp))
    rw [← Gauge.map_left]
    exact le_trans (Gauge.mono _ ((Submodule.map_comp ..).trans_le (map_le_iff_le_comap.2 (le_sup_left.trans (close j m).hi))) (sup_le (Submodule.map_id _).le (full j m)))
      (le_add_self.trans (near j m).le)
  have fills : length 𝒱 (W.hi.map (y true) ⊔ 𝐈) (U.map (y true) ⊔ (𝐈 ⊔ W.lo)) ≤ ↑(L * η) := (length_image (le_sup_of_le_right le_sup_left)
    (sup_le (map_le_iff_le_comap.1 le_sup_left) (down.trans (comap_mono le_sup_right)))).trans most
  clear eq
  refine ⟨U, y true, fun j => vec (ρ.row j) ∘ₗ y true, ne_top_of_le_ne_top fin (Gauge.mono_left _ (meet.trans_le inf_le_left)),
    ⟨sup_le le_sup_right (le_sup_of_le_left (Submodule.map_mono fun _ k => (mem.1 (sub k)).1)), sup_le (map_le_iff_le_comap.2 (under.sends _).hi) (map_le_iff_le_comap.2 (under.sends _).hi)⟩,
    fun j m _ k => (mem.1 (sub k)).2 j m, fun {i j s} a b m => ?_, fun {q} m => ?_, fills.trans (ENNReal.coe_le_coe.2 le_add_self), fun j m => ?_, fun j m => ?_, fun j m => ?_⟩
  · have at' {j} (m : j ∈ Icc 1 L) := Ray.isAt (k := k) (h := h) ((mem_Icc.1 m).2.trans under.range.2)
    have sec := ρ.act_mem (at' a) (at' b) m
    have keeps := (under.word.keeps (F.mem sec)).hi
    refine ⟨fun x k => meet.ge (Submodule.mem_inf.2 ⟨times_le.1 (times_times fun _ a _ b => F.ring.mul_mem a b) _ (F.mem sec) x (meet.le k).1,
      mem.2 ⟨keeps (mem.1 (sub k)).1, fun t c => ?_⟩⟩), keeps_map (under.comm _ sec) keeps, under.comm _ sec, fun x => (congrArg (vec _) (swap (under.comm _ sec) x)).trans (act sec _)⟩
    rw [swap (under.comm _ sec)]
    obtain same | ne := eq_or_ne (ρ.row t) (ρ.row j)
    · rw [← ρ.deg_eq (at' c), same, ρ.deg_eq (at' b), act sec]; exact (M.sends m).hi ((mem.1 (sub k)).2 i a)
    rw [orth _ _ _ ne]; exact zero_mem _
  · obtain ⟨central, sends, comm, ratio⟩ := fracs q m
    refine ⟨central, sends, keeps_map (comm _) sends.hi, nonpos_iff_eq_zero.1 (le_trans (Gauge.mono _ ?_ ?_)
      ((Gauge.map_le _ (f := (y true).prod (M.u (f.low H' q.1.u.x) ∘ₗ vec (ρ.row (d' + 1 : ℕ)) ∘ₗ y true)) T (U ⊔ W.lo)).trans null.le))⟩
    · rintro _ ⟨x, k, rfl⟩
      refine ⟨φ (ξ q) x, mem.2 ⟨sends.hi (mem.1 (sub k)).1, fun j i => ?_⟩, Prod.ext (swap (comm _) x) ((congrArg (M.u _ <| vec _ ·) (swap (comm _) x)).trans (ratio ..).1)⟩
      rw [swap (comm _)]; exact (ratio ..).2 _ ((mem.1 (sub k)).2 j i)
    rw [Submodule.map_sup]
    refine sup_le_sup_left ?_ _
    rintro _ ⟨x, i, rfl⟩
    exact ⟨(under.sends _).lo i, (M.sends (low_mem k (a := (d' + 1) • h) (b := (d' + 1) • h + q.1.u.g) (by simpa using q.1.u.mem))).lo ((same _ first).le (@low _ first (y true x) (down i)))⟩
  · rw [ENNReal.coe_add, ← same j m]
    exact (Gauge.mono_left _ (near j m).hi).trans ((Gauge.triangle ..).trans (add_le_add (le_add_self.trans (close j m).le) ((length_image le_sup_right
      (sup_le (map_le_iff_le_comap.1 (le_sup_of_le_left (Submodule.map_comp ..).ge)) ((low j m).trans (comap_mono le_sup_right)))).trans fills)))
  · rw [← same j m]; exact (Gauge.eq_zero _ (inf_le_right.trans (comap_mono (f := y true) (close j m).lo))).trans_le bot_le
  rw [← same j m]
  refine le_trans ((Gauge.map_left _ (y true) _ (under.rows j).lo).ge.trans (Gauge.mono_left _ ?_)) ((le_self_add.trans (close j m).le).trans (ENNReal.coe_le_coe.2 le_self_add))
  rintro _ ⟨x, k, rfl⟩
  exact ⟨Submodule.mem_sup_left ⟨x, (mem.1 (sub k.1)).1, rfl⟩, k.2⟩

theorem codes (under : IsUnder ν W W' y σ φ L ρ 0) {𝔹 : Axes (X.self.all.deg H) d} {D : Deg H} {l : ℕ} (large : 𝔹.h = g) (zero : ∀ i, (coords 𝔹 i).1 ∈ sectionsOfDegree X H (𝔹.h - D))
    (pos : 0 ≤ (l • D).1) (gap : ∀ j ∈ Icc 1 L, (j • g - k.mid (j • h)).1 ∈ Set.Icc 0 (l • D).1) (acts : Ray.Acts f F φ W 𝒰 ξ) (first : d' + 1 ∈ Icc 1 L)
    (fracs : ∀ q : Lift.Frac _, q.1 ∈ 𝒰 → (∀ c, Commute (f.low H' q.1.u.x) c ∧ Commute (f.low H' (q.1.s q.2).x) c) ∧ Sends W' W' (φ (ξ q)) ∧ ∀ b, Commute (y b) (φ (ξ q)))
    (fair : ∀ j : ℤ, j.natAbs ≤ L + l + d → koszulHomologyLength₃ 𝔹 (sheet σ under.big.isWord).mod.ground (j • g) ≤ η) :
    Nonempty (Codes ρ φ W 𝒰 ξ L (2 * ν + spread d l * η + L * (spread d l * η)) 𝐈 (W.hi.map (y true) ⊔ 𝐈) (relax (sheet σ under.big.isWord) pos)) := by
  refine under.codes_of first (σ.vector φ) (fun _ _ _ => under.vector_act) (by rw [under.act]; exact vector_orth _) (fun j m => ?_) fun q m => ?_
  · obtain ⟨B, a, b⟩ := exists_between <| close_relax (η := η) (sheet σ under.big.isWord) zero pos (gap j m) fun i le =>
      le_of_eq_of_le (congrArg _ (by rw [large, add_smul, natCast_zsmul])) (fair (j + i) (by rw [mem_Icc] at m; omega))
    exact ⟨B, (under.close_row (j := j) (b := j • g) (by clear * - m; grind) (by rw [zero_add, natCast_zsmul])).trans a, b⟩
  obtain ⟨central, sends, comm⟩ := fracs q m
  exact ⟨central, acts.sends m, comm, fun v x => ⟨vector_ratio _ (under.act ▸ acts.ratio m) x, fun _ => vector_mem σ.toLate under.big.isWord (keeps_part _ sends comm)⟩⟩

end IsUnder

end FormsAsCovers.Summit.Far.Wide
