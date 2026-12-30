import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.BlindEndIndependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors)
open Grand.GradedComplexes (Kills)
open Language.Thick (coh)
open Diagonal (termwise)
open Diagonal.PartialClassEmbedding (termMap)
open FormsAsCovers.Near (ThickOn)

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n n' N K c : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {h : Deg H'} {m η ε : ℝ}
  {U : Ultrafilter (X'.self.flat.Fn → X'.self.Fn)} {L : Levels f.lines H H'} {z : Sizes d d' (Fintype.card ι)} {M : SecMod R X' H'}

local notation "𝐀" => X'.self.all.rich H'

variable (L z M n n') in
abbrev SecMod.freeAt (s : ι → Bool) := (M.rows L.fits (Product.back L.fits (vertex (4 ^ n' / 2) s))).free L.fits (z.period n)

variable (L z M m ε n n') in
structure Joins (J : Power R U) (T : (X'.self.all.axes H').Mod J.S) (Q : (ι → Bool) → (X'.self.all.axes H').Mod J.S) : Prop where
  has : L.Has T
  rounded (s : ι → Bool) : L.IsRounded z n ((M.freeAt n n' L z s).map J.J) (2 * m) (ε * m) (Q s)
  near {t : (X'.self.all.axes H').Mod J.S → ℝ} {B : ℝ} : L.Holds J.S n n' t B →
    |(4 ^ n' / 2) ^ Fintype.card ι * t T - ∑ s : ι → Bool, (∏ i, bif s i then -1 else 1) * ((z.period n : ℕ) ^ Fintype.card ι * t (Q s))| ≤ B * (ε * m)

theorem Joins.sum {J : Power R U} {T Q t B} (j : Joins n n' m ε L z M J T Q) (bounds : L.Bounds J.S t B) (pos : 0 < B) (steady : L.IsSteady J.S t) :
    |(4 ^ n' / 2) ^ Fintype.card ι * t T - ∑ s : ι → Bool, (∏ i, bif s i then -1 else 1) * ((z.period n : ℕ) ^ Fintype.card ι * t (Q s))| ≤ B * (ε * m) := j.near (bounds.holds pos steady)

variable (L) in
theorem Levels.dom_ends (n) : Dom 𝐀 (L.wide n) ((4 ^ n : ℝ) • L.fits.ends) := .of_nef (PointedCone.smul_mem _ (by simp) L.fits.convex_ends)
  (Set.mem_of_eq_of_mem (by rw [wide, pol]; abel) (add_mem L.ample.nef (L.nef_up n)))

theorem abs_signs_le {x α β : ℝ} {u v : (ι → Bool) → ℝ} (p : |x - ∑ s, (∏ i, bif s i then -1 else 1) * u s| ≤ α) (q : ∀ s, |u s - v s| ≤ β) :
    |x - ∑ s, (∏ i, bif s i then -1 else 1) * v s| ≤ α + 2 ^ Fintype.card ι * β := by
  refine (abs_sub_le ..).trans (add_le_add p ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ β fun s _ => ?_).trans (by simp))
  rw [← mul_sub, abs_mul, abs_prod, prod_eq_one fun i _ => by cases s i <;> simp, one_mul]; exact q s

variable (r : IsRetraction X' U) (J : Power R U) {Q : (X'.self.wide.axes H').Mod J.S}

abbrev termForm (y : Form (X'.self.all.deg H')) : Form (X'.self.wide.deg H') := ⟨y.g, (termMap X' H').alg y.x, (termMap X' H').alg_mem _ _ y.mem, term_commute y.mem y.central⟩

theorem termForm_x (y : Form (X'.self.all.deg H')) : (termForm y).x = X'.self.wide.of y.g (byTerms X'.self (X'.self.fn (X'.self.all.value y.x))) := by
  rw [byTerms_self]; exact (congrArg _ (of_value y.mem).symm).trans (Map.alg_of _ (value_mem y.mem))

theorem SecMod.sharp_kill {y : Form (X'.self.all.deg H')} (k : ∀ a b, M.ground.act a b y.x = 0) (a b) : (M.sharp r J).act a b (termForm y).x = 0 := by
  obtain e | e := ne_or_eq (y.g + a) b
  · exact GrMod.act_of_ne _ (termForm y).mem e
  have := (M.groundIso r J).hom.comm a b y.x
  exact ((M.sharp r J).restrict_act _ _ (termMap X' H').alg_mem (eq_sub_of_add_eq e ▸ y.mem)).symm.trans ((Category.comp_id _).symm.trans
    (this.trans ((Category.id_comp _).trans ((congrArg J.J.map (k a b)).trans (J.J.map_zero ..)))))

theorem eventually_mul_le (A : ℝ) (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, A * θ ≤ ε := (((continuous_const_mul A).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds).eventually_le_const p

variable (L z M Q m η n') in
structure IsRoundedByWideComplex : Prop where
  old : L.IsOld
  near : IsNear (M.sharp r J) Q ((63 * (z.M : ℕ) : ℝ) • L.wide n') η (X'.self.wide.rich H')
  thick : ThickOn (X'.self.wide.cox H') L.h Q
  kill : ∀ y ∈ L.kill, Kills (termForm y) (𝟙 Q.obj) ∧ ∀ a b, M.ground.act a b y.x = 0
  len_le : ∀ a ∈ L.rows z n' 21, len (M.obj a) ≤ m
  thin ⦃g : Deg H'⦄ ⦃ε : ℝ⦄ : 0 ≤ g.1 → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a ∈ L.rows z n' 21, ∀ b, b - a = θ • g → isoError (M.act a b 1) ≤ ε

variable (z ε) in
def HasJoins (δ : ℝ) : Prop := ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H H'} {L : Levels f.lines H H'} {M : SecMod R X' H'} {U r J Q F m n n'}, L.Late z n → 1 / 2 ^ n ≤ δ → n + d' < n' →
  IsRoundedByWideComplex (U := U) n' m (δ * m) L z M r J Q → Restricts (R := J.S) (H := H') ⟨.id _, (f.moving X'.self univ).ring, (f.moving X'.self univ).mem_all⟩ F →
    ∃ G, Joins n n' m ε L z M J (F Q) G

set_option maxHeartbeats 800000 in
variable (z) in
theorem exists_joins (p : 0 < ε) : ∃ δ > 0, HasJoins ε z δ := by
  obtain ⟨γ, γ0, identity⟩ := exists_identity ι z (div_pos p four_pos)
  obtain ⟨C, second⟩ : ∃ C : ℝ, C = freeCostModuleDefectConstant d d' (Fintype.card ι) * (2 + 3 * 2 ^ (d + 1) * (d + 2) * 3) := ⟨_, rfl⟩
  obtain ⟨δ, δ0 : 0 < δ, one, two, four, five⟩ := (eventually_mem_nhdsWithin.and ((eventually_mul_le 1 one_pos).and ((eventually_mul_le 2 γ0).and ((eventually_mul_le C p).and
    (eventually_mul_le (2 ^ Fintype.card ι * z.gain * (2 * z.N * (3 + z.L * C))) (half_pos p)))))).exists
  refine ⟨δ, δ0, ?_⟩
  intro P P' R _ _ _ _ _ _ X X' f H H' L M U r J Q F m n n' l late lt j res
  have m0 := (len_nonneg _).trans (j.len_le 0 (Dom.zero (PointedCone.smul_mem _ (by simp) (L.nef_wide n'))))
  have e0 := mul_nonneg δ0.le m0
  have near := j.near.mono (fun _ (k : Dom _ ((21 * (z.M : ℕ) : ℝ) • L.wide n') _) => k.of_le (L.nef_wide n') (by simp; norm_num)) le_rfl
  have size {a} k : len ((M.sharp r J).obj a) ≤ m := (J.len_obj _).trans_le (j.len_le a k)
  have wide {x} (l : 3 * (δ * m) ≤ x) : L.IsWide z n' Q (2 * m) x := by
    obtain ⟨_, _, _, b⟩ := j.near.parts
    exact ⟨fun {a} k => by linear_combination near.row_le k + size k + Frame.irreg_nonneg Q a + m * one, fun {a} k => (b a k).2.2.trans (by linarith only [l, e0]),
      j.thick,
      fun y k => ⟨termForm y, rfl, termForm_x y, (j.kill y k).1⟩⟩
  have rows (s : ι → Bool) := (wide le_rfl).exists_row j.old l (near.mono (fun _ => id) (by linarith only [e0]))
    (Levels.dom_back (θ := vertex (4 ^ n' / 2) s) fun i => by unfold vertex; cases s i <;> simp <;> positivity) (fun _ k => (size k).trans (le_mul_of_one_le_left m0 one_le_two))
    (fun pos p => by
      filter_upwards [self_mem_nhdsWithin, j.thin pos p] with θ (z : 0 < θ) k a d b e using (M.by_one r J (e ▸ smul_nonneg z.le pos)).trans_le (k a d b e))
    fun {a b y} k e => by rw [by', e, ← termForm_x]; exact M.sharp_kill r J (j.kill y k).2 a b
  choose G rounded value using rows
  have error : z.error n (2 * m) (3 * 2 ^ (d + 1) * (d + 2) * (3 * (δ * m))) ≤ C * δ * m := by grw [Sizes.error, div_eq_mul_one_div, late, second]; exact le_of_eq (by ring)
  refine ⟨G, (wide le_rfl).has res fun y k => j.old.ring k _, fun s => ?_, fun {t B} holds => ?_⟩
  · obtain ⟨has, size, Z, u, v, k⟩ := (rounded s).of_iso (M.free_rows r J L.fits ..).some
    exact ⟨has, size, Z, u, v, fun c a b => (k c a b).imp_right fun k i => (k i).trans (by grw [error, four])⟩
  obtain ⟨σ, k⟩ := holds.exists_isTestExtension_of_admissible l (.inl rfl)
  have B0 := holds.pos
  refine (abs_signs_le (identity j.old l (by linarith only [late, two, δ0]) lt (wide (by linear_combination 2 * m * two + e0)) holds k res)
    fun s => (congrArg _ (mul_sub ..)).ge.trans (Levels.scale_le (value s k))).trans ?_
  have g0 : 0 ≤ z.gain := by unfold Sizes.gain; positivity
  grw [error]; linear_combination B * m * five

end FormsAsCovers.Summit.Far.Line
