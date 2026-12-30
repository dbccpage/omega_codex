import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Tilts.SequenceLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SurfaceHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPairing.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Main Joint
open Grand.Limit (Divisors IsConvex)

variable {G : Given} {C : Choices G} {P P₀ α ι I : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ n m : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X}
  {R : Seeded C.o ι C.𝓖 X X₀ turn fun p => (C.pr (w.σ p)).det} {H : (convex P).Convex} {L : Line.Levels R.along.lines (polarisationWithoutLines R H) H}

variable (L) in
theorem pol_sub (m) : L.pol m - L.h ∈ (X.self.all.rich H).nef := by
  rw [Line.Levels.pol, add_sub_cancel_left]; exact PointedCone.smul_mem _ (by positivity) (sum_mem fun e _ => R.along.lines.convex_pole e)

section
variable {U V Z : P → ℝ} {u : I → P → ℝ} {x : I → ℕ → X.self.Ring} {s : Finset I} (c : Lift.PointClass X.self.all U L.h u x s (n : ℝ)⁻¹)

abbrev recast (e : U = V) : Lift.PointClass X.self.all V L.h u x s (n : ℝ)⁻¹ := { c with cuts := e ▸ c.cuts, lies := fun k => e ▸ c.lies k }

theorem raise_le (m) : L.pol m - c.D.h ∈ (X.self.all.rich H).nef := c.eq.symm ▸ pol_sub L m

theorem isLevel [Finite I] {z : Line.Sizes d₀ d (Fintype.card ι)} (late : L.Late z m) (far : 3 * (n + 2) ≤ 16 * (z.M : ℕ)) {g} (eq : L.fits.mid L.h = g) :
    Subquotient₃.IsLevel (π := R.along.toLined) n g L.fits (c.frac '' s) (c.D.raise (L.pol m) (raise_le c m)) (z.period m) (12 * 2 ^ m) := by
  refine ⟨show L.fits.mid (L.pol m) = _ by simp [Line.Levels.pol, eq], late.long far, (Set.finite_range _).subset c.charts.le, fun _ k => ?_,
    fun _ _ nil => (c.cuts.raise (raise_le c m)).has.2 (c.lies fun i k => nil _ ⟨i, k, rfl⟩)⟩
  obtain ⟨i, rfl⟩ := c.charts.le k
  exact (c.small i).mono (smul_sub (n : ℝ)⁻¹ (L.pol m) L.h ▸ PointedCone.smul_mem _ (by positivity) (pol_sub L m))

theorem poles_eq (i) : (c.frac i).1.u.g.1 = (c.k : ℝ)⁻¹ • (-u i ⊔ 0) := (c.pencil i).poles.trans (funext fun _ => by simp [mul_max_of_nonneg])

theorem exists_poles {i} (h : ∃ ν > (0 : ℝ), Z - ν • (-u i ⊔ 0) ∈ R.map.base.cone) : ∃ ν > (0 : ℝ), Z - ν • (c.frac i).1.u.g.1 ∈ R.map.base.cone :=
  have pos : (0 : ℝ) < c.k := Nat.cast_pos.2 c.pos
  h.imp' (· * c.k) fun ν k => ⟨mul_pos k.1 pos, by rw [poles_eq, mul_smul, smul_inv_smul₀ pos.ne']; exact k.2⟩

variable [Fintype I]

def extras : Finset (Deg (polarisationWithoutLines R H)) := insert 0 (Finset.univ.image fun i => L.fits.mid (c.frac i).1.u.g)

theorem eventually_extras (mem : Z ∈ R.map.base.cone) (old : ∀ i, ∃ v, u i = v ∘ R.along.fst)
    (h : ∀ i, -u i ⊔ 0 ∈ R.map.base.cone ∧ ∃ ν > (0 : ℝ), Z - ν • (-u i ⊔ 0) ∈ R.map.base.cone) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ extras c, x.1 ∘ R.along.fst ∈ R.map.base.cone ∧ (4 ^ m : ℝ) • Z - x.1 ∘ R.along.fst ∈ R.map.base.cone := by
  let B := R.map.base.cone
  rw [Finset.eventually_all, extras, Finset.forall_mem_insert, Finset.forall_mem_image]
  refine ⟨.of_forall fun n => ⟨B.zero_mem, Set.mem_of_eq_of_mem (sub_zero _) (B.smul_mem (by positivity) mem)⟩, fun i _ => ?_⟩
  obtain ⟨⟨ν, ν0, less⟩, v, eq⟩ := And.intro (exists_poles c (h i).2) (old i)
  have inside : (c.frac i).1.u.g.1 ∈ B := poles_eq c i ▸ B.smul_mem (by positivity) (h i).1
  rw [show (L.fits.mid (c.frac i).1.u.g).1 ∘ R.along.fst = (c.frac i).1.u.g.1 from funext fun p => by
    change (c.frac i).1.u.g.1 (R.along.lines.zero (R.along.fst p)) = _
    rw [poles_eq, eq]; exact congrArg (fun q => (c.k : ℝ)⁻¹ * max (-v q) 0) (R.along.lines.fst_zero _)]
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by simp)).atTop_mul_const ν0).eventually_ge_atTop 1] with n l
  exact ⟨inside, by convert add_mem (B.smul_mem (show (0 : ℝ) ≤ 4 ^ n by positivity) less) (B.smul_mem (sub_nonneg.2 l) inside) using 1; module⟩

end

variable {A : C.chained.counted.Atlas} {small : C.target.square.full.source.Small} (S : R.Stands A small)

theorem map_root {E Q : Type} [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} (v : E →+ Q → ℝ) (φ : Ω) (k : ℕ) : v ((k : ℚ)⁻¹ • φ : Ω) = (k : ℝ)⁻¹ • v φ :=
  (map_ratCast_smul v ℚ ℝ (k : ℚ)⁻¹ φ.1).trans (by rw [Rat.cast_inv, Rat.cast_natCast])

theorem ord_root (φ : S.blank.Ω) (k : ℕ) : S.blank.ord ((k : ℚ)⁻¹ • φ : S.blank.Ω) = (k : ℝ)⁻¹ • S.blank.ord φ := map_root S.blank.ord φ k

set_option maxHeartbeats 800000 in
theorem isPulled {J U l} {N : I → Diagonal.Native X} {M : ∀ i, (N i).Limit} {W c} {o : ℕ} {E : Diagonal.Scales J R.map.base U l}
    {st : Subquotient₃.Stage J R.map.base U l M W fun i => (o : ℝ) • (E.E i).1 + (c : I → P → ℝ) i} {cell} (T : R.Thin cell) {t : ℚ} (pos : 0 < t) {f}
    {Y : Boxes.Cross (Wild.Base.surface S.upon.base ⊤) f} {q r : Lift.Frac (X.self.all.rich H)} {φ : S.blank.Ω} (pencil : q.IsPencil (S.blank.ord φ) (S.blank.x φ)) (same : q.1 = r.1)
    {ξ : Submonoid.center (Wild.Base.Fn S.upon.base)} (value : ∀ ψ ∈ [φ, 0], r.RepresentsFunction (S.blank.x ψ) → ξ = S.blank.χ ψ)
    (room : Boxes.Room st.β st.κ q.1.u.g ∧ ∃ k : ℕ, q.1.u.g.1 ≤ k • (S.link ⊤).pull Y.A) : Subquotient₃.IsPulled (π := R.along.toLined) st (T.flowed pos) (S.link ⊤) L.fits Y r ξ := by
  obtain ⟨_, r⟩ := r; obtain rfl : q.1 = _ := same
  obtain ⟨one, main, old⟩ := S.pulled pos T ⊤ L.fits pencil
  refine ⟨one, ?_, old, room⟩
  obtain rfl | is := pencil.other r
  · rw [value φ (by simp) pencil.is]; exact main
  have low : R.along.toProduct.low H (q.1.s r).x = 1 := (congrArg _ (is.2.2.2.trans ((congrArg (·.x) is.2.1).trans (ite_eq_left is.1)).symm)).trans one
  have unit : ξ.1 = 1 := congrArg Subtype.val ((value 0 (by simp) (S.blank.one.symm ▸ is)).trans (AddChar.map_zero_eq_one _))
  simp only [low, unit, map_one, one_mem, true_and, and_true]
  exact Diagonal.one_mem_secs_of_nonneg is.1

end FormsAsCovers.Summit.Far.Short
