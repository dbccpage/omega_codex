import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.CutoffWeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.BoxIntegralBound
import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.DivisorEquations

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open GaussianFoundations.Ideles (Place)

section
variable {Y : GaussianFoundations.Flow} {𝒯 : AddSubmonoid (Y → ℝ)} {ν : (Y → ℝ) → ℝ} {ψ g : Y → ℝ} {r s c : ℝ} (supply : IsDenseProfileMonoid 𝒯)
include supply

theorem exists_under (h : IsRadon ν) (a : Profile ψ) {ε : ℝ} (pos : 0 < ε) : ∃ᶠ δ in 𝓝 0, ∃ φ ∈ 𝒯, Period.Under δ φ ψ ∧ |ν ψ - ν φ| ≤ ε := by
  obtain ⟨C, l⟩ := h.exists_near a
  refine ((frequently_gt_nhds 0).and_eventually (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually_le_const pos)).mono fun δ ⟨p, small⟩ => ?_
  obtain ⟨φ, m, u⟩ := supply.exists_under a p
  exact ⟨φ, m, u, (l δ p φ (supply.1 m) u).trans small⟩

theorem radon_le (h : IsRadon ν) (a : Profile ψ) (pos : 0 ≤ c) (le : ∀ φ ∈ 𝒯, φ ≤ ψ → |ν φ| ≤ c * ∫ y, φ y) : |ν ψ| ≤ c * ∫ y, ψ y := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨_, φ, m, u, l⟩ := (exists_under supply h a p).exists
  grw [← integral_mono (supply.1 m).integrable a.integrable (u · |>.1), ← le φ m (u · |>.1)]
  linarith [abs_sub_abs_le_abs_sub (ν ψ) (ν φ)]

theorem radon_zero (h : IsRadon ν) (w : Window r s ψ) (le : ∀ ε > 0, ∃ δ > 0, ∀ x, ∀ φ ∈ 𝒯, Window δ x φ → Window r s φ → |ν φ| ≤ ε * ∫ y, φ y) : ν ψ = 0 := by
  refine eq_zero_of_le_mul (C := ∫ y, ψ y) (eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => ?_)
  obtain ⟨δ, pos, le⟩ := le ε p
  rw [mul_comm]
  refine w.1.induction (Q := fun ψ => Window r s ψ → |ν ψ| ≤ ε * ∫ y, ψ y) pos (fun φ ψ a b x y w => ?_)
    (fun x ψ v w => radon_le supply h w.1 p.le fun φ m l => le x φ m (v.mono (supply.1 m) l) (w.mono (supply.1 m) l)) w
  grw [h.add a b, abs_add_le, x (w.mono a (le_add_of_nonneg_right b.1)), y (w.mono b (le_add_of_nonneg_left a.1)), integral_add' a.integrable b.integrable, mul_add]

omit supply in
theorem integral_near (a : Profile ψ) (k : Continuous g) (le : ∀ y, ψ y ≠ 0 → |g y| ≤ c) : |∫ y, ψ y * g y| ≤ c * ∫ y, ψ y := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (a.integrable_mul k).abs (a.integrable.const_mul c) fun y => ?_)
  obtain z | z := eq_or_ne (ψ y) 0
  · simp [z]
  · dsimp only; grw [abs_mul, le y z, abs_of_nonneg (a.1 y), mul_comm]

theorem density_le (k : Continuous g) (pos : 0 ≤ c) (pr : 0 < r) {σ} (le : ∀ φ ∈ 𝒯, Window r (Y.pos σ) φ → |∫ y, φ y * g y| ≤ c * ∫ y, φ y) : |g σ| ≤ c := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨ψ, m, nonneg, sub, one⟩ := Close.lipschitzCompactSupport.exists_bump ((Y.continuous_pos.tendsto σ).eventually (Metric.ball_mem_nhds _ pr) |>.and
    ((k.tendsto σ).eventually (Metric.closedBall_mem_nhds _ p)))
  have w : Window r (Y.pos σ) ψ := ⟨⟨nonneg, Close.lipschitzCompactSupport.continuous m, m.2⟩, fun z => (sub (subset_tsupport _ z)).1⟩
  have a := radon_le supply (isRadon_integral k) w.1 pos fun φ m l => le φ m (w.mono (supply.1 m) l)
  have b := integral_near (g := (g · - g σ)) (c := ε) w.1 (by fun_prop) fun _ z => (sub (subset_tsupport _ z)).2
  simp only [mul_sub, integral_sub (w.1.integrable_mul k) (w.1.integrable.mul_const _), integral_mul_const, one] at a b
  exact abs_le.2 (by constructor <;> linarith [abs_le.1 a, abs_le.1 b])

end

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P ι : Type} [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {l : List ((P → Pair n) × ℂ)}
  {ρ : ℝ → ℝ} {s : ℝ} {slow U : P → ℝ} {ψ : Y → ℝ} {J : ι}

variable (N φ D l) in
def IsDensity (T : Sheaves P) (χ : T.Ob → ℝ) (M : T.Ob) (g : Y → ℝ) : Prop :=
  HasDensity .univ 𝒯 (1 / 16) (fun s J ψ => factorTestProduct N φ l (D.special (B.prime J)) s T χ (D.box T M J ψ)) g

variable [IsGauss (Fld n)] [Countable 𝒯] (tame : Cusp.IsTame N φ) (h : HasDegrees D slow) (factors : ∀ x ∈ l, IsFactor N D S x.1) (good : B.prime J ∉ S)
include tame h factors good

theorem cone_eq (cut : IsCutoff s ρ) (k : HasProfile D J U ψ) (w : Window (1 / 16) s ψ) (u : U ∈ (total P).Div) (pos : 0 ≤ U) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ M g⦄, T.IsTest (T.LiesOn (D.special (B.prime J))) a χ → IsThick D T M → IsDensity N D φ l T χ M g →
      weightTestProduct N φ l (D.special (B.prime J)) ρ T χ (T.cone U (T.cone (D.fibre J) M)) = ∫ y, ψ y * (ρ (Y.pos y) ^ l.length * g y) := by
  obtain ⟨loc, near⟩ := isNear (d := d) tame good cut factors h.supply
  filter_upwards [near, loc.bound, eventually_summands, eventually_theories_of_rich (h.approx k w.1 u pos), eventually_theories_of_rich (h.box_le J one_pos), eventually_theories_of_rich (h.light J),
    eventually_theories_of_rich (Space.eventually_div (Submodule.smul_mem _ (1 : ℝ) h.pencil.1)), eventually_theories_of_rich (D.isLipschitz h.supply (Set.countable_singleton J)),
    eventually_theories_of_rich (eventually_countable_forall.2 fun x : 𝒯 × 𝒯 => D.box_add h.supply J x.1.2 x.2.2),
    eventually_theories_of_rich (eventually_countable_forall.2 fun ψ : 𝒯 => liesOn_box (D.fibre_div J) (D.fibre_nonneg J) (D.band_mem_div ψ.2) (.self (D.band_mem_div ψ.2) (D.bandFunctionNonneg ψ.2)))]
    with T ⟨E, near⟩ ⟨_, bound⟩ ⟨b, sum⟩ approx le light div lip add on a χ M g test thick dens
  obtain ⟨⟨R, one, dom⟩, c, light⟩ := And.intro (T.exists_dom div) (light M)
  obtain ⟨ν, radon, eq⟩ := h.supply.exists_radon (t := fun ψ => weightTestProduct N φ l (D.special (B.prime J)) ρ T χ (D.box T M J ψ))
    (fun _ x _ y => add (⟨_, x⟩, ⟨_, y⟩) sum (bound test) (thick.slack J)) fun K k => (lip sum (bound test) M (fun J _ => thick.slack J) k).imp fun C l φ x ψ y m δ p u =>
      l J rfl rfl φ x ψ y ψ y (B.of_le J (h.supply.1 x) (h.supply.1 y) (u · |>.1)) (B.of_le J (h.supply.1 y) (h.supply.1 y) le_rfl)
        (((h.supply.1 x).support_le (u · |>.1)).trans m) m m δ p (u · |>.2)
  have cρ := cut.1.continuous; have cg := dens.1; have cp := Y.continuous_pos
  refine .trans (eq_of_forall_dist_le fun ε p => ?_) (sub_eq_zero.1 (radon_zero h.supply (radon.sub (isRadon_integral (by fun_prop))) w fun ε p => ?_))
  · obtain ⟨_, ⟨φ, m, u, x⟩, y⟩ := ((exists_under h.supply radon w.1 (half_pos p)).and_eventually (approx sum (bound test) thick _ (half_pos p))).exists
    exact abs_le.2 (by constructor <;> linarith [abs_le.1 x, abs_le.1 (y φ m u), eq φ m])
  obtain ⟨G, big⟩ := (isCompact_abs_pos_sub_le (1 / 16) s).exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt p (|E * a * b * growth (T.cost R) * c + G|)
  obtain ⟨e, pe, lt⟩ := exists_rat_btwn pη
  obtain ⟨δ, pδ, uniform⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall s 2).uniformContinuousOn_of_continuous (f := fun x => (ρ x, ρ x ^ l.length))
    (by fun_prop)) e pe
  refine ⟨min δ 1 / 4, by positivity, fun x₀ ψ m v w => ?_⟩
  obtain ⟨x, close⟩ := exists_rat_near x₀ (show 0 < min δ 1 / 4 by positivity)
  have key (y) (i : y ∈ tsupport ψ) : |ρ (Y.pos y) - ρ x| < e ∧ |ρ (Y.pos y) ^ l.length - ρ x ^ l.length| < e := by
    have u {r s} (w : Window r s ψ) := abs_le.1 (show |Y.pos y - s| ≤ r from closure_minimal (fun _ z => (w.near z).le) (isCompact_abs_pos_sub_le r s).isClosed i)
    refine max_lt_iff.1 (uniform (Y.pos y) ((abs_le (a := _ - s)).2 ?_) x ((abs_le (a := x - s)).2 ?_) ((abs_lt (a := Y.pos y - x)).2 ?_)) <;> constructor <;>
      linarith [u v, u w, abs_lt.1 close, min_le_left δ 1, min_le_right δ 1]
  obtain ⟨t, norm, same⟩ := near x e ⟨ψ, m⟩ pe w (fun y i => (key y i).1.le) test
  have first := le ψ m sum norm one dom light (thick.slack J)
  have second := integral_near (g := fun y => ρ (Y.pos y) ^ l.length * g y - ρ x ^ l.length * g y) (c := e * G) w.1 (by fun_prop) fun y z => by
    grw [← sub_mul, abs_mul, (key y (subset_tsupport _ z)).2, ← Real.norm_eq_abs, big y (w.near z).le]
  simp only [mul_sub] at second
  rw [integral_sub (w.1.integrable_mul (by fun_prop)) (w.1.integrable_mul (by fun_prop))] at second
  simp only [mul_left_comm _ (ρ x ^ _), integral_const_mul] at second
  have : 0 ≤ ∫ y, ψ y := integral_nonneg w.1.1
  grw [eq ψ m, same _ (((on ⟨ψ, m⟩).2 M).of_isBelow (D.meet h.supply J m)) (liesOn_cone (on ⟨ψ, m⟩).1 _), ← small, ← lt, ← le_abs_self (_ + G)]
  erw [dens.eq J trivial ψ m s w]
  exact abs_le.2 (by constructor <;> linarith [abs_le.1 first, abs_le.1 second])

theorem res_eq (cut : IsCutoff s ρ) (k : HasProfile D J U ψ) (w : Window (1 / 16) s ψ) (u : U ∈ (total P).Div) (pos : 0 ≤ U) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ M g⦄, T.IsTest (T.LiesOn (D.special (B.prime J))) a χ → IsThick D T M → IsDensity N D φ l T χ M g →
      T.res U (weightTestProduct N φ l (D.special (B.prime J)) ρ T χ) (T.cone (D.fibre J) M) = ∫ y, ψ y * (ρ (Y.pos y) ^ l.length * g y) := by
  filter_upwards [eventually_countable_forall.2 fun m : ℕ => cone_eq (d := d) tame h factors good cut (k.smul m.cast_nonneg) (w.mul continuous_const fun _ => m.cast_nonneg)
    (Submodule.smul_mem _ _ u) (smul_nonneg m.cast_nonneg pos), (isNear tame good cut factors h.supply).1.bound,
    eventually_theories_of_rich (liesOn_box (D.fibre_div J) (D.fibre_nonneg J) u (.self u pos))] with T eq ⟨_, bound⟩ ⟨e, on⟩ a χ M g test thick dens
  replace on := (on M).of_isBelow (h.below k w.1 pos)
  refine Boundary.Flat.act_todd e.1 fun m => ?_
  have tri (m : ℕ) := T.cone_add e (eff_smul e m.cast_nonneg) (T.cone (D.fibre J) M)
  simp only [show ∀ m : ℕ, U + (m : ℝ) • U = ((m + 1 : ℕ) : ℝ) • U from fun m => by module] at tri
  have all (m : ℕ) : T.LiesOn (D.special (B.prime J)) (T.cone ((m : ℝ) • U) (T.cone (D.fibre J) M)) :=
    m.rec ((thick_liesOn _).zero ((liesOn_cone (eff_smul e (Nat.cast_nonneg _)) _).mass_eq (by simp))) fun m => (thick_liesOn _).ext₂ (tri m) ((thick_liesOn _).twist _ on)
  have := (bound test).1 (tri m) ((thick_liesOn _).twist _ on) (all _) (all _)
  rw [eq _ test thick dens, eq _ test thick dens] at this
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, Nat.cast_succ] at this
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_neg]; linarith

end FormsAsCovers.Summit.Fibres
