import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FrameChange
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Halves
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.Main

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit Grand.𝔸 Set Filter Topology MeasureTheory
open Bars (bumpMass)
open scoped Matrix
variable {n : ℕ} {P : Type} {c d e : P → Chain n} {s τ : P → ℝ} {w : ℝ}

variable (c d s) in
def Narrow : Prop := ∀ K, IsCompact K → ∃ r > 0, ∀ φ : Test (Fin n) ℝ, (∀ x, φ x ≠ 0 → x ∈ K ∧ ‖real x‖ ≤ r) → φ 0 = 0 →
  Small c fun p => (d p).upto (s p) φ

theorem Narrow.move (h : Narrow c d s) (k : ℝ) (g : GL (Fin n) 𝔸)
    (eq : ∀ p (φ : Test (Fin n) ℝ), φ 0 = 0 → (e p).upto (s p) φ = k * (d p).upto (s p) (g • φ)) : Narrow c e s := fun K compact => by
  obtain ⟨r, hr, h⟩ := h _ (compact.image (f := (g.1 *ᵥ ·)) (by fun_prop))
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hr ‖realMap g.1‖
  refine ⟨δ, hδ, fun φ m z => ((h (g • φ) (fun x ne => ?_) (by simpa)).smul k).congr fun p => (eq p φ z).symm⟩
  rw [← Tube.mulVec_inv g x]
  exact ⟨mem_image_of_mem _ (m _ ne).1, by rw [real_mulVec]; exact ((realMap g.1).le_opNorm_of_le (m _ ne).2).trans lt.le⟩

theorem exists_upto_le {φ : Test (Fin n) ℝ} (pos : ∀ x, 0 ≤ φ x) :
    ∃ C > 0, ∀ {c : Chain n} {a b x}, 0 ≤ x → bumpMass c b ≤ bumpMass c a + x → c.upto b φ ≤ c.upto a φ + C * x :=
  (Bars.exists_lipschitz φ).imp fun C ⟨p, h⟩ => ⟨p, fun {c a b x} q l => by
    obtain k | k := le_total b a
    · exact le_add_of_le_of_nonneg (Half.upto_mono pos k) (by positivity)
    have := le_of_abs_le (h c a b)
    rw [abs_of_nonneg (sub_nonneg.2 (Bars.bumpMass_mono c k))] at this; nlinarith⟩

variable (n) in
theorem exists_overlap_le {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : ∃ B > 0, ∃ C ≥ 0, ∀ {c : Chain n} {V t t'}, Half.IsLargeOrder c → Half.IsLargeOrder c.mirror →
    Good.Lasts c B V → t ≤ stopTime c r → t' ≤ stopTime c.mirror r' → bumpMass c (radiusAt c t) - bumpMass c (-radiusAt c.mirror t') ≤ C * V := by
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (lt_min hr hr') (n + 1 : ℝ)
  obtain ⟨m, big⟩ := pow_unbounded_of_one_lt ((δ ^ n)⁻¹ / δ ^ n) one_lt_two
  obtain ⟨C, p, mass⟩ := Half.exists_before_sub_before hr (Bars.standardBump n)
  refine ⟨_, pow_pos hδ n, C * m, by positivity, fun {c V t t'} g g' h l l' => ?_⟩
  have := h.nonneg
  have key : Ioi (-radiusAt c.mirror t') ×ˢ Iio (radiusAt c t) ⊆ {x | bumpMass c x.2 - bumpMass c x.1 ≤ C * m * V} := fun (a, b) ⟨x, y⟩ => by
    obtain k | k := le_total b a
    · exact (sub_nonpos.2 (Bars.bumpMass_mono c k)).trans (by positivity)
    obtain ⟨A, x⟩ := (Half.lt_radiusAt hr' g' l').1 (neg_lt.1 x)
    obtain ⟨B, y⟩ := (Half.lt_radiusAt hr g l).1 y
    have time := h.time_sub hδ ((div_lt_iff₀ (by positivity)).1 big) B A
      (Good.sparse_of_lt (N := .int 1) h.sharp B hr (y.trans_le l) (by simpa using (le_min_iff.1 small.le).1))
      (Good.sparse_of_lt (N := .int 1) h.sharp' A hr' (x.trans_le l') (by simpa using (le_min_iff.1 small.le).2)) k
    have := le_of_abs_le (mass g ((c.timed 1).mono.monotoneOn (B.mono k) B k) (y.trans_le l))
    have e {s} (A : c.Atomic s) (φ) : c.before 1 (c.time 1 s) φ = c.upto s φ := by rw [Chain.before_eq_upto (c := c) (M := 1) (h := ⟨s, A, rfl⟩), A.radius_time (M := 1)]
    rw [e B, e (B.mono k), h.sharp] at this
    exact this.trans (by nlinarith)
  have cont := Bars.continuous_bumpMass c
  exact closure_minimal key (isClosed_le (by fun_prop) continuous_const) (a := (-radiusAt c.mirror t', radiusAt c t)) (by simp [closure_prod_eq])

variable [Divisors P] (U : HasUnits d) (small : ∀ {u}, Tiny d u → Small c u)

include U small in
theorem narrow_cut (hw : 0 < w) : Narrow c d fun p => cutRadius (d p) w := fun K compact => by
  obtain ⟨r, hr, narrow⟩ := Good.exists_narrow U hw
  obtain ⟨D, ne, den⟩ := (divisible_ne_zero.and (eventually_subset_lattice (compact.image continuous_finite))).exists
  have : NeZero D := ⟨ne⟩
  exact ⟨r / D, by positivity, fun φ m z => small (by simpa [z, half] using narrow D φ fun x ne => ⟨(m x ne).2, den _ ⟨x, (m x ne).1, rfl⟩⟩)⟩

include U small in
theorem Narrow.eventually_reparam_le_cutRadius_add (h : Narrow c d s) :
    ∀ᶠ w in 𝓝[>] 0, ∃ Z ≥ 0, Small c Z ∧ ∀ p, bumpMass (d p) (s p) ≤ bumpMass (d p) (cutRadius (d p) w) + Z p := by
  obtain ⟨r, hr, h⟩ := h _ (Chain.isCompact_box 1 6⁻¹)
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hr one_pos))] with w ⟨hw, lt⟩
  obtain ⟨Q, sub, compactQ, out, O, near, compactO, C, Z, tiny, dirty⟩ := exists_dirty_compact U hw
  obtain ⟨ψ, one, unit, -, inside⟩ := Test.exists_plateau compactQ ((isOpen_ne (x := 0)).inter
    (((isOpen_Iio (a := min r 1)).preimage continuous_real.norm).inter ((isOpen_lattice (q := 6⁻¹) (by simp)).preimage continuous_finite)))
    fun x m => ⟨ne_of_mem_of_not_mem m out, lt_of_le_of_lt (sub m).1 (by linarith), (sub m).2⟩
  have z : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun m => (inside m).1 rfl
  have early := h ψ (fun x ne => have m := (inside (subset_tsupport ψ ne)).2; have l := le_min_iff.1 (le_of_lt m.1); ⟨⟨l.2, m.2⟩, l.1⟩) z
  obtain ⟨θ, hill⟩ := Bars.exists_isPositiveDefiniteBump near
  obtain ⟨A, hA, compare⟩ := Bars.exists_le_integral hill.nonneg (hill.zero ▸ one_pos)
  refine ⟨_, abs_nonneg _, (((early.smul |C|).add (small tiny)).smul A⁻¹).abs, fun p => ?_⟩
  obtain l | l := le_total (s p) (cutRadius (d p) w)
  · exact le_add_of_le_of_nonneg (Bars.bumpMass_mono _ l) (abs_nonneg _)
  have i := (d p).fwd.integrates (cutRadius (d p) w) (s p)
  have last : _ ≤ (d p).upto (s p) ψ := (Bars.real_le_integral i (unit · |>.1) fun x m => (one x m).ge).trans (by
    rw [← (d p).upto_sub l]; exact sub_le_self _ (half_nonneg _ (unit · |>.1) z))
  refine sub_le_iff_le_add'.1 (((le_inv_mul_iff₀ (b := |C| * (d p).upto (s p) ψ + Z p) hA).2 ?_).trans (le_abs_self _))
  grw [compare _ l, Bars.integral_le_real i compactO hill.le_one fun _ => hill.mem, dirty, ← last, ← le_abs_self]

variable [HasField n]

variable (c τ) in
def Dwells : Prop := ∀ w > 0, ∀ w' > 0, ∀ φ : Test (Fin n) ℝ, (∀ x, 0 ≤ φ x) →
  ∃ (C : ℝ) (Z : P → ℝ), Small c Z ∧ halves c w φ ≤ earlyHalf c w' φ + C • τ + Z

theorem dwells_of_lasts (units : HasUnits c) (g : GL (Fin n) 𝔸) (small : ∀ {u}, Tiny (fun p => (g • c p).mirror) u → Small c u)
    (lasts : ∀ B > 0, ∃ K, ∀ p, Good.Lasts (g • c p) B (K * τ p)) : Dwells c τ := by
  intro w hw w' hw' φ pos
  have U := units.moved g
  have U' : HasUnits fun p => (g • c p).mirror := by simpa [Chain.fieldMirror] using (hasUnits_fmirror U).moved (twist n)⁻¹
  obtain ⟨v, ⟨Z, z, sZ, first⟩, hv⟩ := ((((narrow_cut units small_of_tiny hw).move (e := fun p => g • c p) 1 g⁻¹
    fun p φ z => by rw [Bars.upto_smul _ _ z, one_mul]).eventually_reparam_le_cutRadius_add U fun t => small_of_tiny (by simpa [Tiny, fibre] using t)).and self_mem_nhdsWithin).exists
  obtain ⟨v', ⟨Z', z', sZ', second⟩, hv'⟩ := ((((narrow_cut (hasUnits_fmirror units) small_of_tiny_fmirror hw').move (e := fun p => (g • c p).mirror)
    (absDet g⁻¹) ((twist n)⁻¹ * (dualGL g)⁻¹) fun p φ z => by
      rw [Bars.upto_smul_mirror _ _ z, Half.upto_fmirror, smul_smul, mul_inv_cancel_left]).eventually_reparam_le_cutRadius_add U' small).and self_mem_nhdsWithin).exists
  obtain ⟨r, hr, le⟩ := (isCut (Half.dim_ne_zero c) hv).le_stop
  obtain ⟨r', hr', le'⟩ := (isCut (Half.dim_ne_zero c) hv').le_stop
  obtain ⟨B, hB, C, hC, middle⟩ := exists_overlap_le n hr hr'
  obtain ⟨K, lasts⟩ := lasts B hB
  obtain ⟨M, hM, mirror⟩ := exists_upto_le (Bars.isPositiveDefiniteBump_box_one (n := n)).definite
  obtain ⟨A, -, mass⟩ := exists_upto_le (φ := g • φ) fun _ => pos _
  refine ⟨A * (C * K), _, (sZ.add (sZ'.smul M)).smul A, fun p => ?_⟩
  have x := mirror (z' p) (second p)
  have e (s) := Bars.reparam_mirror_neg (g • c p).mirror s
  simp only [Chain.mirror_mirror] at e
  have := mass (c := g • c p) (a := -cutRadius (c p).fieldMirror w') (b := cutRadius (c p) w)
    (add_nonneg (mul_nonneg hC (lasts p).nonneg) (add_nonneg (z p) (mul_nonneg hM.le (z' p)))) <| by
    have : bumpMass _ (cutRadius _ v) - bumpMass _ (-cutRadius _ v') ≤ _ := middle (Half.isGauged U p) (Half.isGauged U' p) (lasts p) (le _) (le' _)
    linarith [first p, e (cutRadius (c p).fieldMirror w'), e (cutRadius (g • c p).mirror v')]
  change (c p).upto _ φ ≤ (c p).upto _ φ + A * (C * K) * τ p + A * (Z p + M * Z' p)
  simp only [Tube.upto_smul, inv_smul_smul] at this; linarith

theorem dwells [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] {γ : P → ℝ → ℝ} (units : HasUnits c) (fixed : ∀ p, (c p).IsFixed)
    (trop : ∀ p, Tube.Tropical (c p) (γ p)) (sharp : ∀ p, (c p).z = 0 ∧ (c p).mirror.z = 0) (pos : 0 ≤ τ)
    (graphs : ∀ B, ∃ K ≥ 0, ∀ p σ, |σ| ≤ B → γ p σ ≤ K * τ p) : Dwells c τ :=
  dwells_of_lasts units _ (fun (⟨N, z, C, le⟩ : Tiny (fun p => (Tube.view (c p) 1).mirror) _) => ((Small.legs z).smul C).of_le fun p => (le p).trans <| by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    refine mul_le_mul (le_abs_self C) (le_trans ?_ (le_abs_self _)) (fibre_nonneg ..) (abs_nonneg C)
    simpa [fibre, legs, Tube.view_mirror_z, Tube.view_mirror_zParameter, sharp p] using fibre_nonneg (c p) N)
    fun B hB => (graphs (-Real.log B)).imp fun K ⟨q, le⟩ p => ⟨by simp [sharp p], Tube.view_mirror_z.trans (by simp [sharp p]), mul_nonneg q (pos p),
      fun s k => (Good.duration_le (fixed p) (trop p) s).trans (le p _ (by
        rw [abs_neg, abs_le, neg_neg, ← Real.log_inv]; exact ⟨Real.log_le_log hB k.1, Real.log_le_log (hB.trans_le k.1) k.2⟩))⟩

end FormsAsCovers.Boundary.Tower
