import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.RapidDecomposition
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Grand Grand.𝔸 Grand.Limit Real Filter NumberField FormsAsCovers.Graph FormsAsCovers.Tests.Global
open FormsAsCovers.Tube
open FormsAsCovers.Tests.Flat (IsUnits)
open FormsAsCovers.Infinity.True (IsFamily)
open scoped Matrix.Norms.Operator
variable {n N : ℕ} {L : ℝ} {c : Chain n}

variable (n) in
def scalar (L : ℝ) : Frame n := (Units.map (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)).toMonoidHom (Units.mk0 _ (exp_ne_zero (-L / n))), 1)

theorem scalar_val : (scalar n L).1.1 = exp (-L / n) • 1 := Algebra.algebraMap_eq_smul_one _

theorem scalar_add (a b : ℝ) : scalar n (a + b) = scalar n a * scalar n b :=
  Prod.ext (Units.ext (by simp [scalar_val, smul_smul, ← exp_add, add_div, add_comm])) (mul_one _).symm

@[simp] theorem scalar_zero : scalar n 0 = 1 := by simpa using scalar_add (n := n) 0 0

theorem scalar_neg : scalar n (-L) = (scalar n L)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← scalar_add])

theorem scalar_comm (x : Frame n) : scalar n L * x = x * scalar n L := Prod.ext (Units.ext (by simp [scalar_val])) (by simp [scalar])

theorem adelic_scalar_comm (g : GL (Fin n) 𝔸) : g * adelic (scalar n L) = adelic (scalar n L) * g := by
  have : (adelic (scalar n L)).1 = (show 𝔸 from (exp (-L / n), 1)) • 1 := Matrix.ext fun i j => by
    rw [adelic_apply, scalar_val]
    by_cases e : i = j <;> simp [scalar, Matrix.one_apply, e]
  exact Units.ext (by simp [this])

variable [NeZero n]

theorem scalar_det : (scalar n L).1.1.det = exp (-L) := by
  simp [scalar_val, ← exp_nat_mul, mul_div_cancel₀ _ (NeZero.natCast_ne n ℝ)]

theorem scalar_size : size (scalar n L).1 ≤ exp |L| := by
  have key (L : ℝ) : ‖(scalar n L).1.1‖ ≤ exp |L| := by
    rw [scalar_val, norm_smul, norm_one, mul_one, norm_of_nonneg (exp_pos _).le, exp_le_exp]
    grw [neg_le_abs]; exact div_le_self (abs_nonneg _) (Nat.one_le_cast.2 NeZero.one_le)
  exact max_le (key L) (by simpa [scalar_neg] using key (-L))

@[simp] theorem scalar_spot [NeZero N] : spot (span N (scalar n L)) = L := by simp [spot_span, scalar_det]

section
variable {P G : Type} [Divisors P] [Nonempty G] {r r' : G → ℝ}

omit [NeZero n] in
theorem isUnits_copies {c : G × P → Chain n} (pos : ∀ g, 0 < r g) (pos' : ∀ g, 0 < r' g) (le : r ≤ r') (h : letI := copies P r pos; IsUnits c) :
    letI := copies P r' pos'; IsUnits c := by
  obtain ⟨unit, k, C, bound⟩ := h
  have up φ (q : G × P) : |(c q).G φ| ≤ |C| * φ.gauge k * (r' q.1 * majorant q.2) := by
    have := majorant_pos q.2; have := pos q.1; have : 0 ≤ φ.gauge k := Test.gauge_nonneg ..
    grw [← show r q.1 ≤ r' q.1 from le _, ← le_abs_self C]; exact bound φ q
  exact @IsUnits.mk _ _ (copies P r' pos') _ (fun φ => ⟨⟨_, up φ⟩, (unit φ).2⟩) ⟨k, |C|, up⟩

end

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

omit [NeZero n] in
theorem scalar_toGL : Frame.toGL (scalar n L) = adelic (scalar n L) := by simp [Frame.toGL, adelic_scalar_comm]

omit [NeZero n] in
theorem scalar_mem (L : ℝ) : scalar n L ∈ frames n :=
  ((Near.Copy.exists_generators n).choose_spec.2 (scalar n L).1).2 fun _ _ => scalar_val (n := n) ▸ (Commute.one_right _).smul_right _

variable (n) in
def shrink (L : ℝ) : linearGL n := ⟨(adelic (scalar n L))⁻¹, inv_mem (scalar_toGL (n := n) ▸ scalar_mem L)⟩

theorem shrink_position : position (shrink n L).1 = -L := by
  rw [shrink]; dsimp only; rw [← map_inv, ← scalar_neg, ← scalar_toGL, position_toGL, scalar_det]; simp

def scale (L : ℝ) (p : Pair n) : Pair n := p.move (shrink n L) (shrink (base n) L) <|
  log_injOn_pos (absDet_pos _) (absDet_pos _) (neg_injective (shrink_position.trans shrink_position.symm))

variable {p : Pair n}

theorem scale_chain : (scale L p).chain = look p.chain (scalar n L) := rfl

theorem scale_det : (scale L p).det = look p.det (scalar (base n) L) := rfl

@[simp] theorem scale_zero : scale 0 p = p := by ext1 <;> simp [scale_chain, scale_det, look]

theorem scale_view : view (scale L p).chain 1 = look (view p.chain 1) (scalar n L) := by
  rw [← view_toGL, scalar_toGL]; simpa [scale_chain, look] using view_smul (c := p.chain) (g := (adelic (scalar n L))⁻¹) (h := adelic (scalar n L))

@[simp] theorem scale_z : (scale L p).chain.z = p.chain.z := Chain.smul_z ..

@[simp] theorem scale_chain_coordinate (m) : (scale L p).chain.zp m = p.chain.zp m := Chain.smul_fibreWeight ..

theorem scale_graph [IsGauss (Fld n)] (σ) : graph (scale L p).det σ = graph p.det (σ + L) := by
  simpa [shrink_position, scale] using graph_smul p.det_fixed (shrink (base n) L).2 (σ + L)

variable {P : Type} [Divisors P] {pr : P → Pair n} {j : ℕ}

def Positions (P : Type) (_ : ℕ) := ℝ × P

instance : Divisors (Positions P j) := copies P (fun L : ℝ => exp |L| ^ j) fun _ => by positivity

theorem eventually_family [IsGauss (Fld n)] (h : IsFamily pr) : ∀ᶠ j in atTop, IsFamily fun q : Positions P j => scale q.1 (pr q.2) := by
  have key {k : ℕ} [NeZero k] {c : P → Chain k} (U : IsUnits c) : ∀ᶠ j in atTop, IsUnits fun q : Positions P j => look (c q.2) (scalar k q.1) := by
    obtain ⟨m, u⟩ := exists_isUnits U (scalar k)
    filter_upwards [eventually_ge_atTop m] with j le
    exact isUnits_copies _ (fun _ => by positivity) (fun L => (pow_le_pow_left₀ (size_pos _).le scalar_size m).trans (pow_le_pow_right₀ (one_le_exp (abs_nonneg L)) le)) u
  obtain ⟨y, pos, good⟩ := h.good
  filter_upwards [key ⟨h.chains.unit, h.chains.bound⟩, key ⟨h.dets.unit, h.dets.bound⟩] with j a b
  exact ⟨⟨fun _ => Pair.fixed _, a.1, a.2⟩, ⟨fun _ => Pair.det_fixed _, b.1, b.2⟩, y, pos, fun q => FormsAsCovers.Infinity.Pole.mapsTo_good _ _ _ (good q.2)⟩

end FormsAsCovers.Summit.Exact
