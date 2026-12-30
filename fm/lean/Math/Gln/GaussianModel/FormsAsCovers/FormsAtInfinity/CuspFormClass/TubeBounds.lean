import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Main

namespace FormsAsCovers.Infinity.True

open Filter Topology Finset Near.Arch Near.Copy
open Grand.Limit (Divisors IsConvex DominatedSizeLE SizeLE Dominates)
open FormsAsCovers.Graph (IsDivisor Pair)
open FormsAsCovers.Infinity.Norm (Setup)
open Polar (pol convex_divisor_aux_of_bounded large)

variable {P Q I : Type} [Divisors P] [Divisors Q] {R : I → ℝ} {u v w : I → P → ℝ} {z W D : P → ℝ}

variable (R) in
def Grows (u : I → P → ℝ) : Prop := ∀ᶠ a : ℕ in atTop, ∀ i, DominatedSizeLE (u i) (R i ^ a)

section

variable (two : ∀ i, 2 ≤ R i)
include two

theorem grows_of {f : ℝ → ℝ} (p : ∀ᶠ a : ℕ in atTop, ∀ R ≥ 2, f R ≤ R ^ a) (h : ∀ i, DominatedSizeLE (u i) (f (R i))) : Grows R u := p.mono fun _ p i => (h i).mono (p _ (two i))

theorem grows_const (h : IsDivisor z) : Grows R fun _ => z := let ⟨M, d⟩ := (eventually_domLE h).exists; grows_of two (convex_divisor_aux_of_bounded fun _ => M) fun _ => d

theorem grows_inf (h : Grows R u) (k : Grows R v) : Grows R fun i => u i ⊓ v i :=
  let ⟨a, h, k⟩ := (h.and k).exists; grows_of two (convex_divisor_aux_of_bounded (5 * · ^ a)) fun i => Polar.domLE_min (h i) (k i)

theorem grows_ratio (h : Grows R u) (k : Grows R v) (j : Grows R w) (p : ∀ i, 0 ≤ w i) (a : ∀ i p, |u i p| ≤ R i * w i p) (b : ∀ i p, |v i p| ≤ R i * w i p) :
    Grows R fun i => u i * (v i / w i) := by
  obtain ⟨e, h, k, j, ne⟩ := (h.and (k.and (j.and (eventually_ne_atTop 0)))).exists
  refine grows_of two (convex_divisor_aux_of_bounded fun R => 48 * (R ^ e) ^ 3) fun i => ?_
  have one := one_le_two.trans (two i)
  have le (q) := mul_le_mul_of_nonneg_right (le_self_pow₀ one ne) (p i q)
  exact domLE_mul_div (p i) (one_le_pow₀ one) (j i) (h i) (k i) (fun q => (a i q).trans (le q)) fun q => (b i q).trans (le q)

theorem grows_trim (dz : IsDivisor z) (dW : IsDivisor W) (dD : IsDivisor D) {l : I → ℕ} (le : ∀ i, l i + 2 ≤ R i) : Grows R fun i => trim z W D (l i) := by
  obtain ⟨M, dz, dW⟩ := ((eventually_domLE dz).and (eventually_domLE dW)).exists
  have := dz.1.nonneg
  refine grows_inf two (grows_const two dD) (grows_of two (convex_divisor_aux_of_bounded fun R => 5 * (2 * R * M + M)) fun i => ?_)
  have := two i
  exact Polar.domLE_max (((dz.const_mul (2 * l i + 4)).sub dW).mono (by grw [abs_of_pos (by positivity), ← le]; linarith))
    (((dz.const_mul 0).congr (by simp)).mono (by simp; positivity))

theorem Grows.eventually (h : Grows R u) (sum : Summable fun i => (R i ^ 2)⁻¹) : ∀ᶠ H in large P, ∀ᶠ a : ℕ in atTop, ∀ i, Dominates (R i ^ a • H) (u i) := by
  obtain ⟨a, h⟩ := h.exists
  choose _ G size dom using h
  have pos (i) := two_pos.trans_le (two i)
  filter_upwards [Polar.eventually_convex, Polar.eventually_weights (f := G) (fun i => (((dom i).1.add (dom i).2).const_mul (c := 2⁻¹) (by simp)).congr fun _ => by ring) size
    (fun i => pow_pos (pos i) _) (fun i => pow_pos (pos i) _) sum] with H cH above
  filter_upwards [eventually_ge_atTop (2 + a)] with b le i
  exact (dom i).mono (((above i).add (cH.const_mul (sub_nonneg.2 (pow_le_pow_right₀ (one_le_two.trans (two i)) le)))).congr fun p => by dsimp; ring)

end

variable {S : Set P} {φ : P → Q} {Y : Tests.Space P}

theorem Pulls.dominates (h : Pulls S φ) (hY : IsWhole Y) {Z u : Q → ℝ} {c : ℝ} (d : Dominates (c • Z) u) : Y.Dominates (c • pull S φ Z) (pull S φ u) := by
  refine ⟨(hY _).2 ((h _ d.1).congr fun p => ?_), (hY _).2 ((h _ d.2).congr fun p => ?_)⟩ <;> by_cases i : p ∈ S <;> simp [pull, i]

theorem trim_le (pz : 0 ≤ z) (pD : 0 ≤ D) (le : D ≤ W ⊔ 0) (l p) : |trim z W D l p| ≤ (l + 2) * z p := by
  have : 0 ≤ (l + 2) * z p := mul_nonneg (by positivity) (pz p)
  rw [trim, abs_of_nonneg (le_inf pD le_sup_right p)]
  exact (le_total (W p) ((l + 2) * z p)).elim (fun h => (min_le_left ..).trans ((le p).trans (max_le h this))) fun h => (min_le_right ..).trans (max_le (by dsimp; linarith) this)

theorem Pulls.eventually_cutoff (h : Pulls S φ) (hY : IsWhole Y) {z W D : Q → ℝ} (dz : IsDivisor z) (dW : IsDivisor W) (dD : IsDivisor D) (pz : 0 ≤ z) (pD : 0 ≤ D)
    (le : D ≤ W ⊔ 0) : ∀ᶠ Z in large Q, ∀ᶠ q : ℕ in atTop, ∀ (F : Setup Y) (Z' : Y.Convex), F.z = pull S φ z → Z'.1 = pull S φ Z → F.H - Z'.1 ∈ Y.Convex →
      ∀ l, ∃ g : F.coords, F.z * g.1 = trim F.z (pull S φ W) (pull S φ D) l ∧ OnBase Z' g ((l + 2) ^ q) := by
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  have first := grows_trim two dz dW dD fun _ => le_rfl
  have small := trim_le pz pD le
  obtain ⟨G, dom⟩ := id dz
  filter_upwards [first.eventually two Polar.summable_squares, (grows_ratio two first first (grows_const two dz) (fun _ => pz) small small).eventually two Polar.summable_squares,
    Polar.eventually_above (P := Q) (((dom.1.add dom.2).const_mul (c := 2⁻¹) (by simp)).congr (v := G) fun _ => by ring)] with Z a b c
  filter_upwards [a, ((tendsto_id.atTop_mul_const' two_pos).eventually b), eventually_ne_atTop 0] with q a b ne F Z' ez eZ above l
  have mul (p) : z p * (trim z W D l p / z p) = trim z W D l p := mul_div_cancel_of_imp' fun e => by simpa [e] using small l p
  have e₁ : F.z * pull S φ (trim z W D l / z) = pull S φ (trim z W D l) := funext fun p => by by_cases i : p ∈ S <;> simp [ez, pull, i, mul]
  have e₂ : F.z * pull S φ (trim z W D l / z) ^ 2 = pull S φ (trim z W D l * (trim z W D l / z)) := funext fun p => by
    by_cases i : p ∈ S <;> simp [ez, pull, i, sq, ← mul_assoc, mul]
  replace a := h.dominates hY (a l); replace b := h.dominates hY (b l)
  rw [← e₁, ← eZ] at a; rw [← e₂, ← eZ, id, pow_mul] at b
  have dom' {c : ℝ} {u} (d : Y.Dominates (c • Z'.1) u) (p : 0 ≤ c) : F.Dom c u := d.mono (smul_sub c F.H _ ▸ Y.Convex.smul_mem p above)
  have bound (p) : |pull S φ (trim z W D l / z) p| ≤ (l + 2) ^ q := by
    grw [← le_self_pow₀ (one_le_two.trans (two l)) ne]
    refine (norm_indicator_le_norm_self (E := ℝ) ..).trans ((abs_div ..).trans_le (div_le_of_le_mul₀ (abs_nonneg _) (by positivity) ?_))
    grw [small, ← le_abs_self]
  refine ⟨⟨_, ⟨_, by positivity, bound⟩, ⟨_, by positivity, dom' a (by positivity)⟩, _, by positivity, dom' b (by positivity)⟩,
    e₁.trans (funext fun p => by by_cases i : p ∈ S <;> simp [ez, trim, pull, i]), ⟨by positivity, bound, dom' a (by positivity), dom' b (by positivity)⟩, ?_, a, b⟩
  simpa [ez, eZ] using h.dominates hY (c := 1) (Z := Z) (u := z) (by simpa using dom.mono c)

open Grand NumberField Tests.Space Tests.Sheaves
open FormsAsCovers.Tests.Flat (IsUnits)

variable {n j N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {ε δ : ℝ} {t l : Fin (frank n) → Fin n → ℤ}

set_option maxHeartbeats 1000000 in
theorem eventually_sound (T : Tubes j N d pr W D ε δ t l) (f : Parts n δ) (hY : IsWhole Y) (U : IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W)) (dD : IsDivisor D)
    {Θ ξ η c} (dξ : IsDivisor ξ) (dη : IsDivisor η) (close : ∀ q : Many n P j, max |T.data.ξ q - ξ q| |T.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z))
    (thom : Near.IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ) (s C : ℕ) (K : ℝ) :
    ∀ᶠ H in large P, ∀ F : Setup Y, F.z = (fun p => (pr p).chain.z) → F.H = H → F.C = C → ∀ {Z τ V}, τ ∈ Y.Div ∧ V ∈ Y.Div → V ≤ W ∧ W ≤ τ → D ≤ (V - F.z) ⊔ 0 →
      (∀ᶠ q : ℕ in atTop, ∀ l, ∃ g : F.coords, F.z * g.1 = trim F.z W D l ∧ OnBase Z g ((l + 2) ^ q)) → ∃ q, Sound q F Z τ V W D ((T.copies f hY s).patches Θ) K := by
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Chain.z_nonneg _) (fun q => (Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (isWhole.div.2 dξ) (isWhole.div.2 dη) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨B, pB, H₀, cH, patch⟩ := deepNorm_moved (Y := Y) tube thom ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C K
  obtain ⟨γ, eq⟩ := thom.exists_eq tube.edge.left.div tube.edge.right.div
  obtain ⟨k, v, -, γ, rfl⟩ := γ.exists_fin_rename
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  have one (l : ℕ) := one_le_two.trans (two l)
  have big {v : ℕ → Many n P j → ℝ} {M} (d : ∀ i, DominatedSizeLE (v i) M) := eventually_dominates (R := fun i : ℕ => (i + 2) ^ (j + 2 + s)) (fun _ => by positivity)
    (Polar.summable_squares.mul_left |M|) fun i => (Many.domLE ((d i).mono (le_abs_self M)) (f.h i)).mono <| by
      grw [f.pow_le i (j.le_add_right s)]; apply le_of_eq; field_simp; ring
  have fixed {v : Many n P j → ℝ} (d : IsDivisor v) := big fun _ => (eventually_domLE d).exists.choose_spec
  have two' (a : ℕ × ℕ) : (2 : ℝ) ≤ (a.1 + 2) * (a.2 + 2) := (two _).trans (le_mul_of_one_le_right (by positivity) (one _))
  have grows {v : ℕ → Many n P j → ℝ} {M} (d : ∀ i, DominatedSizeLE (v i) M) : Grows (fun a : ℕ × ℕ => (a.1 + 2) * (a.2 + 2)) fun a p => v a.1 (f.h a.1, p) :=
    grows_of two' (convex_divisor_aux_of_bounded (|M| * · ^ j)) fun a => (Many.domLE ((d _).mono (le_abs_self M)) _).mono (by grw [f.pow_le _ le_rfl, ← one a.2, mul_one])
  have ge := grows fun _ => (eventually_domLE (isWhole.div.1 tube.div.2)).exists.choose_spec
  have pD : 0 ≤ D := fun p => tube.nonneg (default, p)
  have pe (q) : 0 ≤ T.e q := (le_min_iff.1 (tube.edge.nonneg q)).1
  have pt (l q) : 0 ≤ min (trim (fun p => (pr p).chain.z) W D l q.2) (T.e q) := le_min (le_inf pD le_sup_right _) (pe q)
  have lt (l q) : min (trim (fun p => (pr p).chain.z) W D l q.2) (T.e q) ≤ min (D q.2) (T.e q) := min_le_min_right _ (min_le_left ..)
  have more (a q) := le_mul_of_one_le_left (le_min (pD q.2) (pe q)) (one_le_two.trans (two' a))
  filter_upwards [fixed (IsConvex.isDivisor cH), big fun i => T.weighs.choose_spec _ (f.gentle i), eventually_all.2 fun i => fixed (isWhole.div.1 (v i).2),
    fixed (Many.divisor dD), (grows_ratio two' (grows_inf two' (grows_trim two' (convex_z U).isDivisor (by simpa using concavity.isDivisor.neg : IsDivisor W) dD (l := Prod.snd)
      fun a => le_mul_of_one_le_left (by positivity) (one _)) ge) (grows fun i => T.weighs.choose_spec _ (f.gentle i)) (grows_inf two' (grows_const two' dD) ge)
      (fun _ p => le_min (pD p) (pe _)) (fun a p => ((abs_of_nonneg (pt _ (_, p))).trans_le (lt _ (_, p))).trans (more a (_, p))) fun a p => (abs_mul ..).trans_le <|
        ((mul_le_of_le_one_left (abs_nonneg _) ((f.gentle _).abs_le _)).trans_eq (abs_of_nonneg (le_min (pD p) (pe _)))).trans (more a (_, p))).eventually two' (by
      simpa only [mul_pow, mul_inv] using Polar.summable_squares.mul_of_nonneg Polar.summable_squares (fun _ => by positivity) fun _ => by positivity)]
    with H a b slots tame cut F ez eH eC Z τ V div depth le cutoff
  replace a := a F hY eH; replace b := b F hY eH
  obtain ⟨A, pA, e, bounded⟩ := exists_bounded (F := F) γ
  obtain ⟨r, cut⟩ := cut.exists
  obtain ⟨q, cutoff, q₀, q₁, q₂, q₃⟩ := (cutoff.and ((convex_divisor_aux_of_bounded (· ^ (j + 2 + s))).and ((convex_divisor_aux_of_bounded fun R => A * (R ^ (j + 2 + s)) ^ e).and ((convex_divisor_aux_of_bounded (· ^ r * (F.R * fee F))).and
    (convex_divisor_aux_of_bounded fun R => B * (R ^ (j + 2 + s) * F.R) ^ (1 + (frank n - 1)) * (R ^ (j + 2 + s) * (1 + fee F))))))).exists
  have := local_to_sheaf_const_pos F; have := F.one_le
  refine ⟨q, ⟨fun _ _ => pe _, fun i => ?_, f.rapid⟩, ez ▸ ⟨(hY _).2 (convex_z U), pos, (hY _).2 concavity⟩, div, depth, pD, le, ⟨_, by positivity, tame F hY eH 0⟩,
    fun i _ => (f.gentle i).abs_le _, fun i => ⟨((T.copies f hY s).copy i).div tube.edge.div, fun _ => min_le_left ..⟩, fun i => ⟨one_le_pow₀ (one i), q₀ _ (two i), b i⟩,
    fun l => (cutoff l).imp fun g h => ⟨h.1, h.2, fun i => ?_⟩, fun i => ?_⟩
  · simp only [Copies.patches, ← eq, MvPolynomial.rename_rename]
    exact (bounded _ _ (one_le_pow₀ (one i)) fun k => slots k F hY eH i).mono (q₁ _ (two i))
  · rw [← mul_pow]
    refine (bounded_X (a := ((i + 2) * (l + 2)) ^ r) ?_ (by positivity)).mono (q₂ _ (two' (i, l)))
    have dom : Y.Dominates (((i + 2 : ℝ) * (l + 2)) ^ r • H) _ := ⟨(hY _).2 (cut (i, l)).1, (hY _).2 (cut (i, l)).2⟩
    rw [Norm.Fibre.Dom, eH]
    convert dom using 1
    ext p
    rw [h.1, ez]
    change _ = min (trim (fun p => (pr p).chain.z) W D l p) (T.e (f.h i, p)) * (f.w i (T.data.g (f.h i, p)) * min (D p) (T.e (f.h i, p)) / min (D p) (T.e (f.h i, p)))
    rw [mul_div_assoc, mul_left_comm, ← mul_div_assoc, mul_div_cancel_of_imp fun e => le_antisymm ((lt l (f.h i, p)).trans e.le) (pt l (f.h i, p))]; rfl
  let π := T.copies f hY s
  have one := π.one_le i
  obtain ⟨e, pe, le, ee⟩ := π.fibre i
  replace ee := ee.trans (congrArg (e • ·) ez.symm)
  filter_upwards [price_eventually_theory_constants_eq F, F.fits, Near.Arch.eventually_dom (b i) (by positivity), F.rich (eventually_nef (a i).2),
    F.rich (patch _ _ (π.copy i) (π.abs_le i) (π.band i) (π.div i) _ (one_le_mul_of_one_le_of_one_le one F.one_le))] with E price fits dom nef patch s t st long edge cycle
  have ps := long.pos; have pt := ps.trans_le st
  rw [π.same, π.fixed, ee, deepNorm_smul F.nonneg pe, liesOn_smul pe] at patch
  rw [π.cycle] at cycle ⊢
  have up : t ≤ (1 + fee F) * t := by nlinarith
  have more := le_mul_of_one_le_left (pt.le.trans up) one
  refine (patch (eC ▸ long.rules) ?_ dom _ (pt.trans_le (up.trans more)) ((long.fibre.mono (st.trans up)).smul ((abs_of_pos pe).trans_le le))
    (Near.DeepNorm.mono (a := (1 + fee F) * t) (.of_forall fun _ c χ x M _ => ((Near.isTest_of_dom thick_top x pt (long.point.mono st)).le trivial).trans (by
      have := x.2; have := E.mass_nonneg M
      grw [price.1, ← le_add_of_nonneg_left (a := fee F) zero_le_one]; linarith)) more) (edge.mono (up.trans more)) (cycle.mono (up.trans more))).mono ?_
  · convert add_mem nef (E.Nef.smul_mem (zero_le_one.trans one) fits.nef) using 1
    ext; simp [π, Tubes.copies]; ring_nf; rfl
  grw [← q₃ _ (two i)]; simp only [π, Tubes.copies, mul_assoc, le_rfl]

end FormsAsCovers.Infinity.True
