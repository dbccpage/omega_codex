import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.SelfDuality
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualPlaces
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.TameDual

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric
open FormsAsCovers.Tube hiding fibre
open FormsAsCovers.Graph (graph band IsChains)
open FormsAsCovers.Tests.Cusp (IsTame weight)
open scoped ContDiff

variable {n m N k : ℕ} {P : Type} {σ : ℝ} {χ : ℝ → ℂ} {ψ ψ' : ℝ → ℝ}

structure IsShort (σ : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  le : ψ ≤ 1
  support : ψ.support ⊆ closedBall σ (2 / 5)

theorem IsShort.compact (h : IsShort σ ψ) : HasCompactSupport ψ := .of_support_subset_isCompact (isCompact_closedBall ..) h.support

theorem neg_mem_ball {s r : ℝ} (h : -s ∈ closedBall σ r) : s ∈ closedBall (-σ) r := by rwa [mem_closedBall, ← dist_neg_neg, neg_neg]

theorem contDiff_profile (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (profile ψ) := by unfold profile; fun_prop

theorem IsShort.mirror (h : IsShort σ ψ) : IsShort (-σ) (profile ((σ - 1).exp • ψ)) := by
  refine ⟨contDiff_profile (h.smooth.const_smul (σ - 1).exp), fun s => ?_, fun s z => neg_mem_ball (h.support (right_ne_zero_of_mul (right_ne_zero_of_mul z)))⟩
  change s.exp * ((σ - 1).exp * ψ (-s)) ≤ 1
  by_cases z : ψ (-s) = 0
  · simp [z]
  grw [show ψ (-s) ≤ 1 from h.le _, mul_one, ← Real.exp_add, Real.exp_le_one_iff]
  linarith [(abs_le.1 (show |-s - σ| ≤ _ from h.support z)).1]

theorem lipschitz_factor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : ℝ → V} (l : LocallyLipschitz χ) : LocallyLipschitz (factor k χ) :=
  (ContDiff.locallyLipschitz (𝕂 := ℝ) (f := fun x : ℝ × V => (-x.1.exp) ^ (k - 1) • x.2) (by fun_prop)).comp
    (LocallyLipschitz.id.prodMk (l.comp LipschitzWith.id.neg.locallyLipschitz))

theorem support_factor {V : Type} [Zero V] [SMulZeroClass ℝ V] {χ : ℝ → V} {r} (s : χ.support ⊆ closedBall σ r) : (factor k χ).support ⊆ closedBall (-σ) r :=
  fun _ z => neg_mem_ball (s (right_ne_zero_of_smul z))

theorem factor_ofReal (χ : ℝ → ℝ) : factor k (fun s => (χ s : ℂ)) = fun s => ((factor k χ s : ℝ) : ℂ) := by ext1; simp [factor]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

theorem match_weight (tame : IsTame N φ) (s : χ.support ⊆ closedBall σ (1 / 4)) : Match (n := n) σ (weight N φ χ) (weight N (form φ) (factor (frank n) χ)) := by
  refine ⟨fun z => s (Tests.Cusp.support_weight z), fun z => support_factor s (Tests.Cusp.support_weight z), fun x mem => ?_⟩
  obtain ⟨g, e⟩ := Tests.Cusp.mem_frames.1 mem
  have e' : Tests.Cusp.rep n (Grand.Cusp.dual g) = adelic (flip x) := by rw [Tests.Cusp.rep_eq_adelic] at e ⊢; rw [toGL_flip mem, ← e]; exact restrictScalarsGL_dual rfl
  rw [weight, weight, spot_flip, factor, neg_neg, Real.exp_neg, exp_spot, ← Tests.Cusp.lattice_frame e', (isTame_form tame).value, smul_mul_assoc, Complex.smul_re, neg_inv,
    ← Tests.Cusp.lattice_frame e, tame.value]
  rfl

variable [HasField m] [Graph.RankOne m] [IsPrincipalIdealRing (𝓞 (Fld m))]

theorem tropical_fmirror {c : Chain n} {d : Chain m} (f : d.IsFixed) (t : Tropical c (graph d)) : Tropical c.fieldMirror (graph d.fieldMirror) := fun h mem s => by
  obtain ⟨h', mem, e, s, x, y⟩ := exists_mirror_frame mem s
  rw [Chain.fmirror_fmirror] at s x y
  have a (i) : term (view c.fieldMirror h) i = absDet h * term (view c h') i := by simp only [term, ← x, ← (y i).1, ← (y i).2]; ring
  have b : graph d.fieldMirror (position h) = absDet h * graph d (position h') := by
    simpa [position, e, Real.exp_log (absDet_pos h)] using graph_fmirror f (position h')
  obtain ⟨u, v⟩ := t h' mem s
  constructor <;> simpa only [a, b, mul_le_mul_iff_right₀ (absDet_pos h), mul_lt_mul_iff_right₀ (absDet_pos h)]

variable [Divisors P] [NeZero m] [Graph.IsGauss (Fld m)] {S : Set P} {c : P → Chain n} {d : P → Chain m} (K : Charts S c (fun p => graph (d p)) N) (U : IsChains c) (V : IsChains d)
  (fin : ∀ p ∈ S, Graph.IsFinite (c p) ∧ Graph.IsFinite (d p)) (trop : ∀ p ∈ S, Tropical (c p) (graph (d p)))
include V fin trop

include U in
theorem exists_charts_fmirror (two : 2 ≤ frank n) {r : ℝ} (pos : 0 < r) : ∃ K : Charts S (fun p => (c p).fieldMirror) (fun p => graph (d p).fieldMirror) N, max K.δ K.ε ≤ r :=
  have u := isChains_fmirror U
  have ⟨K, l⟩ := exists_charts (N := N) (S := S) ⟨u.2, u.3⟩ two (fun p _ => u.1 p) (fun p m => (isFinite_fmirror.2 (fin p m).1).1) (fun p m => tropical_fmirror (V.1 p) (trop p m)) pos
  FinitePlaceVanishing.exists_small K pos l

variable (tame : IsTame N φ) (l : LocallyLipschitz χ) (s : χ.support ⊆ closedBall σ (1 / 4)) (b : IsShort σ ψ)
include tame l s b

theorem valid : Valid (strict N S c d ψ) K.net (weight N φ χ) :=
  have fin (p m) : (d p).z = 0 ∨ (d p).mirror.z = 0 := .inl (fin p m).2.1
  have a := K.admits V fin trop b.smooth b.compact b.le (I := closedBall σ (1 / 4)) fun x m y z => by
    linarith [dist_triangle_right y x σ, Real.dist_eq y x, mem_closedBall.1 m, mem_closedBall.1 (b.support z), Real.log_two_gt_d9]
  ⟨K.net_bounded, ⟨a.1, a.2, a.3, fun i p q m z => a.le i p q m (s (Tests.Cusp.support_weight z))⟩, (strict_concave K.units V fin b.smooth b.compact).2,
    (tame.isWeight l (.of_support_subset_isCompact (isCompact_closedBall ..) s)).rapid K le_rfl⟩

include U

theorem test_fmirror (K' : Charts S (fun p => (c p).fieldMirror) (fun p => graph (d p).fieldMirror) N) (b' : IsShort (-σ) ψ') :
    letI B' := strict N S (fun p => (c p).fieldMirror) (fun p => (d p).fieldMirror) ψ'
    ∀ᶠ T in (space S).rich, ∀ a e, T.IsTest (fun _ => True) a e → ∀ M, T.LiesOn (strict N S c d ψ) M → T.LiesOn B' M →
      K.net.test T (weight N φ χ) (strict N S c d ψ) e M = K'.net.test T (weight N (form φ) (factor (frank n) χ)) B' e M :=
  Dual.test_eq K K' (fun p => ⟨U.1 p, rfl⟩) (match_weight tame s) (valid K V fin trop tame l s b) <| valid K' (isChains_fmirror V)
    (fun p m => (fin p m).imp isFinite_fmirror.2 isFinite_fmirror.2) (fun p m => tropical_fmirror (V.1 p) (trop p m)) (isTame_form tame) (lipschitz_factor l) (support_factor s) b'

theorem test_charts (K' : Charts S c (fun p => graph (d p)) N) : ∃ C > 0, ∀ᶠ T in (space S).rich, ∀ a e, T.IsTest (fun _ => True) a e →
    ∀ M, T.LiesOn (fun p => band (d p) ψ - C * legs (c p) N) M → K.net.test T (weight N φ χ) (strict N S c d ψ) e M = K'.net.test T (weight N φ χ) (strict N S c d ψ) e M := by
  obtain ⟨L, -⟩ := exists_charts_fmirror (N := N) U V fin trop (K.patch 1).two_le one_pos
  refine ⟨1 + (σ - 1).exp⁻¹, by positivity, ?_⟩
  filter_upwards [test_fmirror K U V fin trop tame l s b L b.mirror, test_fmirror K' U V fin trop tame l s b L b.mirror] with T x y a e t M on
  have le (p : S) : (c p).zp N + (σ - 1).exp⁻¹ * (c p).mirror.zp N ≤ (1 + (σ - 1).exp⁻¹) * legs (c p) N := by
    simp only [legs, (fin p p.2).1.1, (fin p p.2).1.2]
    linarith [(c p).mirror.fibreWeight_nonneg N, mul_nonneg (inv_pos.2 (σ - 1).exp_pos).le ((c p).fibreWeight_nonneg N)]
  have u : T.LiesOn (strict N S c d ψ) M := on.mono fun p _ => le_max_of_le_left (by linarith [le p, mul_nonneg (inv_pos.2 (σ - 1).exp_pos).le ((c p).mirror.fibreWeight_nonneg N)])
  suffices v : T.LiesOn _ M from (x a e t M u v).trans (y a e t M u v).symm
  refine on.of_le (σ - 1).exp⁻¹ fun p _ => ?_
  grw [strict, ← le_max_left, band_dual_profile (V.1 p), Chain.fmirror_zp_eq_mirror_zp]
  have : band (d p) ((σ - 1).exp • ψ) = (σ - 1).exp * band (d p) ψ := by simp only [band, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (σ - 1).exp, tsum_mul_left]
  rw [this, mul_sub, inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
  linarith [le p, (c p).fibreWeight_nonneg N]

end FormsAsCovers.Boundary.Long.Mirror
