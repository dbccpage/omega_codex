import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Pairings
import Gln.GaussianModel.FiniteCovers.GenericPrime.Fibre.Basic
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Lemmas

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Isolation
open Integers (placesOver PrimePlace locDist)
variable {L : Lin} [World L] {σ γ R ε b : ℝ} {X Y : L.Sub Unit}

def smooth (σ : ℝ) (X : L.Sub Unit) : L.Sub Unit := smoothing (2 * σ) X σ

theorem bdl_smoothing₂ : Bdl (smooth σ X) := subbundle_smoothing ..

section
variable (p : 0 < σ)
include p

theorem smooth_le (X) (b : Bdl Y) : ht (smooth σ X) + σ * dist (smooth σ X) X ≤ ht Y + σ * dist Y X := by
  have := (le_hp b (2 * σ) X σ).trans_eq (hp_eq ..)
  rw [abs_of_pos (by positivity)] at this
  simp only [dist_eq_two_mul_excess, smooth]; linarith

theorem smooth_neutral (n : Neutral X) : smooth σ X = X := by
  have := smooth_le p X n.1
  rw [n.2, dist_self] at this
  exact dist_le_zero.1 (by nlinarith [ht_nonneg (bdl_smoothing₂ (σ := σ) (X := X))])

theorem monotone_smooth : Monotone (smooth (L := L) σ) := fun A A' l => by
  have x := subbundle_smoothing (2 * σ) A σ
  have y := subbundle_smoothing (2 * σ) A' σ
  refine le_sup_left.trans (le_smoothing (Bdl.sup x y) ?_)
  have a := (le_hp (Bdl.inf x y) (2 * σ) A σ).trans_eq (hp_eq ..)
  rw [hp_eq, smooth]
  generalize smoothing (2 * σ) A σ = X, smoothing (2 * σ) A' σ = Y at *
  have e : exc (X ⊓ Y ⊓ A') A ≤ exc (X ⊓ A') A := excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl
  have s := Super.excess_submodular₃ X Y A'
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc _ A' A, inf_eq_right.2 l] at a e s ⊢
  nlinarith [ht_sup_add_inf x y, abs_nonneg (2 * σ), rk_sup_add_inf X Y]

theorem h1_smooth : h1 ⊥ (smooth σ X) σ = 0 := by
  have q : IsSubbundlePair ⊥ (smooth σ X) := ⟨Bdl.bot, bdl_smoothing₂, bot_le⟩
  refine (h1_le q fun Y b _ l => ?_).antisymm (h1_nonneg q σ)
  nlinarith [smooth_le p X b, dist_triangle Y (smooth σ X) X, dist_of_le l]

end

theorem smooth_near (h : NearBoundedHeightSubbundle R ε X) (r : 0 < R) (e : 0 < ε) : ht (smooth (R / ε) X) ≤ 2 * R ∧ dist X (smooth (R / ε) X) ≤ 2 * ε := by
  obtain ⟨Y, b, l, d⟩ := h
  have p := div_pos r e
  have a := smooth_le p X b
  simp only [dist_comm _ X] at a
  have := div_mul_cancel₀ R e.ne'
  constructor <;> nlinarith [ht_nonneg (bdl_smoothing₂ (σ := R / ε) (X := X)), dist_nonneg (x := X) (y := smooth (R / ε) X)]

theorem nearBoundedHeightFlag_of_steps {K : L.Sub Unit} {y : GaussianFoundations.Flag (Jets K)} (f : y.HasFiniteBoundedLaw b) (k : Bdl K) (r : 0 < R) (e : 0 < ε)
    (h : ∀ t, NearBoundedHeightSubbundle R ε (y t).1) : NearBoundedHeightFlag (2 * R + ht K) (2 * b * (2 * ε / cork K)) y := by
  classical
  have p := div_pos r e
  have c := jetCorank_nonneg K
  let g (X : Jets K) := if X = ⊥ then ⊥ else jet K (smooth (R / ε) X.1)
  have m : Monotone g := fun X Y l => by
    by_cases x : X = ⊥
    · simp [g, x]
    · simpa [g, x, ne_bot_of_le_ne_bot x l] using (jet K).mono (monotone_smooth p l)
  have a := f.through_apply (m.comp_antitone y.antitone) (ite_eq_left rfl) (by
    simp only [g, Jets.val_top, smooth_neutral p (Class.top _), Flag.Map.top]; split <;> simp [*])
  refine ⟨y.through g, f.dist_le (f.of_steps g a) fun t => ?_, fun t => ?_⟩ <;> simp only [a, g] <;> split
  · rw [‹y t = ⊥›, dist_self]; positivity
  · rw [Jets.dist_def]; gcongr
    simpa [sup_eq_left.2 (y t).ge] using (dist_sup_sup (y t).1 K (smooth (R / ε) (y t).1) K).trans (add_le_add (smooth_near (h t) r e).2 le_rfl)
  · exact ⟨k, by simpa using r.le⟩
  · have s := bdl_smoothing₂ (σ := R / ε) (X := (y t).1)
    exact ⟨Bdl.sup s k, by rw [val_jet]; linarith [ht_sup_add_inf s k, ht_nonneg (Bdl.inf s k), (smooth_near (h t) r e).1]⟩

theorem exists_small {f : ℝ → ℝ} {v c : ℝ} {Q : ℝ → Prop} (h : Integrates f v) (p : 0 ≤ γ) (l : v < γ * c) (a : ∀ᵐ t, Q t ∧ 0 ≤ f t) (s : ℝ) :
    ∃ t ∈ Icc s (s + γ), Q t ∧ f t ≤ c := by
  by_contra! n
  refine l.not_ge (le_of_eq_of_le (by simp [integral_indicator_const, p]) ((integral_mono_ae (f := (Icc s (s + γ)).indicator fun _ => c)
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) h.1 (a.mono fun t q => ?_)).trans_eq h.2))
  exact indicator_apply_le' (fun m => (n t m q.1).le) fun _ => q.2

variable [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {S : Finset Nat.Primes} {A : L.SubspaceFlag} {F : ℕ → L.SubspaceFlag}

theorem sloped_smooth (p : 0 < σ) (r : P.Rat X) (o : P.IsSubspaceOfW X) : P.Sloped σ (smooth σ X) :=
  ⟨P.c.alg_smoothing r _ _, on_smoothing o .., bdl_smoothing₂, h1_smooth p⟩

theorem nearBdl_tr (h : NearBoundedHeightSubbundle R ε X) (x : P.Rat X) (r : 0 < R) (e : 0 < ε) {u} (z : Z.pos u = 0) : NearBoundedHeightSubbundle (2 * R) (2 * ε) (P.c.tr u X) := by
  have a : P.Rat (smooth (R / ε) X) := P.c.alg_smoothing x _ _
  have b := P.c.bundle_translate_and_height a bdl_smoothing₂ u
  exact ⟨_, b.1, by simpa [b.2, Flow.exp, z] using (smooth_near h r e).1, ((P.c.tr u).dist_eq x a).trans_le (smooth_near h r e).2⟩

namespace Fits
variable (h : Fits P S 1 (γ ^ 2) A fun ω => F ω.1) (p : 0 < γ) (n : ∀ q ∈ S, IsNormal (F q) ∧ 1 / 2 ≤ ‖F q‖)
include h p n

theorem near_step (s) : MeanLE P S (4 * γ) fun ω => locDist ω.2 (order P 1 ω) (A s) (F ω.1 s) := by
  refine ((MeanLE.const (3 * γ)).add (h.near.const_mul (inv_pos.2 p).le)).mono (le_of_eq (by field_simp; norm_num)) fun q m => ?_
  filter_upwards [ae_order P one_pos q] with v ⟨r, o⟩
  have c := isSpec_redMap v (order P 1 (q, v))
  have := IsNormal.dist_step_le (y := (F q).map (redMap v (order P 1 (q, v)))) (by simpa only [IsNormal, c.law] using (n q m).1)
    (by simpa only [c.norm] using (n q m).2) (A.map (redMap v _)) s
  rw [r.locDist_eq o, r.flagDist_eq o, dist_comm, dist_comm (A.map _)]
  refine this.trans ?_
  nth_rw 2 [← sq_sqrt (dist_nonneg (x := (F q).map _))]
  generalize √_ = x
  field_simp; nlinarith [sq_nonneg (x - 3 / 2 * γ), sq_nonneg γ]

theorem dist_steps {s t} (m : t ∈ Icc s (s + γ)) : dist (A t) (A s) ≤ 9 * γ := by
  refine (((MeanLE.const γ).add ((h.near_step p n s).add (h.near_step p n t))).le h.nonempty fun q k => ?_).trans (by linarith)
  filter_upwards [ae_order P one_pos q] with v ⟨r, o⟩
  have a (s) := abs_le.1 (abs_rk_sub_le (redAt v (order P 1 (q, v)) (A s)) (redAt v _ (F q s)))
  have : (F q).law.real (Ico s t) ≤ t - s :=
    ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 m.1) (((n q k).1.law_le (n q k).2 _).trans_eq Real.volume_Ico)
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 m.1) measurableSet_Ici, law_Ici, law_Ici] at this
  simp only [Spec.rk_eq, ← r.locDist_eq o] at a
  rw [dist_of_le (A.antitone m.1)]; linarith [(a s).2, (a t).1, m.2]

variable (w : weight S ≤ 1)
include w

theorem smooth_step (s) : ht (smooth (1 / 2) (A s)) ≤ 7 * γ ∧ dist (smooth (1 / 2) (A s)) (A s) ≤ 14 * γ := by
  obtain ⟨t, m, b, l⟩ := exists_small (c := 2 * γ) (integrates_ht h.finite) p.le (by nlinarith [h.height_le, sq_pos_of_pos p])
    ((ae_finiteHeight h.finite).mono fun t b => (⟨b, ht_nonneg b⟩ : Bdl (A t) ∧ _)) s
  have := smooth_le one_half_pos (A s) b
  constructor <;> linarith [h.dist_steps p n m, ht_nonneg (bdl_smoothing₂ (σ := 1 / 2) (X := A s)), dist_nonneg (x := smooth (1 / 2) (A s)) (y := A s)]

theorem agrees (l : 1 / 200 ≤ weight S) (c : ∀ q, (F q).In (P.Const ·)) (s) : Agrees P S (1400 * γ) 1 (smooth (1 / 2) (A s)) (F · s) := by
  have a := h.smooth_step p n w s
  refine ⟨h.nonempty, fun q => c q s, _, (sloped_smooth one_half_pos (h.rat s) (h.inW s)).rat, bdl_smoothing₂, by nlinarith [a.1], P.c.tr_one _,
    ((MeanLE.const (14 * γ)).add (h.near_step p n s)).mono' one_pos (by linarith) fun ω r o => ?_⟩
  simp only [r.locDist_eq o]
  exact (dist_triangle _ (redAt ω.2 _ (A s)) _).trans (add_le_add ((Spec.dist_le ..).trans a.2) le_rfl)

end Fits
end FiniteCoverTheory.Generic
