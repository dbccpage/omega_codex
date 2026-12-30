import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.FibreValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.FarClasses

noncomputable section
namespace FormsAsCovers.Summit
open FormsAsCovers.Tests NumberField Filter Topology Fibres Exact
open Grand (HasField Fld frank fdeg Chain)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss IsFinite band)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Base (IsStrict)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (IsStrip IsBell)
open GaussianFoundations.Ideles (Place)

variable {n N o : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N] {P Q : Type} [Divisors P] [Divisors Q] {pr : P → Pair n}
  {S : Finset (Place (Fld n))} {ψ χ : ℝ → ℝ} {σ η : ℝ} {V W : P → ℝ}

omit [NeZero N] in
theorem Fibres.band_le_band_of_le [Graph.RankOne n] {c : Chain n} (f : c.IsFixed) (pos : ∀ t, 0 ≤ ψ t) (le : ∀ t, ψ t ≤ χ t) (cont : Continuous χ) (compact : HasCompactSupport χ) :
    band c ψ ≤ band c χ := by
  obtain ⟨C, l⟩ := (show Continuous fun t => χ t * (Real.exp (t / 2))⁻¹ by fun_prop (disch := simp)).bounded_above_of_compact_support compact.mul_right
  have s := Graph.summable_graph (ψ := χ) f fun t => (mul_inv_le_iff₀ (Real.exp_pos _)).1 (by simpa using l t)
  have k (t) := mul_le_mul_of_nonneg_left (le t) (Graph.graph_nonneg c t)
  exact (s.of_nonneg_of_le (fun t => mul_nonneg (Graph.graph_nonneg ..) (pos t)) k).tsum_le_tsum k s

theorem Near.IsStrip.inside (h : IsStrip pr S ψ σ V) (k : IsStrip pr S χ σ W) (fam : IsFamily pr) {a l : ℝ} (pos : 0 ≤ a) (deep : 0 ≤ l)
    (le : ∀ p, band (pr p).det (fun t => ψ (t - σ)) ≤ a * band (pr p).det fun t => χ (t - σ)) : IsStrip pr S ψ σ (V ⊓ a • W - l • fun p => (pr p).chain.z) :=
  have under (p) : min (V p) (a * W p) - l * (pr p).chain.z ≤ V p := (sub_le_self _ (mul_nonneg deep (pr p).chain.z_nonneg)).trans (min_le_left ..)
  ⟨IsConvex.congr (Divisors.add_mem (Divisors.sup_mem h.1 (Divisors.smul_mem pos k.1)) (Divisors.smul_mem deep (FormsAsCovers.Near.Copy.convex_z ⟨fam.chains.2, fam.chains.3⟩))) fun p => by
    simp only [Pi.add_apply, Pi.sup_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.inf_apply, smul_neg, max_neg_neg]; ring,
    fun f => (under _).trans (h.le f), fun {𝔭 p} good q => by
      simp [h.eq good q, k.eq good q, le, show (pr p).chain.z = 0 from (isNode_special fam 𝔭).mem p q], fun x y z => h.pole x y (z.trans_le (under _))⟩

namespace Fibres

def wideBump : ContDiffBump (0 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩

theorem exists_wide (h : IsFamily pr) (two : fdeg n = 2) (o) : ∃ W : P → ℝ, IsBase o (fun p => (pr p).det) 0 (-W) ∧ IsConvex (-W) ∧ W.FactorsThrough (pr · |>.det) ∧
    ∀ p, IsFinite (pr p).det → W p = band (pr p).det wideBump := by
  obtain ⟨Q, _, S, π, det, υ, pulls, dets, -, eq, zero, basic⟩ := Exact.exists_isOwn_pull (family_up h).dets unit_coord o
  obtain ⟨W₀, strict, -⟩ := Infinity.True.Base.exists_strict 1 1 (n := Graph.base n) two dets wideBump.contDiff wideBump.hasCompactSupport le_rfl le_rfl
  obtain ⟨W, -, s, b⟩ := exists_descent h two ⟨pulls, dets, fun x _ => (eq x).1.symm, fun p m => (zero p m).2⟩ (eq · |>.1) (basic _ strict.concave) strict
  obtain ⟨M, -, order⟩ := s.order
  refine ⟨(4 : ℝ) • W, smul_neg (4 : ℝ) W ▸ b.1.smul zero_le_four, smul_neg (4 : ℝ) W ▸ Divisors.smul_mem zero_le_four s.concave,
    fun _ _ e => congrArg (4 * ·) (s.base e), fun p f => .trans ?_ ((order p).finite f).tsum_eq.symm⟩
  simp [f.1, f.2]

@[simps V W ψ η] def NestedBandPair.ofStrips {B W : ℝ → P → ℝ} (fam : IsFamily pr) (strip : ∀ s, IsStrip pr S ψ (-s) (B s)) (bell : IsBell η ψ) (small : η < 1 / 16)
    (legs : ∀ s p, (pr p).det.z = 0 → 0 < B s p → IsFinite (pr p).det) (div : ∀ s, W s ∈ (whole P).Div)
    (wide : ∀ s p, IsFinite (pr p).det → W s p = band (pr p).det fun t => wideBump (t + s)) : NestedBandPair (n := Graph.base n) (fun p => (pr p).det) S :=
  have one {t : ℝ} (l : |t| ≤ 1 / 10) : wideBump t = 1 := wideBump.one_of_mem_closedBall (by simpa [wideBump] using l)
  { V s := B s ⊔ 0
    W s := W s ⊔ (B s ⊔ 0)
    ψ, η, small, one
    β := wideBump
    smooth := ⟨bell.smooth, wideBump.contDiff⟩
    nonneg := ⟨bell.nonneg, wideBump.nonneg'⟩
    pos := bell.pos
    narrow := bell.near
    wide ne := not_lt.1 fun l => ne (wideBump.zero_of_le_dist (by simpa [wideBump] using l.le))
    div s := have h := Space.sup_div (strip s).div (zero_mem _); ⟨h, Space.sup_div (div s) h⟩
    le _ := ⟨le_sup_right, le_sup_right⟩
    finite s p z q := legs s p z ((lt_max_iff.1 q).resolve_right (lt_irrefl _))
    eq s 𝔭 p good q f := by
      have e : max (B s p) 0 = band (pr p).det fun t => ψ (t + s) := by
        simp only [← sub_neg_eq_add _ s]
        by_cases! z : ∀ t, Graph.graph (pr p).det t = 0
        · simpa [band, z] using (strip s).le f
        obtain ⟨t, z⟩ := z
        replace q : 0 < leg pr 𝔭 p := q
        have k := (lt_min ((Graph.graph_nonneg (pr p).det t).lt_of_ne' z) q).trans_eq (Near.min_graph (pr := pr) 𝔭 z)
        rw [(strip s).eq good (lt_min q (pos_of_mul_pos_right (lt_min_iff.1 k).2 (Real.exp_pos _).le)), max_eq_left (Graph.band_nonneg _ fun _ => bell.nonneg _)]
      refine ⟨e, (congrArg₂ max (wide s p f) e).trans (max_eq_left (band_le_band_of_le (pr p).det_fixed (bell.nonneg <| · + s) (fun t => ?_)
        (wideBump.continuous.comp (continuous_add_const s)) (wideBump.hasCompactSupport.comp_homeomorph (.addRight s))))⟩
      exact if z : ψ (t + s) = 0 then z.trans_le wideBump.nonneg else (bell.le _).trans (one (by linarith [bell.near z])).ge }

@[simps V W ψ η] def NestedBandPair.pull {c : P → Chain n} (R : NestedBandPair c S) {σ : Q → P} (h : Pulls σ) : NestedBandPair (fun p => c (σ p)) S :=
  { R with
    V s := R.V s ∘ σ
    W s := R.W s ∘ σ
    div s := (R.div s).imp h.div h.div
    le s := (R.le s).imp (· <| σ ·) (· <| σ ·)
    finite s _ := R.finite s
    eq s _ _ := R.eq s }

end Fibres
end FormsAsCovers.Summit
