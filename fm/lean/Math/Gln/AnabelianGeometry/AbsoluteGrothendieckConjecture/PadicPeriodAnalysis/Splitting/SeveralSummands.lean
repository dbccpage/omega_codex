import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.Subbundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.IteratedDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetStability

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

theorem natCast_mvPowerSeries_inj {K : Type*} [Field K] [CharZero K] {g a b : ℕ}
    (h : ((a : ℕ) : MvPowerSeries (Fin g) K) = (b : ℕ)) : a = b := by
  have := congrArg (MvPowerSeries.constantCoeff (σ := Fin g) (R := K)) h
  rw [map_natCast, map_natCast] at this
  exact_mod_cast this

theorem descentTwoPiecesCase_thm : descentTwoPiecesCase := by
  intro m IH p C' _ _ g G _ _ actC act d hb hS hI B la0 hm hSB hbd t R y E ht0 hE hc hs htwo
  classical
  haveI : IsTopologicalGroup G := hb.2.2.2.2.2
  haveI : CharZero C' := hb.2.2.2.1
  have hp1 : 1 < p := hb.1.one_lt
  have hp : 0 < p := hb.1.pos
  obtain ⟨H, hHo, hH⟩ := exists_open_subgroup_stable_sectionsOfGrowthLe B hp1 hS hSB (R.image y) ht0
  obtain ⟨b₁, hb₁, b₂, hb₂, hne, ⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := htwo
  have htr : ∀ b ∈ R, ∃ k : ℕ, (∀ r ∈ admissibleNormRadii C' p, (E b r).trace = (k : MvPowerSeries (Fin g) C')) ∧
      (∀ r ∈ admissibleNormRadii C' p, k = 0 → E b r = 0) := by
    intro b hb
    obtain ⟨k, hk, -⟩ := idem_trace_nat (E b r₁) (hE r₁ hr₁ b hb).2.1
    have htrr : ∀ r ∈ admissibleNormRadii C' p, (E b r).trace = (E b r₁).trace := by
      intro r hr
      rcases le_total r r₁ with hle | hle
      · exact (trace_eq_of_mul_eq_of_mul_eq (hc r₁ hr₁ r hr hle b hb).1 (hc r₁ hr₁ r hr hle b hb).2).symm
      · exact trace_eq_of_mul_eq_of_mul_eq (hc r hr r₁ hr₁ hle b hb).1 (hc r hr r₁ hr₁ hle b hb).2
    refine ⟨k, fun r hr => (htrr r hr).trans hk, fun r hr hk0 => ?_⟩
    obtain ⟨k', hk', hk'0⟩ := idem_trace_nat (E b r) (hE r hr b hb).2.1
    refine hk'0 ?_
    have := (htrr r hr).trans hk
    rw [hk'] at this
    rw [natCast_mvPowerSeries_inj this, hk0]
  choose! k hk hk0 using htr
  have hsum : ∑ b ∈ R, k b = m := by
    refine natCast_mvPowerSeries_inj (K := C') (g := g) ?_
    rw [Nat.cast_sum, ← Finset.sum_congr rfl (fun b hb => hk b hb r₁ hr₁), ← Matrix.trace_sum,
      hs r₁ hr₁, B.e_rank r₁ hr₁, hm]
  have hk1 : k b₁ ≠ 0 := fun h => h₁ (hk0 b₁ hb₁ r₁ hr₁ h)
  have hk2 : k b₂ ≠ 0 := fun h => h₂ (hk0 b₂ hb₂ r₂ hr₂ h)
  have hlt : ∀ b ∈ R, k b < m := by
    intro b hb
    by_cases hbb : b = b₁
    · subst hbb
      have := Finset.add_le_sum (f := k) (fun i _ => Nat.zero_le _) hb hb₂ hne
      omega
    · have := Finset.add_le_sum (f := k) (fun i _ => Nat.zero_le _) hb hb₁ hbb
      omega
  have hsecE : ∀ b ∈ R, ∀ r ∈ admissibleNormRadii C' p, ∀ w, w ∈ idempotentBundleSections (E b r) r ↔
      w ∈ sectionsOfGrowthLe B (y b) t r := by
    intro b hb r hr w
    constructor
    · intro hw
      exact ((hE r hr b hb).2.2.2.2.2 w).1 ⟨mem_idempotentBundleSections_of_summand (hE r hr b hb).2.2.1 hw, hw.2⟩
    · intro hw
      have h := ((hE r hr b hb).2.2.2.2.2 w).2 hw
      exact ⟨h.1.1, h.2⟩
  let κ := { b // b ∈ R }
  let Bb : (b : κ) → polydiscConnectionBundle p C' g (fun (σ : H) f => act σ f) d := fun b =>
    summandBundle B (E b) (k b) H
      (fun r hr => ⟨(hE r hr b b.2).1, (hE r hr b b.2).2.1, (hE r hr b b.2).2.2.1,
        (hE r hr b b.2).2.2.2.1, hk b b.2 r hr⟩)
      (fun r hr r' hr' hle => hc r hr r' hr' hle b b.2)
      (fun r hr w hw => (hsecE b b.2 r hr _).2
        (connection_mem_sectionsOfGrowthLe B (pos_of_mem_admissibleNormRadii hp hr) hr (y b) ht0.le ((hsecE b b.2 r hr w).1 hw)))
      (fun σ hσ r hr w hw => (hsecE b b.2 r hr _).2
        (hH σ hσ (y b) (Finset.mem_image_of_mem y b.2) r hr w ((hsecE b b.2 r hr w).1 hw)))
  have hPD : ∀ b : κ, hasPieceDecomposition (Bb b) := fun b =>
    IH p C' g H (actC.comp H.subtype) (act.comp H.subtype) d (baseFieldGroupSetting_sub H hb)
      (isPolydiscActionSetting_sub H hS) (invariantsBoundAllOpenSubgroups_sub H hHo hI) (Bb b) la0 (hlt b b.2)
      (summandBundle_star B _ _ H _ _ _ _ hSB) (summandBundle_bound B _ _ H _ _ _ _ hbd)
  choose ι hι X F hF using hPD
  letI : ∀ b, Fintype (ι b) := hι
  have hgr : ∀ (b : κ) (x : C') (s r : ℝ) (w : Fin B.n → MvPowerSeries (Fin g) C'),
      w ∈ sectionsOfGrowthLe (Bb b) x s r → r ∈ admissibleNormRadii C' p → w ∈ sectionsOfGrowthLe B x s r :=
    fun b x s r w hw hr => ⟨mem_idempotentBundleSections_of_summand (hE r hr b b.2).2.2.1 hw.1, hw.2⟩
  have hsecF : ∀ (b : κ) (r : ℝ), r ∈ admissibleNormRadii C' p → ∀ i w, w ∈ idempotentBundleSections (B.e r) r →
      (F b i r).mulVec w = w → w ∈ idempotentBundleSections (E b r) r := by
    intro b r hr i w hw hfix
    refine ⟨hw.1, ?_⟩
    have h3 := ((hF b).1 r hr i).2.2.1
    have e1 : ((Bb b).e r).mulVec w = ((Bb b).e r).mulVec ((F b i r).mulVec w) :=
      (congrArg _ hfix).symm
    have e2 : ((Bb b).e r).mulVec ((F b i r).mulVec w) = ((Bb b).e r * F b i r).mulVec w :=
      Matrix.mulVec_mulVec _ _ _
    have e3 : ((Bb b).e r * F b i r).mulVec w = (F b i r).mulVec w := by rw [h3]
    exact e1.trans (e2.trans (e3.trans hfix))
  refine hasPieceDecomposition_combine B κ (fun b => E b) (fun r hr b c hbc => ?_) (fun r hr => ?_) ι X F
    (fun b r hr i => ?_) (fun b => (hF b).2.1) (fun b => (hF b).2.2)
    (fun r hr b => ⟨(hE r hr b b.2).2.2.1, (hE r hr b b.2).2.2.2.1⟩)
  · exact (hE r hr b b.2).2.2.2.2.1 c c.2 (fun h => hbc (Subtype.ext h.symm))
  · rw [← hs r hr]
    exact Finset.sum_coe_sort R (fun b => E b r)
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := (hF b).1 r hr i
    exact ⟨f1, f2, f3, f4, f5,
      fun w hw hfix => hgr b _ _ r w (f6 w (hsecF b r hr i w hw hfix) hfix) hr,
      fun w hw hfix => f7 w (hsecF b r hr i w hw hfix) hfix⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
