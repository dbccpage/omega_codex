import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}

theorem rational_neg {x : S.K} (h : S.CoverSeriesCondition x) : S.CoverSeriesCondition (-x) := by
  refine ⟨by rw [norm_neg]; exact h.1, fun j n => ?_⟩
  rw [map_neg, Pi.neg_apply, Pi.neg_apply]
  exact neg_mem (h.2 j n)

theorem subringUnit_neg {K : Type} [NormedCommRing K] {T : Subring K} {x : K} (h : Un T x) : Un T (-x) := by
  obtain ⟨y, hy, h1, h2⟩ := h
  exact ⟨-y, neg_mem hy, by rw [neg_mul_neg, h1], by rw [norm_neg]; exact h2⟩

def NegatedTerm (T : Tm E S S') : Tm E S S' where
  x := T.x
  y := T.y
  e := T.e
  p := fun i => ((T.p i).1, -(T.p i).2)
  m := -T.m
  sh := by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := T.sh
    refine ⟨h0, h1, neg_mem h2, h3, subringUnit_neg h4, neg_mem h5, h6, ?_⟩
    obtain ⟨s, hs⟩ := h7
    exact ⟨-s, by rw [map_neg, hs]⟩
  on := by
    intro i
    obtain ⟨h0, h1, h2, h3, h4⟩ := T.on i
    exact ⟨h0, rational_neg h1, by rw [neg_sq]; exact h2, subringUnit_neg h3, h4⟩
  ch := by
    obtain ⟨h0, h1, h2, h3⟩ := T.ch
    refine ⟨h0, by linear_combination (-1 : S.K) * h1, by rw [neg_sq]; exact h2, ?_⟩
    rw [show -T.m * ((T.p 0).1 - (T.p 2).1) + -(T.p 2).2 + -(T.p 0).2 =
      -(T.m * ((T.p 0).1 - (T.p 2).1) + (T.p 2).2 + (T.p 0).2) by ring, norm_neg]
    exact h3

theorem discEval_neg (x : S.K) (j : Fin (r + 1)) (z : ℂ_[l]) : S.C.ev (-x) j z = -S.C.ev x j z := by
  unfold Lr.ev
  rw [← tsum_neg]
  congr 1
  funext n
  rw [map_neg, Pi.neg_apply, Pi.neg_apply, neg_mul]

theorem hasCoordinates_neg {la : ℂ_[l]} {p : Pt la} {x y : ℂ_[l]} (h : HasAffineCoordinates₂ p x y) : HasAffineCoordinates₂ (-p) x (-y) := by
  obtain ⟨hn, hp⟩ := h
  have hy : (LegendreAffineCurve la).negY x y = -y := by simp [LegendreAffineCurve]
  rw [← hy]
  exact ⟨(WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hn, by rw [hp, WeierstrassCurve.Affine.Point.neg_some]⟩

theorem negatedTerm_computes_neg (T : Tm E S S') (J : CoverHom E S) (J' : E.toSv.Z →ₗ[ℚ_[l]] S'.Z) (h : T.ComputesComposite J J') :
    (NegatedTerm T).ComputesComposite (-J) J' := by
  obtain ⟨hU, p, ⟨δ, hδ, hR⟩, hC⟩ := h
  refine ⟨hU, fun j z => -p j z, ⟨δ, hδ, fun z n s hs hz => ?_⟩, fun j z hz => ?_⟩
  · have hG := E.ok.2.2.2.2.2.2
    have hadd := hG.2.1
    have hg : E.toSv.at (J z) n ∈ E.C.toCe.G 1 := ((J z).1 n).2
    have h0 : E.γ 0 = 0 := by
      have := hadd 0 (zero_mem _) 0 (zero_mem _)
      rw [add_zero] at this
      simpa using this
    have hneg : E.γ (-E.toSv.at (J z) n) = -E.γ (E.toSv.at (J z) n) := by
      have := hadd _ hg _ (neg_mem hg)
      rw [add_neg_cancel, h0] at this
      exact (neg_eq_of_add_eq_zero_right this.symm).symm
    have hat : E.toSv.at ((-J) z) n = -E.toSv.at (J z) n := rfl
    have hs' : (s.sum fun q m => m • (-p q.1 q.2 - -p q.1 0)) = -(s.sum fun q m => m • (p q.1 q.2 - p q.1 0)) := by
      simp only [Finsupp.sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [neg_sub_neg, ← smul_neg, neg_sub]
    rw [hat, hneg, hs', neg_sub_neg, ← neg_sub]
    exact neg_mem (hR z n s hs hz)
  · show HasAffineCoordinates₂ (-p j z) (S.C.ev (T.p 1).1 j z) (S.C.ev (-(T.p 1).2) j z)
    rw [discEval_neg]
    exact hasCoordinates_neg (hC j z hz)
end D

end PadicSections.G.LocalCurveModels
