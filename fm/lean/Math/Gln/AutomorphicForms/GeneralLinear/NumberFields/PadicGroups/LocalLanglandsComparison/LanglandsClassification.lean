import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps

open NumberField Filter RamanujanSelberg
open scoped ComplexConjugate

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ SU2)
open WeilDeligneTheory (Pt Par IrrF)
open AutomorphicRepresentationsGL (rec' IsIsomorphicRep)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf Family IsRec)
open GeneralLinearForms.LocalBijection
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (EmbedsInInducedParameters Sg SegmentPrecedes s1 ml)

namespace Segments
variable {x : Pt}
theorem character_add (φ ψ : Par x) (σ c) : character x (φ + ψ) σ c = character x φ σ c + character x ψ σ c := by
  unfold character; rw [Multiset.map_add, Multiset.sum_add]
theorem character_single (a : IrrF x) (s : ℝ) (σ c) : character x ({(a, s)} : Par x) σ c = WeilDeligneTheory.nrm x.k x.P s σ * character x ({(a, 0)} : Par x) σ c := by
  have e (s : ℝ) : character x ({(a, s)} : Par x) σ c = a.1.1 σ * WeilDeligneTheory.nrm x.k x.P s σ * (TotallyRealAndCMFunctoriality.symPowerMatrix a.2 c.val).trace := Multiset.sum_singleton _
  simp only [e, WeilDeligneTheory.nrm, Complex.ofReal_zero, mul_zero, Complex.cpow_zero]; ring
theorem centre_lt_of_precedes {a b : Sg x} (h : SegmentPrecedes a b) : a.2 < b.2 := by
  obtain ⟨⟨a, j⟩, s⟩ := a; obtain ⟨⟨b, k⟩, t⟩ := b
  obtain ⟨-, m, m1, -, m3, m4⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_iff_exponents.1 h
  have : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have : (j : ℝ) < m + k := by exact_mod_cast m4
  change s < t
  linarith
end Segments
open Segments

theorem s_local : St_local := fun good weil embeds split x r p i par R hi B disc n π => by
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf R
  obtain ⟨pl, e, he, hn, -⟩ := weil x p i hi
  have key : ∀ n (π : Irr x.v n) S, Slopes (par π) S → ∃ l : List (Sg x), EmbedsInInducedParameters r (r _ (underlyingRep π)) (l.map s1) ∧ l.Pairwise (fun a b => a.2 ≤ b.2) ∧ (∀ a ∈ l, a.2 ∈ S) ∧
      DualOf i (par π) (ml l) := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro π S hS
    obtain ⟨s, hs, ⟨π₀, d, tw⟩ | ⟨m, m', h, τ, τ', em, sum, s₁, s₂⟩⟩ := (split _ p _ _ par pl B n π).2 S hS
    · obtain ⟨du, a, ha⟩ := disc n π₀ d
      have g₀ := ((good x n).2 π₀ π).1
      have : r _ (underlyingRep π) = s1 (a, s) := by
        rw [P.reciprocity_eq_of_iso ((good x n).2 π π).1 (AutomorphicRepresentationsGL.Lc.RIso.symm (((good x n).2 π₀ π).2.2 s tw)), P.twr _ _ _ g₀, ha]
        exact congrArg (fun t => s1 (a, t)) (zero_add s)
      refine ⟨[(a, s)], this ▸ (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.self_aux P (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dim_segmentParameter_pos LocalCoefficients.wlf _)).1, by simp, by simpa, fun g σ o => ?_⟩
      rw [B.twist π₀ π s tw, Pi.mul_apply, du g σ o, ha, hn, ← (he (toWeil g) σ).1 o]
      exact (character_single a s σ _).symm
    · obtain ⟨l, a, b, c, d⟩ := ih m (by have := τ'.pos; omega) τ _ s₁
      obtain ⟨l', a', b', c', d'⟩ := ih m' (by have := τ.pos; omega) τ' _ s₂
      refine ⟨l ++ l', by simpa using (embeds good x r P n m m' h π τ τ' em).stage P (.cons a (.cons a' .nil)),
        List.pairwise_append.2 ⟨b, b', fun y hy z hz => (c y hy).le.trans (c' z hz).2⟩,
        fun y hy => (List.mem_append.1 hy).elim (fun k => c y k ▸ hs) fun k => (c' y k).1, fun g σ o => ?_⟩
      rw [sum, Pi.add_apply, d g σ o, d' g σ o, ← character_add]; rfl
  obtain ⟨l, a, b, -, d⟩ := key n π _ (split _ p _ _ par pl B n π).1
  rwa [a.lang LocalCoefficients.wlf P (b.imp fun h k => (centre_lt_of_precedes k).not_ge h)]

end GeneralLinearForms.LocalLanglandsComparisonSteps
