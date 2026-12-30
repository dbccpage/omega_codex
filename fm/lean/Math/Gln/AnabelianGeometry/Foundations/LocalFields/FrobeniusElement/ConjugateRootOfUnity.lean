import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.RootOfUnityConjugate
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.FrobeniusOnRootsOfUnity
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃ PadicSections.G.ArtinSchreierPicard.IntegralCoeffDivisor

theorem aeval_pow_minpoly_rootOfUnity_eq_zero {l : ℕ} [Fact l.Prime] (k : IntermediateField ℚ_[l] ℂ_[l]) (e : ℕ)
    (hk : ∀ c ∈ k, ‖c‖ ≤ 1 → ‖c ^ l ^ e - c‖ < 1) (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (θ : ℂ_[l]) (hθ : θ ^ N = 1) :
    aeval (θ ^ l ^ e) (minpoly k θ) = 0 := by
  have hXm : (X ^ N - 1 : k[X]).Monic := by simpa using monic_X_pow_sub_C (1 : k) hN.ne'
  have hint : IsIntegral k θ := ⟨X ^ N - 1, hXm, by simp [hθ]⟩
  set g := minpoly k θ with hgdef
  have hgm : g.Monic := minpoly.monic hint
  have hdvd : g ∣ X ^ N - 1 := minpoly.dvd _ _ (by simp [hθ])
  set G := g.map (algebraMap k ℂ_[l]) with hGdef
  have hGm : G.Monic := hgm.map _
  have hG := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hGm IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ r ∈ G.roots, r ^ N = 1 := by
    intro r hr
    have hGr : G.IsRoot r := (mem_roots hGm.ne_zero).mp hr
    obtain ⟨R, hR⟩ : G ∣ X ^ N - 1 := by
      have := Polynomial.map_dvd (algebraMap k ℂ_[l]) hdvd
      simpa using this
    have h2 := congrArg (eval r) hR
    rw [eval_mul, hGr.eq_zero, zero_mul, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at h2
    exact h2
  have hcoef : ∀ n, ‖G.coeff n‖ ≤ 1 := by
    intro n
    have := coeff_prod G.roots (fun r hr => (PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hN (hroot r hr)).le) n
    rwa [hG] at this
  have hev : ∀ x, aeval x g = G.eval x := fun x => by rw [aeval_def, hGdef, eval_map]
  rw [hev]
  have hθn : ‖θ‖ = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hN hθ
  have hqN : (θ ^ l ^ e) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hθ, one_pow]
  have hqn : ‖θ ^ l ^ e‖ = 1 := by rw [norm_pow, hθn, one_pow]
  by_contra hne
  have hone : ‖G.eval (θ ^ l ^ e)‖ = 1 := by
    rw [← hG, eval_multiset_prod, Multiset.map_map]
    rw [show ((fun p : ℂ_[l][X] => eval (θ ^ l ^ e) p) ∘ fun r => X - C r) = fun r => θ ^ l ^ e - r from by
      funext r; simp]
    rw [show ∀ m : Multiset ℂ_[l], ‖m.prod‖ = (m.map fun x => ‖x‖).prod from fun m => map_multiset_prod (normHom : ℂ_[l] →*₀ ℝ) m, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hrn : ‖r‖ = 1 := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hN (hroot r hr)
    apply le_antisymm
    · have := IsUltrametricDist.norm_add_le_max (θ ^ l ^ e) (-r)
      rw [norm_neg, hqn, hrn, max_self, ← sub_eq_add_neg] at this
      exact this
    · by_contra hlt
      push Not at hlt
      have hq := rootOfUnity_eq_of_norm_sub_lt_one₂ hlN hqN (hroot r hr) hlt
      apply hne
      have : G.IsRoot r := (mem_roots hGm.ne_zero).mp hr
      rw [hq]; exact this
  have hl : G ∈ lifts (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l).subtype := by
    rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := hl
  have hevQ : ∀ t : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l, ((Q.eval t : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = G.eval (t : ℂ_[l]) := by
    intro t
    rw [← hQ, coe_mapRingHom, eval_map, show (t : ℂ_[l]) = (PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l).subtype t from rfl, eval₂_hom]
    rfl
  set tθ : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l := ⟨θ, hθn.le⟩
  have h0 : Q.eval tθ = 0 := by
    apply Subtype.ext
    rw [hevQ]
    show G.eval θ = 0
    rw [← hev]; exact minpoly.aeval k θ
  have hfix : (Q.map (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l))).map (iterateFrobenius (UnitBallResidueField l) l e) = Q.map (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l)) := by
    ext n
    rw [coeff_map, coeff_map, iterateFrobenius_def, ← map_pow, ← sub_eq_zero, ← map_sub, res_eq_zero]
    have hc : ((Q.coeff n : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = G.coeff n := by rw [← hQ, coe_mapRingHom, coeff_map]; rfl
    have hmem : G.coeff n ∈ k := by rw [hGdef, coeff_map]; exact (g.coeff n).2
    show ‖((Q.coeff n : ℂ_[l])) ^ l ^ e - (Q.coeff n : ℂ_[l])‖ < 1
    rw [hc]
    exact hk _ hmem (hcoef n)
  have hres : Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) (Q.eval (tθ ^ l ^ e)) = 0 := by
    rw [← eval₂_hom, ← eval_map, map_pow, ← iterateFrobenius_def (R := UnitBallResidueField l) (p := l), ← hfix, eval_map, eval₂_hom,
      eval_map, eval₂_hom, h0, map_zero, map_zero]
  rw [res_eq_zero, hevQ] at hres
  have : ((tθ ^ l ^ e : PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃.ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = θ ^ l ^ e := rfl
  rw [this, hone] at hres
  exact lt_irrefl _ hres
end PadicSections.G.LocalCurveModels
