import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.IntegralCoefficients
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.RootOfUnityConjugate
open Polynomial PadicSections.G.ArtinSchreierPicard.PadicComplexUnitBall₃ PadicSections.G.ArtinSchreierPicard.ResidueTorsion PadicSections.G.ArtinSchreierPicard.IntegralCoeffDivisor

variable {l : ℕ} [Fact l.Prime]

theorem red (t : ClosedUnitBallSubring₁₄ l) (P : ℤ_[l][X]) (h : aeval (t : ℂ_[l]) (P.map PadicInt.Coe.ringHom) = 0) :
    letI : Algebra (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l) := (ZMod.castHom (dvd_refl l) (PadicComplexUnitBall₃.UnitBallResidueField l)).toAlgebra
    aeval (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) t) (P.map PadicInt.toZMod) = 0 := by
  letI : Algebra (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l) := (ZMod.castHom (dvd_refl l) (PadicComplexUnitBall₃.UnitBallResidueField l)).toAlgebra
  have hev : eval₂ ι t P = 0 := by
    apply Subtype.ext
    rw [show ((eval₂ ι t P : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = (ClosedUnitBallSubring₁₄ l).subtype (eval₂ ι t P) from rfl, hom_eval₂]
    rw [show (ClosedUnitBallSubring₁₄ l).subtype.comp ι = (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom from rfl]
    rw [← eval₂_map, ← aeval_def]
    rw [show (ClosedUnitBallSubring₁₄ l).subtype t = (t : ℂ_[l]) from rfl, h]; rfl
  rw [aeval_def, eval₂_map]
  have : (algebraMap (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l)).comp PadicInt.toZMod = (Ideal.Quotient.mk (OpenUnitBallIdeal₅ l)).comp ι :=
    RingHom.ext hcomp
  rw [this, ← hom_eval₂, hev, map_zero]

theorem conj (N : ℕ) (hN : 0 < N) (hlN : ¬ l ∣ N) (θ : ℂ_[l]) (hθ : θ ^ N = 1) :
    aeval (θ ^ l) (minpoly ℚ_[l] θ) = 0 := by
  have hXm : (X ^ N - 1 : ℚ_[l][X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℚ_[l]) hN.ne'
  have hint : IsIntegral ℚ_[l] θ := ⟨X ^ N - 1, hXm, by simp [hθ]⟩
  set g := minpoly ℚ_[l] θ
  have hgm : g.Monic := minpoly.monic hint
  obtain ⟨h0, hh0⟩ : g ∣ X ^ N - 1 := minpoly.dvd _ _ (by simp [hθ])
  have hh0m : h0.Monic := Monic.of_mul_monic_left hgm (by rw [← hh0]; exact hXm)
  have hgc := int_of_dvd g hgm N hN ⟨h0, hh0⟩
  have hhc := int_of_dvd h0 hh0m N hN ⟨g, by rw [hh0, mul_comm]⟩
  have lift : ∀ P : ℚ_[l][X], P.Monic → (∀ n, ‖P.coeff n‖ ≤ 1) →
      ∃ Q : ℤ_[l][X], Q.map PadicInt.Coe.ringHom = P ∧ Q.Monic := by
    intro P hP hc
    have hl : P ∈ lifts (PadicInt.Coe.ringHom (p := l)) := by
      rw [lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hl hP
    exact ⟨Q, hQ, hQm⟩
  obtain ⟨G, hG, hGm⟩ := lift g hgm hgc
  obtain ⟨H, hH, hHm⟩ := lift h0 hh0m hhc
  have hGH : G * H = X ^ N - 1 := by
    apply Polynomial.map_injective _ (fun a b h => Subtype.ext h : Function.Injective (PadicInt.Coe.ringHom (p := l)))
    rw [Polynomial.map_mul, hG, hH, ← hh0]; simp
  by_contra hne
  have hθl : aeval (θ ^ l) h0 = 0 := by
    have e : aeval (θ ^ l) (X ^ N - 1 : ℚ_[l][X]) = 0 := by
      rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hθ, one_pow, sub_self]
    rw [hh0, map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hne
  have hθn : ‖θ‖ = 1 := FrobeniusLiftReduction.norm_root hN hθ
  set tθ : ClosedUnitBallSubring₁₄ l := ⟨θ, hθn.le⟩
  have htl : ‖θ ^ l‖ ≤ 1 := by rw [norm_pow, hθn, one_pow]
  letI : Algebra (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l) := (ZMod.castHom (dvd_refl l) (PadicComplexUnitBall₃.UnitBallResidueField l)).toAlgebra
  set c := Ideal.Quotient.mk (OpenUnitBallIdeal₅ l) tθ
  have hc0 : c ≠ 0 := by
    rw [Ne, res_eq_zero]; exact not_lt.mpr (by rw [show ((tθ : ClosedUnitBallSubring₁₄ l) : ℂ_[l]) = θ from rfl, hθn])
  have hGc : aeval c (G.map PadicInt.toZMod) = 0 := red tθ G (by rw [hG]; exact minpoly.aeval _ _)
  have hGcl : aeval (c ^ l) (G.map PadicInt.toZMod) = 0 := by
    rw [← expand_aeval, ZMod.expand_card, map_pow, hGc, zero_pow (Fact.out : l.Prime).ne_zero]
  have hHcl : aeval (c ^ l) (H.map PadicInt.toZMod) = 0 := by
    have := red (tθ ^ l) H (by rw [hH]; exact hθl)
    rwa [map_pow] at this
  set d := c ^ l
  have hd0 : d ≠ 0 := pow_ne_zero _ hc0
  set ψ := algebraMap (ZMod l) (PadicComplexUnitBall₃.UnitBallResidueField l)
  have hprod : (G.map PadicInt.toZMod).map ψ * (H.map PadicInt.toZMod).map ψ = X ^ N - 1 := by
    rw [← Polynomial.map_mul, ← Polynomial.map_mul, hGH]; simp
  have hr1 : ((G.map PadicInt.toZMod).map ψ).IsRoot d := by
    rw [IsRoot, eval_map, ← aeval_def]; exact hGcl
  have hr2 : ((H.map PadicInt.toZMod).map ψ).IsRoot d := by
    rw [IsRoot, eval_map, ← aeval_def]; exact hHcl
  obtain ⟨q1, hq1⟩ := dvd_iff_isRoot.mpr hr1
  obtain ⟨q2, hq2⟩ := dvd_iff_isRoot.mpr hr2
  have hfac : (X ^ N - 1 : (PadicComplexUnitBall₃.UnitBallResidueField l)[X]) = (X - C d) ^ 2 * (q1 * q2) := by
    rw [← hprod, hq1, hq2]; ring
  have hder := congrArg (fun p => eval d (derivative p)) hfac
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, derivative_pow,
    derivative_X, derivative_C, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
    zero_pow two_ne_zero, zero_mul, mul_zero, add_zero, zero_add, eval_natCast] at hder
  rw [eval_one, mul_one, mul_one, show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_zero, zero_mul] at hder
  have hN0 : (N : PadicComplexUnitBall₃.UnitBallResidueField l) = 0 := by
    rcases mul_eq_zero.mp hder with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ hd0)
  exact hlN ((CharP.cast_eq_zero_iff (PadicComplexUnitBall₃.UnitBallResidueField l) l N).mp hN0)

end PadicSections.G.ArtinSchreierPicard.RootOfUnityConjugate
