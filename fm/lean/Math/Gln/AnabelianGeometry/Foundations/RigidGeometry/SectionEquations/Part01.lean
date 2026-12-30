import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.ConstantSystem
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem coeff_ex_generator_neg_eq_ite (q : ℕ) (e : {e : Fin (r' + 1) × Fin q // ((e.1, (e.2 : ℕ)) : PolarIndex r') ∉ S'.D.Γ}) (o : PoleGeneratorIndex S'.D q) :
    S'.C.co (X'.ex (PoleGenerator X' q o)) e.1.1 (-((e.1.2 : ℕ) + 1 : ℕ)) = if o = some e then 1 else 0 := by
  cases o with
  | none =>
    rw [coeff_expansion_poleGenerator_none]
    have hne : (-((e.1.2 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne]
    simp
  | some e' =>
    rw [coeff_expansion_poleGenerator_some]
    have hp := (S'.D.ec (e'.1.1, e'.1.2)).2.2.1 (e.1.1, e.1.2) e.2 e'.2
    simp only [po] at hp
    have hc : (S'.D.a (e'.1.1, (e'.1.2 : ℕ)) e.1.1 (-((e.1.2 : ℕ) + 1 : ℕ)) : ℂ_[l]) =
        ((if ((e.1.1, (e.1.2 : ℕ)) : PolarIndex r') = ((e'.1.1, (e'.1.2 : ℕ)) : PolarIndex r') then 1 else 0 : IntegerSubring₃ k) : ℂ_[l]) := by
      rw [← hp]; push_cast; rfl
    rw [hc]
    by_cases h' : e' = e
    · subst h'; simp
    · have : ¬ (((e.1.1, (e.1.2 : ℕ)) : PolarIndex r') = ((e'.1.1, (e'.1.2 : ℕ)) : PolarIndex r')) := by
        intro hh; apply h'; apply Subtype.ext; apply Prod.ext
        · exact (congrArg Prod.fst hh).symm
        · exact Fin.ext (congrArg Prod.snd hh).symm
      simp [this, h']

theorem coeff_sW_eq_sum (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (j : Fin (r' + 1)) (n : ℤ) :
    W.C.co (SeriesGeneratorCombination X' W q v) j n = ∑ p, v p * S.C.c (S'.C.co (X'.ex (PoleGenerator X' q p)) j n) := by
  simp only [SeriesGeneratorCombination, map_sum, Finset.sum_apply, coeff_const_mul_section]
  exact Finset.sum_congr rfl (fun p _ => by rw [W.ok.2])

theorem eq_zero_of_sW_eq_zero (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (hv : SeriesGeneratorCombination X' W q v = 0) : v = 0 := by
  have hco : ∀ j n, ∑ p, v p * S.C.c (S'.C.co (X'.ex (PoleGenerator X' q p)) j n) = 0 := by
    intro j n; rw [← coeff_sW_eq_sum, hv, map_zero]; rfl
  have hs : ∀ e, v (some e) = 0 := by
    intro e
    have h := hco e.1.1 (-((e.1.2 : ℕ) + 1 : ℕ))
    simp only [coeff_ex_generator_neg_eq_ite] at h
    rw [Finset.sum_eq_single (some e)] at h
    · simpa using h
    · intro o _ ho; simp [ho]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  funext o
  cases o with
  | some e => exact hs e
  | none =>
    have h := hco 0 0
    rw [Fintype.sum_option, coeff_expansion_poleGenerator_none] at h
    simp only [hs, zero_mul, Finset.sum_const_zero, add_zero, if_true, map_one, mul_one] at h
    exact h

theorem seriesCombinationFree_holds : SeriesCombinationFree := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T _ _ d t u ν _ n q G0 _ _ v _ hv
  exact eq_zero_of_sW_eq_zero X' W q v hv
end G
end PadicSections.G.LocalCurveModels.Q
