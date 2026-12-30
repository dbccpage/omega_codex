import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.LinearIndependence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LineTransfer
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem coeff_mul_monomial_const (x : S'.K) (m : ℕ) (j : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (x * mo S'.C (fun _ => (m : ℤ))) j n = S'.C.co x j (n - m) := by
  have hof : S'.C.co (mo S'.C (fun _ => (m : ℤ))) = fun j => Pi.single (m : ℤ) 1 := by
    apply co_of_eq_of_bounded_of_tendsto S'.C.toLr
    · refine ⟨1, fun j i => ?_⟩
      by_cases h : i = m
      · subst h; simp
      · simp [h]
    · intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_lt_atBot (m : ℤ)] with i hi
      simp [hi.ne]
  have h := S'.C.mu x (mo S'.C (fun _ => (m : ℤ))) j n
  rw [hof] at h
  simp only at h
  have h2 : HasSum (fun i => S'.C.co x j i * (Pi.single (m : ℤ) (1 : ℂ_[l]) : ℤ → ℂ_[l]) (n - i)) (S'.C.co x j (n - m)) := by
    convert hasSum_single (n - m) (fun i hi => ?_) using 1
    · simp
    · have : n - i ≠ (m : ℤ) := fun h' => hi (by omega)
      simp [Pi.single_apply, this]
  exact h.unique h2

theorem poleBounded_iff_mem_A_and_coeff_eq_zero (m : ℕ) (x : F') :
    ExpansionIsSectionAtLevel X' m x ↔ X'.ex x ∈ S'.C.A ∧ ∀ j (n : ℕ), S'.C.co (X'.ex x) j (-((n + m + 1 : ℕ) : ℤ)) = 0 := by
  simp only [ExpansionIsSectionAtLevel, IsTwistedSectionAtLevel, Pi.one_apply, mul_one]
  have hB : X'.ex x * mo S'.C (fun _ => (m : ℤ)) ∈ S'.C.B ↔ ∀ j (n : ℕ), S'.C.co (X'.ex x) j (-((n + m + 1 : ℕ) : ℤ)) = 0 := by
    rw [(S'.C.ft _).2.1]
    constructor
    · intro h j n
      have := congrFun h (j, n)
      simp only [po, Pi.zero_apply, coeff_mul_monomial_const] at this
      convert this using 2; push_cast; ring
    · intro h
      funext p
      simp only [po, Pi.zero_apply, coeff_mul_monomial_const]
      convert h p.1 p.2 using 2; push_cast; ring
  rw [← hB]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1 0, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun _ => h1, h2⟩

theorem target_const_mem_A (s : ℂ_[l]) : S'.C.c s ∈ S'.C.A := by
  rw [(S'.C.ft _).1]
  intro j n
  have hpo : ∀ p : PolarIndex r', po (S'.C.co (S'.C.c s)) p = 0 := by
    intro p; simp only [po, S'.C.cs]; simp; omega
  simp only [hpo, zero_mul]
  convert hasSum_zero using 1
  simp only [S'.C.cs]
  by_cases h : n = 0 <;> simp [h]

theorem expansion_fn_mem_A_of_not_gap (p : PolarIndex r') (hp : p ∉ S'.D.Γ) : X'.ex (X'.fn p) ∈ S'.C.A := by
  rw [(S'.C.ft _).1]
  intro j n
  rw [X'.xp.2.1 p, X'.pl.2.1]
  have hpo : ∀ p', po (fun j n => (S'.D.a p j n : ℂ_[l])) p' = ((po (S'.D.a p) p' : IntegerSubring₃ k) : ℂ_[l]) := fun p' => rfl
  convert hasSum_single p (fun p' hp' => ?_) using 1
  · simp only [hpo, (S'.D.ec p).2.2.1 p hp hp, if_true, (S'.D.ec p).2.1]
    simp
  · rw [hpo]
    by_cases hΓ : p' ∈ S'.D.Γ
    · simp [(S'.D.ec p').1 hΓ]
    · simp [(S'.D.ec p).2.2.1 p' hΓ hp, hp']

theorem expansion_poleGenerator_mem_A (q : ℕ) (o : PoleGeneratorIndex S'.D q) : X'.ex (PoleGenerator X' q o) ∈ S'.C.A := by
  cases o with
  | none => simp only [PoleGenerator, Option.elim, map_one]; exact S'.C.A.one_mem
  | some e => exact expansion_fn_mem_A_of_not_gap X' _ e.2

theorem coeff_expansion_poleGenerator_mem_field (q : ℕ) (o : PoleGeneratorIndex S'.D q) (j : Fin (r' + 1)) (n : ℤ) : S'.C.co (X'.ex (PoleGenerator X' q o)) j n ∈ k.1 := by
  cases o with
  | none =>
    rw [coeff_expansion_poleGenerator_none]
    split_ifs
    · exact k.1.one_mem
    · exact k.1.zero_mem
  | some e =>
    rw [coeff_expansion_poleGenerator_some]
    exact mem_field_of_mem_ob k (S'.D.a _ j n).2

theorem ex_sv_mem_A (q : ℕ) (v : PoleGeneratorIndex S'.D q → Ω) : X'.ex (GeneratorCombination X' q v) ∈ S'.C.A := by
  simp only [GeneratorCombination, map_sum, expansion_smul]
  exact Subring.sum_mem _ (fun o _ => S'.C.A.mul_mem (target_const_mem_A (S' := S') _) (expansion_poleGenerator_mem_A X' q o))

theorem coeff_expansion_poleGenerator_eq_zero (q G0 : ℕ) (hG : ∀ p ∈ S'.D.Γ, p.2 < G0) (o : PoleGeneratorIndex S'.D q) (j : Fin (r' + 1)) (n : ℕ) :
    S'.C.co (X'.ex (PoleGenerator X' q o)) j (-((n + (q + G0) + 1 : ℕ) : ℤ)) = 0 := by
  cases o with
  | none =>
    rw [coeff_expansion_poleGenerator_none]
    have : (-((n + (q + G0) + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [if_neg this]
  | some e =>
    rw [coeff_expansion_poleGenerator_some]
    have hn : ((j, n + (q + G0)) : PolarIndex r') ∉ S'.D.Γ := fun h => by have := hG _ h; simp at this; omega
    have hne : ((j, n + (q + G0)) : PolarIndex r') ≠ ((e.1.1, (e.1.2 : ℕ)) : PolarIndex r') := by
      intro h; have := congrArg Prod.snd h; simp at this; have := e.1.2.2; omega
    have := (S'.D.ec ((e.1.1, (e.1.2 : ℕ)) : PolarIndex r')).2.2.1 _ hn e.2
    simp only [po, hne, if_false] at this
    have e2 : (-((n + (q + G0) + 1 : ℕ) : ℤ)) = -(((n + (q + G0) : ℕ) : ℤ) + 1) := by push_cast; ring
    rw [e2, this]; rfl

theorem generatorSpanPoleBound_holds : GeneratorSpanPoleBound := by
  intro l f r' _ k ρ R Ω κ _ _ _ P b S' F' _ _ M' τ' X' q G0 hG p
  rw [poleBounded_iff_mem_A_and_coeff_eq_zero]
  exact ⟨expansion_poleGenerator_mem_A X' q p, fun j n => coeff_expansion_poleGenerator_eq_zero X' q G0 hG p j n⟩

end G
end PadicSections.G.LocalCurveModels.Q
