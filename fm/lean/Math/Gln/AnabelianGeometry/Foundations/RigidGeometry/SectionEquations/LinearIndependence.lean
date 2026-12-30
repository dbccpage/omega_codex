import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem coeff_const_mul_section {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (L.c s * x) j n = s * L.co x j n := by
  have h := L.mu (L.c s) x j n
  have h2 : HasSum (fun i => L.co (L.c s) j i * L.co x j (n - i)) (s * L.co x j n) := by
    convert hasSum_single (0 : ℤ) (fun i hi => by show L.co (L.c s) j i * L.co x j (n - i) = 0; rw [L.cs]; simp [hi]) using 1
    simp [L.cs]
  exact h.unique h2

theorem mem_field_of_mem_ob {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) {c : ℂ_[l]} (h : c ∈ IntegerSubring₃ k) : c ∈ k.1 := by
  have : IntegerSubring₃ k ≤ k.1.toSubalgebra.toSubring := Subring.closure_le.mpr (fun c hc => hc.1)
  exact this h

theorem exists_embedding_eq_of_mem_finiteExtension {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) {c : ℂ_[l]} (hc : c ∈ k.1) :
    ∃ w, b.j w = c := by
  have := k.2
  have h1 : IsAlgebraic ℚ_[l] (⟨c, hc⟩ : k.1) := Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ_[l] c := IntermediateField.isAlgebraic_iff.mp h1
  exact (b.ok.2.2.2 c).mpr h2

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem expansion_smul (v : Ω) (x : F') : X'.ex (v • x) = S'.C.c (b.j v) * X'.ex x := by
  rw [Algebra.smul_def, map_mul, X'.xp.1]

theorem coeff_ex_sv_eq_sum (q : ℕ) (v : PoleGeneratorIndex S'.D q → Ω) (j : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (X'.ex (GeneratorCombination X' q v)) j n = ∑ o, b.j (v o) * S'.C.co (X'.ex (PoleGenerator X' q o)) j n := by
  simp only [GeneratorCombination, map_sum, expansion_smul, Finset.sum_apply, coeff_const_mul_section]

theorem coeff_expansion_poleGenerator_none (q : ℕ) (j : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (X'.ex (PoleGenerator X' q none)) j n = if n = 0 then 1 else 0 := by
  simp only [PoleGenerator, Option.elim, map_one]
  exact co_one_apply_eq_ite S'.C.toLr j n

theorem coeff_expansion_poleGenerator_some (q : ℕ) (e : {e : Fin (r' + 1) × Fin q // ((e.1, (e.2 : ℕ)) : PolarIndex r') ∉ S'.D.Γ}) (j : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (X'.ex (PoleGenerator X' q (some e))) j n = (S'.D.a (e.1.1, e.1.2) j n : ℂ_[l]) := by
  simp only [PoleGenerator, Option.elim]
  rw [X'.xp.2.1]

theorem linearIndependent_sectionGenerators (q : ℕ) : LinearIndependent Ω (PoleGenerator X' q) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hco : ∀ j n, ∑ o, b.j (v o) * S'.C.co (X'.ex (PoleGenerator X' q o)) j n = 0 := by
    intro j n
    rw [← coeff_ex_sv_eq_sum]
    have : GeneratorCombination X' q v = 0 := hv
    simp [this]
  have hs : ∀ e, v (some e) = 0 := by
    intro e
    have h := hco e.1.1 (-((e.1.2 : ℕ) + 1 : ℕ))
    rw [Fintype.sum_option, coeff_expansion_poleGenerator_none] at h
    have hne : (-((e.1.2 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [hne, if_false, mul_zero, zero_add] at h
    have h2 : ∀ e' : {e : Fin (r' + 1) × Fin q // ((e.1, (e.2 : ℕ)) : PolarIndex r') ∉ S'.D.Γ},
        b.j (v (some e')) * S'.C.co (X'.ex (PoleGenerator X' q (some e'))) e.1.1 (-((e.1.2 : ℕ) + 1 : ℕ)) =
          if e' = e then b.j (v (some e)) else 0 := by
      intro e'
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
    rw [Finset.sum_congr rfl (fun e' _ => h2 e'), Finset.sum_ite_eq' Finset.univ e] at h
    simp only [Finset.mem_univ, if_true] at h
    exact b.j.injective (by rw [h, map_zero])
  intro o
  cases o with
  | some e => exact hs e
  | none =>
    have : GeneratorCombination X' q v = 0 := hv
    simp only [GeneratorCombination, Fintype.sum_option, hs, zero_smul, Finset.sum_const_zero, add_zero, PoleGenerator, Option.elim] at this
    exact (smul_eq_zero.mp this).resolve_right one_ne_zero
end G
end PadicSections.G.LocalCurveModels.Q
