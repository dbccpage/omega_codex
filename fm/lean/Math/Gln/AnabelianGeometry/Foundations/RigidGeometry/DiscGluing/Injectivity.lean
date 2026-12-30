import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.GenericRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.PoleOrders
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Gen
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem coeff_mul_monomial_eq_coeff_sub₂ (x : K) (ν : Fin (r + 1) → ℤ) (j : Fin (r + 1)) (n : ℤ) :
    C.co (x * mo C ν) j n = C.co x j (n - ν j) := by
  have hof : C.co (mo C ν) = fun j => Pi.single (ν j) 1 := by
    apply co_of_eq_of_bounded_of_tendsto C.toLr
    · refine ⟨1, fun j i => ?_⟩
      by_cases h : i = ν j
      · subst h; simpa using C.toLr.ul.2.2
      · simp [h]
    · intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_lt_atBot (ν j)] with i hi
      simp [hi.ne]
  have h := C.mu x (mo C ν) j n
  rw [hof] at h
  simp only at h
  have h2 : HasSum (fun i => C.co x j i * (Pi.single (ν j) (1 : S) : ℤ → S) (n - i)) (C.co x j (n - ν j)) := by
    convert hasSum_single (n - ν j) (fun i hi => ?_) using 1
    · simp
    · have : n - i ≠ ν j := fun h' => hi (by omega)
      simp [this]
  exact h.unique h2

theorem mul_monomial_mem_B_iff_coeff_eq_zero (x : K) (m : ℕ) :
    x * mo C (fun _ => (m : ℤ)) ∈ C.B ↔ ∀ j (n : ℕ), C.co x j (-((n + m + 1 : ℕ) : ℤ)) = 0 := by
  rw [(C.ft _).2.1]
  constructor
  · intro h j n
    have := congrFun h (j, n)
    simp only [po, Pi.zero_apply, coeff_mul_monomial_eq_coeff_sub₂] at this
    convert this using 2; push_cast; ring
  · intro h
    funext p
    simp only [po, Pi.zero_apply, coeff_mul_monomial_eq_coeff_sub₂]
    convert h p.1 p.2 using 2; push_cast; ring

theorem const_mem_cover_A (s : S) : C.c s ∈ C.A := by
  rw [(C.ft _).1]
  intro j n
  have hpo : ∀ p : PolarIndex r, po (C.co (C.c s)) p = 0 := by
    intro p; simp only [po, C.cs]; simp; omega
  simp only [hpo, zero_mul]
  convert hasSum_zero using 1
  simp only [C.cs]
  by_cases h : n = 0 <;> simp [h]

end Gen

section W
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'}
  (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S')

theorem coeff_baseChange_eq_const_coeff (x : S'.K) (j : Fin (r' + 1)) (i : ℤ) : W.C.co (W.ψ x) j i = S.C.c (S'.C.co x j i) :=
  W.ok.2 x j i

theorem continuous_const_series : Continuous (S.C.c : ℂ_[l] → S.K) := by
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).continuous (K := 1)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  refine (S.C.nr _ ‖x - y‖ (norm_nonneg _)).2 fun j i => ?_
  rw [S.C.cs]
  split_ifs <;> simp

include X' in
theorem baseChange_mem_A {x : S'.K} (hx : x ∈ S'.C.A) : W.ψ x ∈ W.C.A := by
  rw [(W.C.ft _).1]
  intro j n
  have h := ((S'.C.ft x).1.1 hx) j n
  have h2 := h.map S.C.c (continuous_const_series (S := S))
  convert h2 using 1
  · funext p
    simp only [Function.comp_apply, map_mul, po, coeff_baseChange_eq_const_coeff, W.ok.1, X'.pl.2.1, RingHom.comp_apply]
  · by_cases hn : n = 0 <;> simp [hn, coeff_baseChange_eq_const_coeff]

theorem seriesCombination_mem_A (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) : SeriesGeneratorCombination X' W q v ∈ W.C.A := by
  unfold SeriesGeneratorCombination
  exact Subring.sum_mem _ fun p _ => W.C.A.mul_mem (const_mem_cover_A W.C _) (baseChange_mem_A X' W (expansion_poleGenerator_mem_A X' q p))

theorem coeff_coeff_seriesCombination (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (j'' : Fin (r + 1)) (n'' : ℤ) (w : PoleGeneratorIndex S'.D q → Ω)
    (hw : ∀ p, b.j (w p) = S.C.co (v p) j'' n'') (j : Fin (r' + 1)) (i : ℤ) :
    S.C.co (W.C.co (SeriesGeneratorCombination X' W q v) j i) j'' n'' = S'.C.co (X'.ex (GeneratorCombination X' q w)) j i := by
  rw [coeff_ex_sv_eq_sum]
  simp only [SeriesGeneratorCombination, map_sum, Finset.sum_apply, coeff_const_mul_section W.C.toLr, coeff_baseChange_eq_const_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm, coeff_const_mul_section S.C.toLr, hw, mul_comm]

theorem exists_lift_coeff_of_mem_discSeriesRing {q : ℕ} (v : PoleGeneratorIndex S'.D q → S.K) (hv : ∀ p, v p ∈ RationalSeriesSubring₂ S) (j'' : Fin (r + 1)) (n'' : ℤ) :
    ∃ w : PoleGeneratorIndex S'.D q → Ω, ∀ p, b.j (w p) = S.C.co (v p) j'' n'' := by
  have h : ∀ p, ∃ c, b.j c = S.C.co (v p) j'' n'' := fun p => exists_embedding_eq_of_mem_finiteExtension b k ((mem_coeffSubringSeries _ _ _).1 (hv p) j'' n'')
  choose w hw using h
  exact ⟨w, hw⟩

theorem generatorCombination_inj {q : ℕ} {w w' : PoleGeneratorIndex S'.D q → Ω} (h : GeneratorCombination X' q w = GeneratorCombination X' q w') : w = w' := by
  have hli := (Fintype.linearIndependent_iff.1 (linearIndependent_sectionGenerators X' q)) (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext p; exact sub_eq_zero.1 (hli p)

end W
