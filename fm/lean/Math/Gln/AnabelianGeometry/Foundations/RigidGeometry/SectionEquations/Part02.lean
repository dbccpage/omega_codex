import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem a_const_mul_eq_const_mul_a (hL3 : L3) {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (s : S) (x : K) : C.a (C.c s * x) = C.c s * C.a x := by
  have hc : Continuous (AddMonoidHom.mulLeft s) := by
    show Continuous fun y => s * y
    exact continuous_const.mul continuous_id
  have := ((hL3 r O S K D C).2.2.2 S K C (AddMonoidHom.mulLeft s) (fun y => C.c s * y) hc
    (fun c s' => by simp only [AddMonoidHom.coe_mulLeft]; ring) (fun x j i => coeff_const_mul_section C.toLr s x j i) x).1
  exact this.symm

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem sW_mul_eq_sum_generatorSourceSeries (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (z : W.K) :
    SeriesGeneratorCombination X' W q v * z = ∑ p, W.C.c (v p) * (GeneratorSourceSeries X' W q p * z) := by
  simp only [SeriesGeneratorCombination, GeneratorSourceSeries, Finset.sum_mul, mul_assoc]

theorem coeff_sW_mul_eq_sum (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (z : W.K) (j : Fin (r' + 1)) (m : ℤ) :
    W.C.co (SeriesGeneratorCombination X' W q v * z) j m = ∑ p, v p * W.C.co (GeneratorSourceSeries X' W q p * z) j m := by
  rw [sW_mul_eq_sum_generatorSourceSeries]
  simp only [map_sum, Finset.sum_apply, coeff_const_mul_section]

theorem coeff_sW_mul_sub_a_eq_sum (hL3 : L3) (W : DoubleSeries S S') (q : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) (z : W.K) (j : Fin (r' + 1)) (m : ℤ) :
    W.C.co (SeriesGeneratorCombination X' W q v * z - W.C.a (SeriesGeneratorCombination X' W q v * z)) j m =
      ∑ p, v p * W.C.co (GeneratorSourceSeries X' W q p * z - W.C.a (GeneratorSourceSeries X' W q p * z)) j m := by
  rw [sW_mul_eq_sum_generatorSourceSeries, map_sum]
  simp only [a_const_mul_eq_const_mul_a hL3, ← Finset.sum_sub_distrib, ← mul_sub, map_sum, Finset.sum_apply, coeff_const_mul_section]

theorem doubleSeries_mem_A_iff_coeff_sub_eq_zero (W : DoubleSeries S S') (x : W.K) : x ∈ W.C.A ↔ ∀ j m, W.C.co (x - W.C.a x) j m = 0 := by
  rw [(W.C.toCe.sp x).2.2.2.1]
  constructor
  · intro h j m; rw [h, sub_self, map_zero]; rfl
  · intro h
    have : x - W.C.a x = 0 := laurent_ext_coeff W.C.toLr (fun j m => by rw [h j m, map_zero]; rfl)
    exact (sub_eq_zero.mp this).symm

theorem seriesCombination_section_iff_rows_eq_zero (hL3 : L3) (W : DoubleSeries S S') (q : ℕ) {d : ℕ} (t : Fin (d + 1) → W.K) (u : W.K) (n : ℕ) (v : PoleGeneratorIndex S'.D q → S.K) :
    IsTwistedSectionAtLevel W.C t u n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∑ p, e p * v p = 0 := by
  simp only [IsTwistedSectionAtLevel]
  rw [(W.C.ft _).2.1]
  constructor
  · rintro ⟨hA, hB⟩ e he
    rcases he with ⟨i, j, m, rfl⟩ | ⟨j, m, rfl⟩
    · have := (doubleSeries_mem_A_iff_coeff_sub_eq_zero W _).mp (hA i) j m
      rw [coeff_sW_mul_sub_a_eq_sum X' hL3] at this
      rw [← this]; exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    · have := congrFun hB (j, m)
      simp only [po, Pi.zero_apply, mul_assoc, coeff_sW_mul_eq_sum] at this
      rw [← this]; exact Finset.sum_congr rfl (fun p _ => by simp only [po, mul_assoc]; ring)
  · intro h
    refine ⟨fun i => (doubleSeries_mem_A_iff_coeff_sub_eq_zero W _).mpr (fun j m => ?_), ?_⟩
    · rw [coeff_sW_mul_sub_a_eq_sum X' hL3, ← h _ (Or.inl ⟨i, j, m, rfl⟩)]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    · funext pp
      have := h _ (Or.inr ⟨pp.1, pp.2, rfl⟩)
      simp only [po, Pi.zero_apply, mul_assoc, coeff_sW_mul_eq_sum]
      rw [← this]; exact Finset.sum_congr rfl (fun p _ => by simp only [po, mul_assoc]; ring)

theorem sectionModuleIsRowSystem_holds (hL3 : L3) : SectionModuleIsRowSystem := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T _ _ d t u ν _ n q G0 _ _ v _
  exact seriesCombination_section_iff_rows_eq_zero X' hL3 W q t u n v
end G
end PadicSections.G.LocalCurveModels.Q
