import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.GenusMonotone.AlgebraicResidues
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.IntegralOverGauss
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.PrimitiveRelation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdResA_inc {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (W W' : ValuationSubring L) (hle : W ≤ W')
    (hc : W'.comap (algebraMap K L) ≤ W.comap (algebraMap K L)) : W = W' := by
  classical
  refine le_antisymm hle ?_
  intro x hx'
  by_contra hx
  have hxv : 1 < W.valuation x := by
    rw [← W.valuation_le_one_iff] at hx; exact lt_of_not_ge hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxv
  have hy : W.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hxv
  have hy' : W'.valuation x⁻¹ = 1 := by
    have hxi : x⁻¹ ∈ W' := hle ((W.valuation_le_one_iff _).1 hy.le)
    exact GrdNineBIntB_unit W' (inv_ne_zero hx0) hxi (by rwa [inv_inv])
  obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x⁻¹
  obtain ⟨c, hc0, hcw, hcu⟩ := exists_content_normalize_coeff_valuation_one (W.comap (algebraMap K L)) p hp0
  set q := C c⁻¹ * p with hq
  have hunit : ∀ d : K, d ∈ W.comap (algebraMap K L) → d ≠ 0 → d⁻¹ ∈ W.comap (algebraMap K L) →
      W.valuation (algebraMap K L d) = 1 := fun d h1 h0 h2 =>
    GrdNineBIntB_unit W ((_root_.map_ne_zero _).2 h0) h1 (by rw [← map_inv₀]; exact h2)
  have hval1 : ∀ d : K, (W.comap (algebraMap K L)).valuation d = 1 →
      W.valuation (algebraMap K L d) = 1 := by
    intro d hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have hdm : d ∈ W.comap (algebraMap K L) := ((W.comap _).valuation_le_one_iff _).1 hd.le
    refine hunit d hdm hd0 (((W.comap _).valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, hd, inv_one]
  apply GrdDataExIncB_core W W' hle x⁻¹ hy hy' q.natDegree (fun i => algebraMap K L (q.coeff i))
  · have h1 : aeval x⁻¹ q = 0 := by simp [hq, hpy]
    rw [aeval_eq_sum_range] at h1
    simpa [Algebra.smul_def] using h1
  · intro i; exact (W.valuation_le_one_iff _).2 (hcw i)
  · intro i
    by_cases h0 : q.coeff i = 0
    · right; rw [h0, map_zero, map_zero]; exact zero_lt_one
    by_cases hi : (q.coeff i)⁻¹ ∈ W.comap (algebraMap K L)
    · left; exact hunit _ (hcw i) h0 hi
    · right
      apply (valuation_lt_one_iff_mem_and_imp_inv_notMem W' _).2
      refine ⟨hle (hcw i), fun _ hinv => hi (hc ?_)⟩
      show algebraMap K L (q.coeff i)⁻¹ ∈ W'
      rw [map_inv₀]; exact hinv
  · obtain ⟨n, hn⟩ := hcu
    have hn0 : q.coeff n ≠ 0 := by intro h; rw [h, map_zero] at hn; exact zero_ne_one hn
    exact ⟨n, le_natDegree_of_ne_zero hn0, hval1 _ hn⟩

theorem GrdResA_int {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (W : ValuationSubring L) (x : L) (hx : ∀ σ : L ≃ₐ[K] L, σ x ∈ W) :
    ∃ p : K[X], p.Monic ∧ (∀ n, p.coeff n ∈ W.comap (algebraMap K L)) ∧ aeval x p = 0 := by
  classical
  have hinv : Algebra.IsInvariant K L (L ≃ₐ[K] L) := by
    refine ⟨fun b hb => ?_⟩
    have h := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp (inferInstance : IsGalois K L)
    have hb' : b ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rintro ⟨g, -⟩; exact hb g
    rw [h, IntermediateField.mem_bot] at hb'
    exact hb'
  haveI := hinv
  have hl := Algebra.IsInvariant.charpoly_mem_lifts (A := K) (B := L) (G := L ≃ₐ[K] L) x
  obtain ⟨p, hpmap, -, hpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl
    (MulSemiringAction.monic_charpoly (L ≃ₐ[K] L) x)
  refine ⟨p, hpm, fun n => ?_, ?_⟩
  · have hW : MulSemiringAction.charpoly (L ≃ₐ[K] L) x ∈ Polynomial.lifts W.subtype := by
      rw [MulSemiringAction.charpoly_eq]
      refine prod_mem (fun σ _ => ?_)
      exact ⟨X - C ⟨σ • x, hx σ⟩, by simp [AlgEquiv.smul_def]⟩
    obtain ⟨r, hr⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hW n
    show algebraMap K L (p.coeff n) ∈ W
    rw [← coeff_map, hpmap, ← hr]; exact r.2
  · rw [aeval_def, ← eval_map, hpmap]; exact MulSemiringAction.eval_charpoly _ x
