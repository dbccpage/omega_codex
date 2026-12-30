import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.Statement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FiniteOverTateAlgebra.PolynomialInverse
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.SpanningFamily
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.LeadingCoefficient
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ)

def IntegralConstantEmbedding : b.O →+* ℂ_[l] := b.j.comp b.O.subtype

theorem norm_integralConstantEmbedding_le_one (c : b.O) : ‖IntegralConstantEmbedding b c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2

theorem isAlgebraic_j (c : Ω) : IsAlgebraic ℚ_[l] (b.j c) := (b.ok.2.2.2 _).1 ⟨c, rfl⟩

theorem norm_integralConstantEmbedding_lt_one {c : b.O} (h : b.r c = 0) : ‖IntegralConstantEmbedding b c‖ < 1 := by
  by_contra hc
  have heq : ‖b.j (c : Ω)‖ = 1 := le_antisymm (norm_integralConstantEmbedding_le_one b c) (not_lt.1 hc)
  have hc0 : (c : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at heq; exact zero_ne_one heq
  have hinv : (c : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, heq, inv_one])
  have hu : IsUnit c := ⟨⟨c, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hc0), Subtype.ext (inv_mul_cancel₀ hc0)⟩, rfl⟩
  have := hu.map b.r
  rw [h] at this
  exact not_isUnit_zero this

theorem norm_coeff_map_lt_one_of_map_eq_one (d : Polynomial b.O) (hd : d.map b.r = 1) :
    ‖(d.map (IntegralConstantEmbedding b)).coeff 0 - 1‖ < 1 ∧ ∀ n, 1 ≤ n → ‖(d.map (IntegralConstantEmbedding b)).coeff n‖ < 1 := by
  have hc : ∀ n, b.r (d.coeff n) = (1 : Polynomial κ).coeff n := fun n => by rw [← hd, Polynomial.coeff_map]
  refine ⟨?_, fun n hn => ?_⟩
  · have h0 : b.r (d.coeff 0 - 1) = 0 := by rw [map_sub, hc 0, map_one, Polynomial.coeff_one_zero, sub_self]
    have := norm_integralConstantEmbedding_lt_one b h0
    rwa [map_sub, map_one, ← Polynomial.coeff_map] at this
  · have h0 : b.r (d.coeff n) = 0 := by rw [hc n, Polynomial.coeff_one, if_neg (by omega)]
    rw [Polynomial.coeff_map]; exact norm_integralConstantEmbedding_lt_one b h0
end

theorem exists_finite_extension_mem_of_isAlgebraic {l : ℕ} [Fact l.Prime] (S : Finset ℂ_[l]) (hS : ∀ x ∈ S, IsAlgebraic ℚ_[l] x) :
    ∃ k₀ : FinitePadicSubfield l, ∀ x ∈ S, x ∈ k₀.1 :=
  ⟨⟨IntermediateField.adjoin ℚ_[l] (S : Set ℂ_[l]),
    IntermediateField.finiteDimensional_adjoin (fun x hx => (hS x hx).isIntegral)⟩,
    fun x hx => IntermediateField.subset_adjoin _ _ hx⟩

theorem tendsto_coeff_coe_polynomial_zero {l : ℕ} [Fact l.Prime] (P : Polynomial ℂ_[l]) :
    Tendsto (fun n => PowerSeries.coeff n (P : PowerSeries ℂ_[l])) atTop (nhds 0) := by
  refine (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' ?_
  filter_upwards [eventually_gt_atTop P.natDegree] with n hn
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn]

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F}
  {C : PolarGapLaurentChart D ℂ_[l] K} (X : ModelInDiscsAtInfinity M τ C)

theorem ex_algebraMap₂ (c : Ω) : X.ex (algebraMap Ω F c) = C.c (b.j c) := X.xp.1 c

theorem ex_eval_polynomial (P : Polynomial b.O) (u : F) :
    X.ex (P.eval₂ (ArtinSchreierPicard.up b.O) u) = (P.map (IntegralConstantEmbedding b)).eval₂ C.c (X.ex u) := by
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  congr 1
  ext c
  simp [ArtinSchreierPicard.up, IntegralConstantEmbedding, ex_algebraMap₂]

theorem norm_ex_le_one_of_mem {a : F} (ha : ∀ i, a ∈ M.V i) : ‖X.ex a‖ ≤ 1 :=
  (C.nr _ 1 zero_le_one).2 fun j n => ((X.xp.2.2 a).2.2.2 j).1.1 (ha _) n

theorem norm_ex_t_le_one : ‖X.ex M.t‖ ≤ 1 := norm_ex_le_one_of_mem X fun i => (parameter_and_inv_mem_gaussValuation M i).1

theorem isAlgebraic_coeff_map (q : Polynomial b.O) (n : ℕ) : IsAlgebraic ℚ_[l] ((q.map (IntegralConstantEmbedding b)).coeff n) := by
  rw [Polynomial.coeff_map]; exact isAlgebraic_j b _

theorem tateSeriesEval_one (z : K) : TateSeriesEval C.toLr z (fun n => PowerSeries.coeff n (1 : PowerSeries ℂ_[l])) = 1 := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have : (fun n => PowerSeries.coeff n (1 : PowerSeries ℂ_[l])) = fun n => (1 : Polynomial ℂ_[l]).coeff n := by
    funext n; rw [← Polynomial.coeff_coe, Polynomial.coe_one]
  rw [this, tateSeriesEval_coeff_polynomial, Polynomial.eval₂_one]

theorem series_eval_polynomial_eq_ex (q : Polynomial b.O) (u : F) :
    TateSeriesEval C.toLr (X.ex u) (fun n => PowerSeries.coeff n ((q.map (IntegralConstantEmbedding b) : Polynomial ℂ_[l]) : PowerSeries ℂ_[l])) =
      X.ex (q.eval₂ (ArtinSchreierPicard.up b.O) u) := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  simp_rw [Polynomial.coeff_coe]
  rw [tateSeriesEval_coeff_polynomial, ex_eval_polynomial]

theorem integral_eq_sum_tateSeriesEval_mul {N : ℕ} {e : Fin N → F}
    (hrep : ∀ a ∈ IntegralOverChart b M.t, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) M.t * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) M.t * e s)
    {a : F} (ha : a ∈ IntegralOverChart b M.t) :
    ∃ (h : Fin N → PowerSeries ℂ_[l]) (k₀ : FinitePadicSubfield l), (∀ s n, PowerSeries.coeff n (h s) ∈ k₀.1) ∧
      (∀ s n, ‖PowerSeries.coeff n (h s)‖ ≤ 1) ∧ (∀ s, Tendsto (fun n => PowerSeries.coeff n (h s)) atTop (nhds 0)) ∧
      X.ex a = ∑ s, TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n (h s)) * X.ex (e s) := by
  haveI : IsUltrametricDist K := C.um.1
  haveI : CompleteSpace K := C.um.2.1
  have h1K : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hz := norm_ex_t_le_one X
  obtain ⟨p, d, hd, hpd⟩ := hrep a ha
  set jO := IntegralConstantEmbedding b with hjO
  set Dj := d.map jO with hDj
  set Pj : Fin N → Polynomial ℂ_[l] := fun s => (p s).map jO with hPj
  set S : Finset ℂ_[l] := Dj.coeffs ∪ Finset.univ.biUnion (fun s => (Pj s).coeffs) with hS
  have hSa : ∀ x ∈ S, IsAlgebraic ℚ_[l] x := by
    intro x hx
    rw [hS, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨s, -, hx⟩
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx; exact isAlgebraic_coeff_map d n
    · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx; exact isAlgebraic_coeff_map (p s) n
  obtain ⟨k₀, hk₀⟩ := exists_finite_extension_mem_of_isAlgebraic S hSa
  have hDk : ∀ n, Dj.coeff n ∈ k₀.1 := fun n => by
    by_cases h0 : Dj.coeff n = 0
    · rw [h0]; exact zero_mem _
    · exact hk₀ _ (Finset.mem_union_left _ (Polynomial.coeff_mem_coeffs h0))
  have hPk : ∀ s n, (Pj s).coeff n ∈ k₀.1 := fun s n => by
    by_cases h0 : (Pj s).coeff n = 0
    · rw [h0]; exact zero_mem _
    · exact hk₀ _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩))
  obtain ⟨hdh0, hdhn⟩ := norm_coeff_map_lt_one_of_map_eq_one b d hd
  obtain ⟨hinv1, hinvk, hinvb, hinvt⟩ := inv_polynomial_coeff_mem_and_tendsto_zero k₀.1 Dj hDk hdh0 hdhn
  set u : PowerSeries ℂ_[l] := (Dj : PowerSeries ℂ_[l])⁻¹ with hu
  have hPb : ∀ s n, ‖PowerSeries.coeff n ((Pj s : Polynomial ℂ_[l]) : PowerSeries ℂ_[l])‖ ≤ 1 := fun s n => by
    rw [Polynomial.coeff_coe, hPj, Polynomial.coeff_map]; exact norm_integralConstantEmbedding_le_one b _
  refine ⟨fun s => u * (Pj s : PowerSeries ℂ_[l]), k₀, fun s n => ?_, fun s n => ?_, fun s => ?_, ?_⟩
  · exact coeff_mul_mem_field k₀ hinvk (fun n => by rw [Polynomial.coeff_coe]; exact hPk s n) n
  · simpa using norm_coeff_mul_le₂ zero_le_one zero_le_one hinvb (hPb s) n
  · exact tendsto_coeff_mul_zero hinvt (tendsto_coeff_coe_polynomial_zero _)
  have hT1 : TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n u) *
      TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n (Dj : PowerSeries ℂ_[l])) = 1 := by
    rw [tateSeriesEval_mul C.toLr h1K hz hinvt (tendsto_coeff_coe_polynomial_zero _), mul_comm u, hu, hinv1, tateSeriesEval_one]
  have hTD := series_eval_polynomial_eq_ex X d M.t
  calc X.ex a = TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n u) *
        TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n (Dj : PowerSeries ℂ_[l])) * X.ex a := by
          rw [hT1, one_mul]
    _ = TateSeriesEval C.toLr (X.ex M.t) (fun n => PowerSeries.coeff n u) *
        ∑ s, X.ex ((p s).eval₂ (ArtinSchreierPicard.up b.O) M.t) * X.ex (e s) := by
          rw [mul_assoc, hTD, ← map_mul, hpd, map_sum]
          simp only [map_mul]
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← series_eval_polynomial_eq_ex X (p s) M.t, ← mul_assoc,
            tateSeriesEval_mul C.toLr h1K hz hinvt (tendsto_coeff_coe_polynomial_zero _)]
end
end PadicSections.G.LocalCurveModels
