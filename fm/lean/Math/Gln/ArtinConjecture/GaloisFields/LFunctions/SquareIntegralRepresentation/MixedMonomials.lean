import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.CoefficientwiseIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

def dg (μ : P.P →₀ ℕ) : ℕ := μ.sum fun _ k => k

theorem dg_mbar_eq (μ : P.P →₀ ℕ) : dg (monomialCompBar μ) = dg μ := sum_exponents_mbar μ

theorem lin_add {R : Type} [CommRing R] [Algebra ℂ R] (x y : P.P → R) :
    lin (fun p : P.P => x p + y p) = lin x + lin y := by
  ext μ
  show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then x p + y p else 0) =
    (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then x p else 0) +
      ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then y p else 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

theorem bin (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (x y : P.P → ℂ) (ν : P.P →₀ ℕ) :
    (fact ν : ℂ)⁻¹ * mono (fun p => x p + y p) ν =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal ν, ((fact k.1 : ℂ)⁻¹ * mono x k.1) * ((fact k.2 : ℂ)⁻¹ * mono y k.2) := by
  have h := congrArg (MvPowerSeries.coeff ν)
    ((hMexp P ℂ).1 (lin x) (lin y) (lin_coeff_zero (P := P) x) (lin_coeff_zero (P := P) y))
  rw [← lin_add, (hMexp P ℂ).2.2.2.1, MvPowerSeries.coeff_mul, smul_eq_mul] at h
  rw [show mono (fun p => x p + y p) ν = ν.prod fun p k => (x p + y p) ^ k from rfl, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hMexp P ℂ).2.2.2.1, (hMexp P ℂ).2.2.2.1, smul_eq_mul, smul_eq_mul]; rfl

theorem mono_const (c : ℂ) (ν : P.P →₀ ℕ) : mono (fun _ => c) ν = c ^ dg ν := by
  unfold mono dg Finsupp.prod Finsupp.sum
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem mono_smul (c : ℂ) (x : P.P → ℂ) (ν : P.P →₀ ℕ) : mono (fun p => c * x p) ν = c ^ dg ν * mono x ν := by
  rw [mono_mul (fun _ => c) x, mono_const]

abbrev Shape (P : Places) := (P.P →₀ ℕ) × (P.P →₀ ℕ) × (P.P →₀ ℕ)

def mon (A Aφ Aψ : P.P → ℂ) (s : Shape P) : ℂ := mono A s.1 * mono Aφ s.2.1 * mono Aψ s.2.2

theorem mon_add (A Aφ Aψ : P.P → ℂ) (s s' : Shape P) : mon A Aφ Aψ (s + s') = mon A Aφ Aψ s * mon A Aφ Aψ s' := by
  unfold mon
  rw [show (s + s').1 = s.1 + s'.1 from rfl, show (s + s').2.1 = s.2.1 + s'.2.1 from rfl,
    show (s + s').2.2 = s.2.2 + s'.2.2 from rfl, mono_add, mono_add, mono_add]
  ring

theorem mon_zero (A Aφ Aψ : P.P → ℂ) : mon A Aφ Aψ 0 = 1 := by
  unfold mon
  rw [show (0 : Shape P).1 = 0 from rfl, show (0 : Shape P).2.1 = 0 from rfl, show (0 : Shape P).2.2 = 0 from rfl,
    mono_zero, mono_zero, mono_zero]; ring

theorem mon_first (A Aφ Aψ : P.P → ℂ) (κ : P.P →₀ ℕ) : mon A Aφ Aψ (κ, 0, 0) = mono A κ := by
  unfold mon; simp only [mono_zero, mul_one]

def bw (l₁ l₂ : ℂ) (κ : P.P →₀ ℕ) (k : (P.P →₀ ℕ) × (P.P →₀ ℕ)) : ℂ :=
  (fact κ : ℂ) * (fact k.1 : ℂ)⁻¹ * (fact k.2 : ℂ)⁻¹ * l₁ ^ dg k.1 * l₂ ^ dg k.2

theorem fact_ne (μ : P.P →₀ ℕ) : (fact μ : ℂ) ≠ 0 := by
  unfold fact Finsupp.prod
  rw [Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem pe (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (l₁ l₂ : ℂ) (κ : P.P →₀ ℕ) (A A' : P.P → ℂ) :
    mono (fun p => l₁ * A p + l₂ * st A' p) κ =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal κ, bw l₁ l₂ κ k * mono A k.1 * conj (mono A' (monomialCompBar k.2)) := by
  have h := bin hMexp (fun p => l₁ * A p) (fun p => l₂ * st A' p) κ
  have e : mono (fun p => l₁ * A p + l₂ * st A' p) κ = (fact κ : ℂ) * ((fact κ : ℂ)⁻¹ * mono (fun p => l₁ * A p + l₂ * st A' p) κ) := by
    rw [← mul_assoc, mul_inv_cancel₀ (fact_ne κ), one_mul]
  rw [e, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mono_smul, mono_smul, mono_st]
  unfold bw; ring

theorem int_conj {U : Type} [MeasurableSpace U] {m : Measure U} {g : U → ℂ} (h : Integrable g m) :
    Integrable (fun t => conj (g t)) m :=
  (LinearIsometryEquiv.integrable_comp_iff (L := Complex.conjLIE) (φ := g)).2 h

theorem int_prod_sum {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U'] (m : Measure U) (m' : Measure U')
    [SigmaFinite m] [SigmaFinite m'] (F : Finset ι) (c : ι → ℂ) (g : ι → U → ℂ) (g' : ι → U' → ℂ)
    (hg : ∀ e, Integrable (g e) m) (hg' : ∀ e, Integrable (g' e) m') :
    ∫ t, ∑ e ∈ F, c e * (g e t.1 * conj (g' e t.2)) ∂(m.prod m') =
      ∑ e ∈ F, c e * ((∫ t, g e t ∂m) * conj (∫ t, g' e t ∂m')) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, integral_prod_mul (fun t => g e t) (fun t => conj (g' e t)), integral_conj]
  · intro e _
    exact ((hg e).mul_prod (int_conj (hg' e))).const_mul (c e)

end ArtinGaloisProofs.A6Flat
