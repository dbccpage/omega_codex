import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.ConjugateSymmetry
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

theorem mono_add (a : P.P → ℂ) (μ ν : P.P →₀ ℕ) : mono a (μ + ν) = mono a μ * mono a ν :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_zero (a : P.P → ℂ) : mono a 0 = 1 := Finsupp.prod_zero_index

theorem mono_mul (a b : P.P → ℂ) (μ : P.P →₀ ℕ) : mono (fun p => a p * b p) μ = mono a μ * mono b μ := by
  simp only [mono, mul_pow]; exact Finsupp.prod_mul

theorem mono_conj (a : P.P → ℂ) (μ : P.P →₀ ℕ) : mono (fun p => conj (a p)) μ = conj (mono a μ) := by
  simp only [mono, Finsupp.prod, map_prod, map_pow]

theorem mono_st (a : P.P → ℂ) (μ : P.P →₀ ℕ) : mono (st a) μ = conj (mono a (monomialCompBar μ)) := by
  rw [mono_mbar_eq_mono_comp_bar, ← mono_conj]; rfl

theorem len_add (μ ν : P.P →₀ ℕ) : len (μ + ν) = len μ * len ν :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

def monomialMoment {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → P.P → ℂ) (μ : P.P →₀ ℕ) : ℂ :=
  ∫ u, G u * mono (a u) μ ∂m

theorem mom_mul_mono_eq_mom_add {U : Type} [MeasurableSpace U] (m : Measure U) (G : U → ℂ) (a : U → P.P → ℂ) (ν κ : P.P →₀ ℕ) :
    monomialMoment m (fun u => G u * mono (a u) ν) a κ = monomialMoment m G a (ν + κ) := by
  unfold monomialMoment; congr 1; funext u; rw [mono_add]; ring

theorem intS_apply_eq_sum_monomialMoment {X U : Type} [MeasurableSpace U] (Φ : MvPowerSeries P.P (X → ℂ)) (m : Measure U) (G : U → ℂ)
    (a : U → P.P → ℂ) (S : Finset (P.P →₀ ℕ)) (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0) (x : X) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral Φ m G a x = ∑ μ ∈ S, monomialMoment m G a μ * MvPowerSeries.coeff μ Φ x := by
  unfold ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [Finset.sum_apply]; rfl
  · intro μ hμ
    by_contra h
    apply hμ
    show (monomialMoment m G a μ) • MvPowerSeries.coeff μ Φ = 0
    rw [hS μ h, zero_smul]

theorem sum_mul_series (M : (P.P →₀ ℕ) → ℂ) (F E : MvPowerSeries P.P ℂ) (S : Finset (P.P →₀ ℕ))
    (hdown : ∀ μ ∈ S, ∀ κ ≤ μ, κ ∈ S) (hM : ∀ μ ∉ S, M μ = 0) :
    ∑ μ ∈ S, M μ * MvPowerSeries.coeff μ (F * E) =
      ∑ ν ∈ S, MvPowerSeries.coeff ν E * ∑ κ ∈ S, M (ν + κ) * MvPowerSeries.coeff κ F := by
  let g : (P.P →₀ ℕ) × (P.P →₀ ℕ) → ℂ := fun x =>
    M (x.2 + x.1) * (MvPowerSeries.coeff x.1 F * MvPowerSeries.coeff x.2 E)
  have h1 : ∑ μ ∈ S, M μ * MvPowerSeries.coeff μ (F * E) = ∑ x ∈ S.biUnion (fun μ => Finset.HasAntidiagonal.antidiagonal μ), g x := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      simp only [g]; rw [add_comm x.2, hx]
    · intro μ _ ν _ hμν
      refine Finset.disjoint_left.mpr fun x hx hx' => hμν ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
      rw [← hx, ← hx']
  have h2 : ∑ x ∈ S.biUnion (fun μ => Finset.HasAntidiagonal.antidiagonal μ), g x = ∑ x ∈ S ×ˢ S, g x := by
    refine Finset.sum_subset (fun x hx => ?_) fun x _ hx' => ?_
    · simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨μ, hμ, rfl⟩ := hx
      exact Finset.mem_product.mpr ⟨hdown _ hμ _ le_self_add, hdown _ hμ _ le_add_self⟩
    · have : x.2 + x.1 ∉ S := by
        intro h
        apply hx'
        simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨_, h, add_comm _ _⟩
      simp only [g, hM _ this, zero_mul]
  rw [h1, h2, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp only [g]; ring

theorem lin_sub {R : Type} [CommRing R] [Algebra ℂ R] (l b : P.P → R) :
    lin (fun p : P.P => l p - b p) = lin l + lin (fun p : P.P => -b p) := by
  ext μ
  show (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p - b p else 0) =
    (∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0) +
      ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then -b p else 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

theorem lin_coeff_zero {R : Type} [CommRing R] [Algebra ℂ R] (l : P.P → R) : MvPowerSeries.coeff 0 (lin l) = 0 := by
  show (∑ p ∈ (0 : P.P →₀ ℕ).support, (if (0 : P.P →₀ ℕ) = Finsupp.single p 1 then l p else 0)) = 0
  simp

theorem quad_coeff_zero {R : Type} [CommRing R] [Algebra ℂ R] : MvPowerSeries.coeff 0 (quad : MvPowerSeries P.P R) = 0 := by
  show (∑ p ∈ (0 : P.P →₀ ℕ).support,
    (if (0 : P.P →₀ ℕ) = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : R) else 0)) = 0
  simp

theorem quadraticExpSeries_sub (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {R : Type} [CommRing R] [Algebra ℂ R] (l b : P.P → R) :
    QuadraticExpSeries (fun p : P.P => l p - b p) = QuadraticExpSeries l * powerSeriesExp (lin (fun p : P.P => -b p)) := by
  unfold QuadraticExpSeries
  rw [lin_sub, show lin l + lin (fun p : P.P => -b p) - (1 / 2 : ℂ) • (quad : MvPowerSeries P.P R) =
    (lin l - (1 / 2 : ℂ) • (quad : MvPowerSeries P.P R)) + lin (fun p : P.P => -b p) by abel]
  refine (hMexp P R).1 _ _ ?_ (lin_coeff_zero (P := P) (fun p : P.P => -b p))
  rw [map_sub, lin_coeff_zero (P := P) l, show MvPowerSeries.coeff 0 ((1 / 2 : ℂ) • (quad : MvPowerSeries P.P R)) =
    (1 / 2 : ℂ) • MvPowerSeries.coeff 0 quad from rfl, quad_coeff_zero (P := P), smul_zero, sub_zero]

theorem intS_sub_eq_sum_mono_mul_intS (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {X U : Type} [MeasurableSpace U] (l b : P.P → X → ℂ) (m : Measure U)
    (G : U → ℂ) (a : U → P.P → ℂ) (S : Finset (P.P →₀ ℕ)) (hdown : ∀ μ ∈ S, ∀ κ ≤ μ, κ ∈ S)
    (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0) (x : X) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p y => l p y - b p y) m G a x =
      ∑ ν ∈ S, ((fact ν : ℂ)⁻¹ * mono (fun p => -b p x) ν) *
        ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries l) m (fun u => G u * mono (a u) ν) a x := by
  have hev : ∀ (l' : P.P → X → ℂ) μ, MvPowerSeries.coeff μ (QuadraticExpSeries l') x = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l' p x) :=
    fun l' μ => (hMexp P (X → ℂ)).2.2.2.2 X l' μ x
  rw [intS_apply_eq_sum_monomialMoment _ m G a S hS x]
  simp only [hev]
  rw [show (QuadraticExpSeries fun p => l p x - b p x) = QuadraticExpSeries (fun p => l p x) * powerSeriesExp (lin (fun p : P.P => -b p x)) from
    quadraticExpSeries_sub hMexp (fun p => l p x) (fun p => b p x)]
  rw [sum_mul_series _ _ _ S hdown hS]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(hMexp P ℂ).2.2.2.1, smul_eq_mul]
  congr 1
  rw [intS_apply_eq_sum_monomialMoment _ m _ a S (fun κ hκ => by
      rw [mom_mul_mono_eq_mom_add]; exact hS _ fun h => hκ (hdown _ h _ le_add_self)) x]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [mom_mul_mono_eq_mom_add, hev]

theorem conj_intS (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {X U : Type} [MeasurableSpace U] (l : P.P → X → ℂ)
    (hl : ∀ p y, l (bar p) y = conj (l p y)) (m : Measure U) (G : U → ℂ) (a : U → P.P → ℂ) (S : Finset (P.P →₀ ℕ))
    (hS : ∀ μ ∉ S, monomialMoment m G a μ = 0) (hSb : ∀ μ ∈ S, monomialCompBar μ ∈ S) (x : X) :
    conj (ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries l) m G a x) = ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries l) m (fun u => conj (G u)) (fun u => st (a u)) x := by
  have hev : ∀ μ, MvPowerSeries.coeff μ (QuadraticExpSeries l) x = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => l p x) :=
    fun μ => (hMexp P (X → ℂ)).2.2.2.2 X l μ x
  have hm : ∀ μ, monomialMoment m (fun u => conj (G u)) (fun u => st (a u)) μ = conj (monomialMoment m G a (monomialCompBar μ)) := by
    intro μ
    unfold monomialMoment
    rw [← integral_conj]
    congr 1; funext u
    rw [mono_st, map_mul]
  rw [intS_apply_eq_sum_monomialMoment _ m G a S hS x, intS_apply_eq_sum_monomialMoment _ m _ _ S (fun μ hμ => by
      rw [hm, hS (monomialCompBar μ) (fun h => hμ (by simpa [mbar_mbar_eq_self] using hSb _ h)), map_zero]) x]
  rw [map_sum]
  refine Finset.sum_nbij' monomialCompBar monomialCompBar (fun μ hμ => hSb μ hμ) (fun μ hμ => hSb μ hμ) (fun μ _ => mbar_mbar_eq_self μ)
    (fun μ _ => mbar_mbar_eq_self μ) fun μ _ => ?_
  rw [hm, mbar_mbar_eq_self, map_mul, hev, hev, coeff_mbar_quadraticExpSeries _ (fun p => hl p x)]

theorem intS_sub_weight {X U : Type} [MeasurableSpace U] (Φ : MvPowerSeries P.P (X → ℂ)) (m : Measure U) (G₁ G₂ : U → ℂ)
    (a : U → P.P → ℂ) (S : Finset (P.P →₀ ℕ)) (h₁ : ∀ μ ∉ S, monomialMoment m G₁ a μ = 0) (h₂ : ∀ μ ∉ S, monomialMoment m G₂ a μ = 0)
    (i₁ : ∀ μ, Integrable (fun u => G₁ u * mono (a u) μ) m) (i₂ : ∀ μ, Integrable (fun u => G₂ u * mono (a u) μ) m)
    (x : X) :
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral Φ m (fun u => G₁ u - G₂ u) a x = ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral Φ m G₁ a x - ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral Φ m G₂ a x := by
  have hm : ∀ μ, monomialMoment m (fun u => G₁ u - G₂ u) a μ = monomialMoment m G₁ a μ - monomialMoment m G₂ a μ := by
    intro μ; unfold monomialMoment
    rw [← integral_sub (i₁ μ) (i₂ μ)]; congr 1; funext u; ring
  rw [intS_apply_eq_sum_monomialMoment _ m _ a S (fun μ hμ => by rw [hm, h₁ μ hμ, h₂ μ hμ, sub_zero]) x,
    intS_apply_eq_sum_monomialMoment _ m _ a S h₁ x, intS_apply_eq_sum_monomialMoment _ m _ a S h₂ x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hm]; ring

end ArtinGaloisProofs.A6Flat
