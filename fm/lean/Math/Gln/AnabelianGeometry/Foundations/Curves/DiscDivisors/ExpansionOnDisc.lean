import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.PointFactorProducts
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.ProductValuation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem mem_B_iff_coeff_neg_eq_zero {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) (x : K) :
    x ∈ C.B ↔ ∀ j, ∀ n < (0 : ℤ), C.co x j n = 0 := by
  rw [(C.ft x).2.1]
  constructor
  · intro h j n hn
    have := congrFun h (j, (-n - 1).toNat)
    simp only [po, Pi.zero_apply] at this
    have e : -(((-n - 1).toNat : ℕ) + 1 : ℤ) = n := by omega
    rwa [e] at this
  · intro h
    funext p
    exact h p.1 _ (by omega)

theorem monomial_mul_monomial_neg {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (ν : Fin (r + 1) → ℤ) : mo C ν * mo C (-ν) = 1 := by
  refine eq_of_laurent_coeff_eq C.toLr ?_
  funext j n
  rw [laurent_coeff_monomial_mul C.toLr j (ν j) (coeff_monomial_on_disc C ν j), coeff_monomial_on_disc C, laurent_coeff_one₂]
  simp only [Pi.neg_apply]
  exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem prod_discParameter_factors_ne_zero (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {N : ℕ} (zs : Fin N → Ω) (hzs : ∀ i, ‖b.j (zs i)‖ < 1) :
    ∏ i, (X.ta j - algebraMap Ω F (zs i)) * (X.ta j)⁻¹ ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact mul_ne_zero (isUnif_ne_zero₄ _ (X.pt j (zs i) (hzs i)).2.1) (inv_ne_zero (discParameter_ne_zero₂ X j))

theorem coeff_on_disc_eq_expansion (X : ModelInDiscsAtInfinity M τ C) {N : ℕ} (zs : Fin (r + 1) → Fin N → Ω) (hzs : ∀ j i, ‖b.j (zs j i)‖ < 1) (u : K) (ν : Fin (r + 1) → ℤ)
    (hu : u * ∏ j, ∏ i, C.pt j (b.j (zs j i)) = mo C ν) (s : F) (j : Fin (r + 1)) (e : ℤ) :
    C.co (X.ex s * u * mo C (fun _ => e)) j =
      C.co (X.ex (s * X.ta j ^ (ν j + e) * (∏ i, (X.ta j - algebraMap Ω F (zs j i)) * (X.ta j)⁻¹)⁻¹)) j := by
  set V := ∏ j, ∏ i, C.pt j (b.j (zs j i))
  set A := ∏ i, (X.ta j - algebraMap Ω F (zs j i)) * (X.ta j)⁻¹
  have hA : A ≠ 0 := prod_discParameter_factors_ne_zero X j (zs j) (hzs j)
  set w := u * mo C (-ν)
  have hw : V * w = 1 := by
    calc V * w = (u * V) * mo C (-ν) := by ring
      _ = 1 := by rw [hu, monomial_mul_monomial_neg]
  set a := s * X.ta j ^ (ν j + e) * A⁻¹
  have hxV : C.co (X.ex s * u * mo C (fun _ => e) * V) j = C.co (X.ex a * V) j := by
    have e1 : X.ex s * u * mo C (fun _ => e) * V = X.ex s * mo C ν * mo C (fun _ => e) := by rw [← hu]; ring
    have e2 : C.co (mo C ν) j = C.co (X.ex (X.ta j ^ ν j)) j := by rw [coeff_monomial_on_disc, coeff_expansion_discParameter_zpow]
    have e3 : C.co (mo C (fun _ => e)) j = C.co (X.ex (X.ta j ^ e)) j := by rw [coeff_monomial_on_disc, coeff_expansion_discParameter_zpow]
    have e4 : X.ex s * X.ex (X.ta j ^ ν j) * X.ex (X.ta j ^ e) = X.ex a * X.ex A := by
      rw [← map_mul, ← map_mul, ← map_mul]; congr 1
      simp only [a]; rw [zpow_add₀ (discParameter_ne_zero₂ X j)]; field_simp
    rw [e1, laurent_coeff_mul_congr C.toLr j (laurent_coeff_mul_congr C.toLr j rfl e2) e3, e4]
    exact laurent_coeff_mul_congr C.toLr j rfl (coeff_prod_pointFactor_eq_expansion X zs j).symm
  calc C.co (X.ex s * u * mo C (fun _ => e)) j = C.co (X.ex s * u * mo C (fun _ => e) * V * w) j := by rw [mul_assoc _ V, hw, mul_one]
    _ = C.co (X.ex a * V * w) j := laurent_coeff_mul_congr C.toLr j hxV rfl
    _ = C.co (X.ex a) j := by rw [mul_assoc, hw, mul_one]

end PadicSections.G.LocalCurveModels.Q.DeL
