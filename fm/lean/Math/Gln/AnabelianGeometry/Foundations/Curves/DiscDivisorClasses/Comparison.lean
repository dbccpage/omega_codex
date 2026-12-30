import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.DivisorFormula
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.ComparisonDivisor
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DivisionOffDiscs.Statement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DiscDivisorComparison
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem isClosed_finiteExtension₂ {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  have := k.2
  exact (k.1.toSubalgebra.toSubmodule).closed_of_finiteDimensional
theorem finiteExtension_directed {l : ℕ} [Fact l.Prime] (k₁ k₂ : FinitePadicSubfield l) : ∃ k₃ : FinitePadicSubfield l, k₁.1 ≤ k₃.1 ∧ k₂.1 ≤ k₃.1 := by
  have := k₁.2; have := k₂.2
  exact ⟨⟨k₁.1 ⊔ k₂.1, inferInstance⟩, le_sup_left, le_sup_right⟩
section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' d : ℕ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F'] [Algebra Ω F'] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
theorem J_ne [IsAlgClosed Ω] (X' : ModelInDiscsAtInfinity M' τ' S'.C) {t : Fin (d + 1) → S'.K} {u : S'.K} {Δ : HDiv Ω F'} (hD : LineDatumHasDivisor X' t u Δ) :
    ∃ s : F', s ≠ 0 ∧ ∀ i, X'.ex s * t i ∈ S'.C.A := by
  obtain ⟨g, hg, -⟩ := riemannRoch_exists_section_basePointFree (K := Ω) M'.ff.1
  let dh : HDiv Ω F' →+ ℤ := AddMonoidHom.mk' HDiv.deg deg_add_divisor
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F' M'.ff.1
  have hD0 : dh (D0 X') = r' + 1 := by
    unfold D0
    rw [map_sum]
    have : ∀ j, dh (Finsupp.single (X'.Q j 0) 1) = 1 := fun j => by
      show HDiv.deg _ = 1
      rw [divisor_deg_single₃, hd]; simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  set n := (g - dh Δ).toNat with hn
  have hdeg : (g : ℤ) ≤ HDiv.deg (Δ + n • D0 X') := by
    show _ ≤ dh _
    rw [map_add, map_nsmul, hD0, nsmul_eq_mul]
    have h1 : (g : ℤ) - dh Δ ≤ n := Int.self_le_toNat _
    have h2 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  obtain ⟨s, E, hE, hpos⟩ := hg _ hdeg
  have hS := ((hD s E hE).1 n).2 (by rw [add_assoc]; exact hpos)
  exact ⟨s, hE.1, hS.1⟩
end E
end PadicSections.G.LocalCurveModels.Q.DiscDivisorComparison
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DiscDivisorComparison
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem existsFunctionNearExpansion_isAwayFromConstantTerms (hX : DeX) (hV : DivisionOffDiscs) : ExistsFunctionNearExpansion := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t t' u u' ν e hL hL' he hek hid
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨Δ₁, Δ₂, -, -, hD1⟩ := hX l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t u ν hL
  obtain ⟨Δ₁', Δ₂', -, -, hD2⟩ := hX l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t' u' ν hL'
  obtain ⟨a0, ha0, hJ⟩ := J_ne X' hD1
  obtain ⟨a1, ha1, hJ'⟩ := J_ne X' hD2
  have ht0 : t 0 = 1 := hL.1
  have ht0' : t' 0 = 1 := hL'.1
  have hA0 : X'.ex a0 ∈ S'.C.A := by simpa [ht0] using hJ 0
  have hA1 : X'.ex a1 ∈ S'.C.A := by simpa [ht0'] using hJ' 0
  have heu : IsUnit e := DivisorAndOneUnitProducts.u1_unit S'.C.toCe he
  set e' : S'.K := ((heu.unit⁻¹ : S'.Kˣ) : S'.K) with he'
  have hee : e * e' = 1 := by rw [he']; exact heu.mul_val_inv
  have hxA : e * X'.ex a1 ∈ S'.C.A := by
    have := (hid (X'.ex a1)).1 hJ' 0
    rw [ht0, mul_one, mul_comm] at this; exact this
  obtain ⟨k3, hk3⟩ := (X'.xp.2.2 a1).2.1
  obtain ⟨k4, hk4a, hk4b⟩ := finiteExtension_directed k' k3
  have hxco : ∀ j n, S'.C.co (e * X'.ex a1) j n ∈ k4.1 := by
    have hT := isClosed_finiteExtension₂ k4
    have m1 : e ∈ CoeffSubringSeries S'.C k4.1.toSubring hT := fun j n => hk4a (hek j n)
    have m2 : X'.ex a1 ∈ CoeffSubringSeries S'.C k4.1.toSubring hT := fun j n => hk4b (hk3 j n)
    exact (CoeffSubringSeries S'.C k4.1.toSubring hT).mul_mem m1 m2
  set s : S'.K := X'.ex a0 * e' with hs
  have hsA : s ∈ S'.C.A := by
    have h := (hid s).2 (fun i => by
      rw [hs, show X'.ex a0 * e' * e * t i = X'.ex a0 * t i * (e * e') by ring, hee, mul_one]; exact hJ i)
    simpa [ht0'] using h 0
  have hc : a0 * a1 ≠ 0 := mul_ne_zero ha0 ha1
  have hcA : X'.ex (a0 * a1) ∈ S'.C.A := by rw [map_mul]; exact mul_mem hA0 hA1
  obtain ⟨x0, y, hyA, hy, hx⟩ := hV l Ω κ F' b M' k r' S'.D S'.K τ' S'.C X' (a0 * a1) hc hcA k4 _ hxA hxco
    (1 / (‖s‖ + 1)) (by positivity)
  have hsy : ‖s * y‖ < 1 := by
    have h1 : ‖s * y‖ ≤ ‖s‖ * ‖y‖ := norm_mul_le _ _
    have h2 : ‖s‖ * ‖y‖ ≤ ‖s‖ * (1 / (‖s‖ + 1)) := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
    have h3 : ‖s‖ * (1 / (‖s‖ + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hwA : 1 - s * y ∈ S'.C.A := sub_mem (one_mem _) (mul_mem hsA hyA)
  have hw1 : ‖(1 - s * y) - 1‖ < 1 := by rw [sub_sub_cancel_left, norm_neg]; exact hsy
  obtain ⟨w', hw'A, hww'⟩ := exists_inv_mem_A_of_norm_sub_one_lt S'.C.toCe hwA hw1
  have hiv : X'.ex a1 * X'.ex a1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha1, map_one]
  have hex : X'.ex (x0 * a1⁻¹) = e * (1 - s * y) := by
    rw [map_mul, hs]
    rw [map_mul] at hx
    linear_combination (-(X'.ex a1⁻¹)) * hx + (e - X'.ex a0 * y) * hiv + (X'.ex a0 * y) * hee
  obtain ⟨-, -, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω F' M'.ff.1
  by_cases hg : x0 * a1⁻¹ = 0
  · have h0 : (0 : S'.K) = e * (1 - s * y) := by rw [← hex, hg, map_zero]
    have hu0 : IsUnit (0 : S'.K) := by
      rw [h0]; exact heu.mul ⟨⟨_, w', hww', by rw [mul_comm]; exact hww'⟩, rfl⟩
    have hsub : Subsingleton S'.K := subsingleton_of_zero_eq_one (zero_dvd_iff.1 (hu0.dvd (a := 1)) ▸ rfl)
    exact ⟨1, 0, 1 - s * y, w', ⟨one_ne_zero, fun V t ht => by simp⟩, Subsingleton.elim _ _, hw1, hwA, hw'A, hww'⟩
  · obtain ⟨E, hE⟩ := hdiv _ hg
    exact ⟨x0 * a1⁻¹, E, 1 - s * y, w', ⟨hg, hE⟩, hex, hw1, hwA, hw'A, hww'⟩
theorem discDivisorComparison_of_division (hX : DeX) (hU : DiscDivisorUnique) (hV : DivisionOffDiscs) : DiscDivisorComparison₂ :=
  discDivisorComparison_of_approximation hX hU (existsFunctionNearExpansion_isAwayFromConstantTerms hX hV) discPartsDifferByDegreeZero_holds
end PadicSections.G.LocalCurveModels.Q
