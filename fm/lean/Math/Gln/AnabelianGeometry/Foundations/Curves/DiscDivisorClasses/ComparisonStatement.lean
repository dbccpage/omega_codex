import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisorClasses.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.OrderStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def ExistsFunctionNearExpansion : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (k' : FinitePadicSubfield l) (t t' : Fin (d + 1) → S'.K) u u' ν (e : S'.K), IsLineDatum S'.C k'.1 ρ t u ν → IsLineDatum S'.C k'.1 ρ t' u' ν →
  U1 e → (∀ j m, S'.C.co e j m ∈ k'.1) → (∀ s, (∀ i, s * t' i ∈ S'.C.A) ↔ ∀ i, s * e * t i ∈ S'.C.A) →
  ∃ (g : F') (E : HDiv Ω F') (w w' : S'.K), IsPrincipalDivisorOf g E ∧ X'.ex g = e * w ∧ U1 w ∧ w ∈ S'.C.A ∧ w' ∈ S'.C.A ∧ w * w' = 1
def DiscPartsDifferByDegreeZero : Prop := ∀ (l f r r' : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ)
    (S : Sv P r) (S' : Sv P r') (F' : Type) [Field F'] [Algebra Ω F'] (M' : GaussModel b F') (τ' : Au l → ConstantPreservingAut₃ Ω F') (X' : ModelInDiscsAtInfinity M' τ' S'.C),
  ∀ (d : ℕ) (k' : FinitePadicSubfield l) (t t' : Fin (d + 1) → S'.K) u u' ν (Δ Δ' : HDiv Ω F'), IsLineDatum S'.C k'.1 ρ t u ν → IsLineDatum S'.C k'.1 ρ t' u' ν →
  IsOnDiscUnitDivisor X' u ν Δ → IsOnDiscUnitDivisor X' u' ν Δ' → HDiv.deg (Δ' - Δ) = 0 ∧ ∃ h, X'.io ⟨QuotientAddGroup.mk (Δ' - Δ), h⟩ ∈ S'.C.toCe.G ρ
namespace DivisorAndOneUnitProducts
theorem principalDivisor_mul₅ {Ω F' : Type} [Field Ω] [Field F'] [Algebra Ω F'] {s g : F'} {E E' : HDiv Ω F'} (h1 : IsPrincipalDivisorOf s E) (h2 : IsPrincipalDivisorOf g E') :
    IsPrincipalDivisorOf (s * g) (E + E') :=
  ⟨mul_ne_zero h1.1 h2.1, fun V t ht => by
    rw [map_mul, h1.2 V t ht, h2.2 V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]⟩
theorem principalDivisor_inv₃ {Ω F' : Type} [Field Ω] [Field F'] [Algebra Ω F'] {g : F'} {E : HDiv Ω F'} (h : IsPrincipalDivisorOf g E) : IsPrincipalDivisorOf g⁻¹ (-E) :=
  ⟨inv_ne_zero h.1, fun V t ht => by rw [map_inv₀, h.2 V t ht, Finsupp.neg_apply, zpow_neg]⟩
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r r' d : ℕ} {Ω κ F' : Type} [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r' (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}
theorem off (X' : ModelInDiscsAtInfinity M' τ' C) {t t' : Fin (d + 1) → K} {Δ Δ' E : HDiv Ω F'} {g : F'}
    (h1 : IsOffDiscDenominatorDivisor X' t Δ) (h2 : IsOffDiscDenominatorDivisor X' t' Δ') (hg : IsPrincipalDivisorOf g E)
    (hid : ∀ s, (∀ i, s * t' i ∈ C.A) ↔ ∀ i, s * X'.ex g * t i ∈ C.A) :
    ∀ Q, ¬ IsPlaceInDisc X' Q → Δ' Q = Δ Q + E Q := by
  intro Q hQ
  have l1 := h1.2 Q hQ
  have l2 := h2.2 Q hQ
  have a1 : -Δ Q ≤ -Δ' Q + E Q := by
    obtain ⟨s, Es, hs, hsJ, hsQ⟩ := l2.1
    refine l1.2 ⟨s * g, Es + E, principalDivisor_mul₅ hs hg, fun i => ?_, by rw [Finsupp.add_apply, hsQ]⟩
    rw [map_mul]; exact (hid (X'.ex s)).1 hsJ i
  have a2 : -Δ' Q ≤ -Δ Q - E Q := by
    obtain ⟨s, Es, hs, hsJ, hsQ⟩ := l1.1
    have hm : X'.ex (s * g⁻¹) * X'.ex g = X'.ex s := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hg.1, mul_one]
    refine l2.2 ⟨s * g⁻¹, Es + -E, principalDivisor_mul₅ hs (principalDivisor_inv₃ hg), (hid _).2 fun i => ?_, by
      rw [Finsupp.add_apply, Finsupp.neg_apply, hsQ]; ring⟩
    rw [hm]; exact hsJ i
  linarith
end
end DivisorAndOneUnitProducts
namespace DivisorAndOneUnitProducts
theorem cl_mul {K : Type} [NormedCommRing K] (C : Ce K) {x y : K} (hx : IsUnit x) (hy : IsUnit y) :
    C.cl (x * y) = C.cl x + C.cl y := by
  unfold Ce.cl
  rw [dif_pos (hx.mul hy), dif_pos hx, dif_pos hy, ← QuotientAddGroup.mk_add]
  congr 1
  have : (hx.mul hy).unit = hx.unit * hy.unit := Units.ext (by simp)
  rw [this]; rfl
theorem cl_A {K : Type} [NormedCommRing K] (C : Ce K) {w : K} (hw : IsUnit w) (h1 : U1 w) (hA : w ∈ C.A) : C.cl w = 0 := by
  unfold Ce.cl
  rw [dif_pos hw]
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ?_)
  exact ⟨by simpa using h1, _root_.Or.inl (by simpa using hA)⟩
theorem u1_mul {K : Type} [NormedCommRing K] (C : Ce K) {x y : K} (hx : U1 x) (hy : U1 y) : U1 (x * y) := by
  haveI := C.um.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  have hx1 : ‖x‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x - 1) 1
    rw [sub_add_cancel] at this
    exact this.trans (max_le hx.le h1)
  unfold U1 at *
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  calc ‖x * (y - 1)‖ ≤ ‖x‖ * ‖y - 1‖ := norm_mul_le _ _
    _ ≤ 1 * ‖y - 1‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hy
theorem u1_unit {K : Type} [NormedCommRing K] (C : Ce K) {x : K} (hx : U1 x) : IsUnit x := by
  haveI := C.um.2.1
  have h : ‖1 - x‖ < 1 := by rw [norm_sub_rev]; exact hx
  simpa using isUnit_one_sub_of_norm_lt_one h
end DivisorAndOneUnitProducts
theorem discDivisorComparison_of_approximation (hX : DeX) (hU : DiscDivisorUnique) (hF : ExistsFunctionNearExpansion) (hD : DiscPartsDifferByDegreeZero) : DiscDivisorComparison₂ := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t t' u u' ν e Δ hL hL' he hek hid hDl
  obtain ⟨g, E, w, w', hE, hgw, hw, hwA, hw'A, hww'⟩ := hF l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t t' u u' ν e hL hL' he hek hid
  obtain ⟨Δ₁, Δ₂, hJ1, hB1, hD1⟩ := hX l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t u ν hL
  obtain ⟨Δ₁', Δ₂', hJ2, hB2, hD2⟩ := hX l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t' u' ν hL'
  have hΔ : Δ = Δ₁ + Δ₂ := hU l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d t u Δ (Δ₁ + Δ₂) hDl hD1
  obtain ⟨hdeg, hΓ, hio⟩ := hD l f r r' k ρ R Ω κ P b S S' F' M' τ' X' d k' t t' u u' ν Δ₂ Δ₂' hL hL' hB1 hB2
  have hwu : IsUnit w := ⟨⟨w, w', hww', by rw [mul_comm]; exact hww'⟩, rfl⟩
  have heu : IsUnit e := DivisorAndOneUnitProducts.u1_unit S'.C.toCe he
  have hid' : ∀ s, (∀ i, s * t' i ∈ S'.C.A) ↔ ∀ i, s * X'.ex g * t i ∈ S'.C.A := by
    intro s
    rw [hid s, hgw]
    constructor
    · intro h i
      have : s * (e * w) * t i = s * e * t i * w := by ring
      rw [this]; exact mul_mem (h i) hwA
    · intro h i
      have : s * e * t i = s * (e * w) * t i * w' := by
        rw [show s * (e * w) * t i * w' = s * e * t i * (w * w') by ring, hww', mul_one]
      rw [this]; exact mul_mem (h i) hw'A
  have hoff := DivisorAndOneUnitProducts.off X' hJ1 hJ2 hE hid'
  have hG : Δ₁' + Δ₂' - Δ - E.filter (fun Q => ¬ IsDiscPlace X' Q) = Δ₂' - Δ₂ := by
    ext Q
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.filter_apply, hΔ]
    by_cases hQ : IsPlaceInDisc X' Q
    · have hQ' : IsDiscPlace X' Q := hQ
      rw [if_neg (not_not.2 hQ'), hJ1.1 Q hQ, hJ2.1 Q hQ]; ring
    · have hQ' : ¬ IsDiscPlace X' Q := hQ
      rw [if_pos hQ', hoff Q hQ]; ring
  refine ⟨g, E, Δ₁' + Δ₂' - Δ - E.filter (fun Q => ¬ IsDiscPlace X' Q), hE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgw]; exact DivisorAndOneUnitProducts.u1_mul S'.C.toCe he hw
  · rw [hgw, DivisorAndOneUnitProducts.cl_mul S'.C.toCe heu hwu, DivisorAndOneUnitProducts.cl_A S'.C.toCe hwu hw hwA, add_zero, sub_self]
    exact zero_mem _
  · rw [hG]; exact hdeg
  · rw [hG]; exact ⟨hΓ, hio⟩
  · have : Δ + E.filter (fun Q => ¬ IsDiscPlace X' Q) + (Δ₁' + Δ₂' - Δ - E.filter (fun Q => ¬ IsDiscPlace X' Q)) = Δ₁' + Δ₂' := by abel
    rw [this]; exact hD2
end PadicSections.G.LocalCurveModels.Q
