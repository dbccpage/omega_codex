import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.PushforwardSum
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.NearbySums
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV7
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {r : ℕ} {S : Sv P r} (X : ModelInDiscsAtInfinity N τ S.C)
theorem discDegree_eq (j : Fin (r + 1)) (D : HDiv Ω F) :
    discDegree X j D = divisorEval (fun Q => if IsPlaceOfDisc X j Q then (1 : ℤ) else 0) D := by
  unfold discDegree divisorEval
  refine Finsupp.sum_congr fun Q _ => ?_
  by_cases h : IsPlaceOfDisc X j Q <;> simp [h]
theorem divisorEval_idx (hM2 : M2) {A : Type} [AddCommGroup A] (g : Fin (r + 1) → A) (D : HDiv Ω F) (hD : supportedOnDiscs X D)
    (hdeg : ∀ j, discDegree X j D = 0) : divisorEval (fun Q => g (discCoordinate X Q).1) D = 0 := by
  unfold divisorEval Finsupp.sum
  rw [← Finset.sum_fiberwise D.support (fun Q => (discCoordinate X Q).1) (fun Q => D Q • g (discCoordinate X Q).1)]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : ∀ Q ∈ D.support.filter (fun Q => (discCoordinate X Q).1 = j), D Q • g (discCoordinate X Q).1 = D Q • g j := by
    intro Q hQ; rw [(Finset.mem_filter.mp hQ).2]
  rw [Finset.sum_congr rfl e, ← Finset.sum_smul]
  have hd : ∑ Q ∈ D.support.filter (fun Q => (discCoordinate X Q).1 = j), D Q = discDegree X j D := by
    unfold discDegree Finsupp.sum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨j₀, hj₀⟩ := hD Q hQ
    rw [if_congr (isPlaceOfDisc_iff X hM2 hj₀).symm rfl rfl]
  rw [hd, hdeg j, zero_smul]
def discPairDivisor (s : Fin (r + 1) × Ω →₀ ℤ) : HDiv Ω F :=
  s.sum fun q m => m • (Finsupp.single (X.Q q.1 q.2) 1 - Finsupp.single (X.Q q.1 0) 1)
theorem discPairDivisor_mk (s : Fin (r + 1) × Ω →₀ ℤ) : (QuotientAddGroup.mk (discPairDivisor X s) : Pic Ω F) = discClassSum X s := by
  have hm : ∀ x : HDiv Ω F, (QuotientAddGroup.mk x : Pic Ω F) = QuotientAddGroup.mk' _ x := fun _ => rfl
  unfold discPairDivisor discClassSum df Finsupp.sum
  simp only [hm, map_sum, map_zsmul]
theorem divisorEval_discPairDivisor {A : Type} [AddCommGroup A] (ψ : HPlace Ω F → A) (s : Fin (r + 1) × Ω →₀ ℤ) :
    divisorEval ψ (discPairDivisor X s) = s.sum fun q m => m • (ψ (X.Q q.1 q.2) - ψ (X.Q q.1 0)) := by
  unfold discPairDivisor Finsupp.sum
  rw [divisorEval_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [divisorEval_zsmul, divisorEval_sub, divisorEval_single, divisorEval_single, one_smul, one_smul]
theorem discPairDivisor_onD (s : Fin (r + 1) × Ω →₀ ℤ) (hs : ∀ q ∈ s.support, ‖b.j q.2‖ < 1) : supportedOnDiscs X (discPairDivisor X s) := by
  intro Q hQ
  unfold discPairDivisor Finsupp.sum at hQ
  obtain ⟨q, hq, hQq⟩ : ∃ q ∈ s.support, Q ∈ (s q • (Finsupp.single (X.Q q.1 q.2) (1 : ℤ) - Finsupp.single (X.Q q.1 0) 1)).support := by
    simpa using Finsupp.support_finsetSum hQ
  have h1 := Finsupp.support_smul hQq
  have h2 := Finsupp.support_sub h1
  rcases Finset.mem_union.mp h2 with h | h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]; exact ⟨q.1, q.2, hs q hq, rfl⟩
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]; exact ⟨q.1, 0, by simp, rfl⟩
theorem discPairDivisor_deg (hM2 : M2) (s : Fin (r + 1) × Ω →₀ ℤ) (hs : ∀ q ∈ s.support, ‖b.j q.2‖ < 1) (j : Fin (r + 1)) :
    discDegree X j (discPairDivisor X s) = 0 := by
  rw [discDegree_eq, divisorEval_discPairDivisor]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun q hq => ?_
  have e1 : IsPlaceOfDisc X j (X.Q q.1 q.2) ↔ q.1 = j := by
    rw [isPlaceOfDisc_iff X hM2 (j := q.1) ⟨q.2, hs q hq, rfl⟩, discCoordinate_spec X hM2 (hs q hq)]
  have e2 : IsPlaceOfDisc X j (X.Q q.1 0) ↔ q.1 = j := by
    rw [isPlaceOfDisc_iff X hM2 (j := q.1) ⟨0, by simp, rfl⟩, discCoordinate_spec X hM2 (by simp)]
  simp only [if_congr e1 rfl rfl, if_congr e2 rfl rfl, sub_self, smul_zero]
end PXsV7
section PXsV7b
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₄ {K : Type} [Field K] (A : ValuationSubring K) (x : K) : A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← ValuationSubring.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hx), inv_inv]
  simp [hx]
theorem value_map_iff_value_comap {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E] (q : F →ₐ[Ω] E)
    {Q' : HPlace Ω E} {Q'' : HPlace Ω F} (h : Q'.1.comap q.toRingHom = Q''.1) (x : F) (c : Ω) :
    Val Q' (q x) c ↔ Val Q'' x c := by
  show Q'.1.valuation (q x - algebraMap Ω E c) < 1 ↔ Q''.1.valuation (x - algebraMap Ω F c) < 1
  rw [← q.commutes c, ← map_sub, valuation_lt_one_iff_eq_zero_or_inv_notMem₄, valuation_lt_one_iff_eq_zero_or_inv_notMem₄, ← h, ValuationSubring.mem_comap, map_inv₀]
  have hinj : Function.Injective q := RingHom.injective q.toRingHom
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_eq_zero_iff q hinj]
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ}
theorem norm_lt_one_of_residue_eq_zero₂ (d : b.O) (h : b.r d = 0) : ‖b.j d‖ < 1 := by
  rcases ((b.ok.2.2.1 d).1 d.2).lt_or_eq with h1 | h1
  · exact h1
  exfalso
  have hd0 : (d : Ω) ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
  have hinv : (d : Ω)⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
  have hu : IsUnit d := IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (by
    show (d : Ω) * (d : Ω)⁻¹ = 1; exact mul_inv_cancel₀ hd0))
  have := hu.map b.r
  rw [h] at this; exact not_isUnit_zero this
theorem legendreBallCoordinates_property_of_residue (hG0 : G0) (hL0 : L0) (hL2 : L2) (hG1 : G1) (c₀ : b.O) (hOk : IsLegendreParameter (b.r c₀)) : LegendreBallCoordinates.EbC (b.j c₀) := by
  have hn0 : ‖b.j c₀‖ = 1 := norm_eq_one_of_residue_ne_zero₂ c₀ hOk.2.1
  have hn1 : ‖b.j c₀ - 1‖ = 1 := by
    have : b.j c₀ - 1 = b.j ((c₀ - 1 : b.O) : Ω) := by simp
    rw [this]
    exact norm_eq_one_of_residue_ne_zero₂ _ (by rw [map_sub, map_one]; exact sub_ne_zero.2 hOk.2.2)
  have h2n : ‖(2 : ℂ_[l])‖ = 1 := by
    have e2 : ((1 + 1 : b.O) : Ω) = 2 := by push_cast; norm_num
    rw [show (2 : ℂ_[l]) = b.j ((1 + 1 : b.O) : Ω) by rw [e2, map_ofNat]]
    exact norm_eq_one_of_residue_ne_zero₂ _ (by rw [map_add, map_one, one_add_one_eq_two]; exact hOk.1)
  exact LegendreBallCoordinates.legendre_ball_coord_of hG0 hL0 hL2 hG1 _ hn0 hn1 h2n
end PXsV7b
end PadicSections.G.LocalCurveModels
