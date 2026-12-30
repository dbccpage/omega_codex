import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ResidueTheoremByTrace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace V

open B

section

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma divisor_deg_single₉ (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n * V.deg := by
  unfold HDiv.deg
  simp [Finsupp.sum_single_index]

private lemma divisor_deg_sub₁₃ (D E : HDiv k F) : HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E := by
  change degHom k F (D - E) = degHom k F D - degHom k F E
  exact map_sub _ _ _

private lemma divisor_deg_sum₃ (S : Finset (HPlace k F)) (D : HPlace k F → HDiv k F) :
    HDiv.deg (∑ i ∈ S, D i) = ∑ i ∈ S, HDiv.deg (D i) := by
  change degHom k F (∑ i ∈ S, D i) = ∑ i ∈ S, degHom k F (D i)
  exact map_sum _ _ _

private lemma exists_ne_zero_mem_riemannRochSpace_of_finrank_pos (D : HDiv k F) (h : 0 < Module.finrank k (LSp D)) :
    ∃ b : F, b ≠ 0 ∧ InL D b := by
  by_contra hne
  push Not at hne
  have hbot : LSp D = ⊥ := by
    unfold LSp
    rw [Submodule.span_eq_bot]
    intro x hx
    by_contra hx0
    exact hne x hx0 hx
  rw [hbot, finrank_bot] at h
  exact lt_irrefl _ h

end

theorem exists_vanishing_function_of_riemannRoch : LineCoordinateOfRiemannRoch := by
  intro hB _ k F _ _ _ _ hF S m
  obtain ⟨⟨g, hg⟩, -, hdiv, -, hinf, hdeg, hOm⟩ := hB k F hF
  by_contra hcon
  have hI : ∀ x : F, (∀ P ∈ S, ∀ t : F, IsUnif P t → P.1.valuation x ≤ P.1.valuation t ^ m) →
      KaehlerDifferential.D k F x = 0 := fun x hx => by
    by_contra h
    exact hcon ⟨x, h, hx⟩
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset S
  have hall : ∀ f : F, KaehlerDifferential.D k F f = 0 := by
    intro f
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    obtain ⟨Df, hDf⟩ := hdiv f hf
    set N : ℕ := m + ∑ Q ∈ S, (Df Q).natAbs with hN
    set n : ℕ := g + N * S.card with hn
    set D : HDiv k F := Finsupp.single P0 (n : ℤ) - ∑ Q ∈ S, Finsupp.single Q (N : ℤ) with hD
    have hdegD : HDiv.deg D = g := by
      rw [hD, divisor_deg_sub₁₃, divisor_deg_sum₃, divisor_deg_single₉]
      simp only [divisor_deg_single₉, hdeg, Nat.cast_one, mul_one, Finset.sum_const, nsmul_eq_mul]
      push_cast [hn]
      ring
    have hpos : 0 < Module.finrank k (LSp D) := by
      have := (hg.1 D).2
      omega
    obtain ⟨b, hb0, hbL⟩ := exists_ne_zero_mem_riemannRochSpace_of_finrank_pos D hpos
    have hDP : ∀ P ∈ S, D P = -(N : ℤ) := by
      intro P hP
      have hne : P0 ≠ P := fun h => hP0 (h ▸ hP)
      simp only [hD, Finsupp.sub_apply, Finset.sum_apply']
      rw [Finset.sum_eq_single P (fun c _ hc => by simp [hc])
        (fun h => absurd hP h)]
      have h0 : (Finsupp.single P0 (n : ℤ)) P = 0 := by
        first
        | exact Finsupp.single_eq_of_ne hne
        | exact Finsupp.single_eq_of_ne hne.symm
      simp [h0]
    have hb : ∀ P ∈ S, ∀ t : F, IsUnif P t → P.1.valuation b ≤ P.1.valuation t ^ m := by
      intro P hP t ht
      have h1 := hbL P t ht
      rw [hDP P hP, neg_neg] at h1
      have h0 : 0 < P.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero P ht)
      have h2 := zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (show (m : ℤ) ≤ N by omega)
      rw [zpow_natCast] at h2
      exact h1.trans (by simpa using h2)
    have hfb : ∀ P ∈ S, ∀ t : F, IsUnif P t → P.1.valuation (f * b) ≤ P.1.valuation t ^ m := by
      intro P hP t ht
      have h1 := hbL P t ht
      rw [hDP P hP, neg_neg] at h1
      have h0 : 0 < P.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero P ht)
      have hle : (Df P).natAbs ≤ ∑ Q ∈ S, (Df Q).natAbs :=
        Finset.single_le_sum (f := fun Q => (Df Q).natAbs) (fun _ _ => Nat.zero_le _) hP
      have h2 := zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (show (m : ℤ) ≤ Df P + N by omega)
      rw [map_mul, hDf P t ht]
      calc P.1.valuation t ^ Df P * P.1.valuation b
          ≤ P.1.valuation t ^ Df P * P.1.valuation t ^ (N : ℤ) := mul_le_mul_right h1 _
        _ = P.1.valuation t ^ (Df P + N) := (zpow_add₀ (Voc_unif_ne_zero P ht) _ _).symm
        _ ≤ P.1.valuation t ^ (m : ℤ) := h2
        _ = P.1.valuation t ^ m := zpow_natCast _ _
    have e1 := hI b hb
    have e2 := hI (f * b) hfb
    rw [Derivation.leibniz, e1, smul_zero, zero_add] at e2
    exact (smul_eq_zero.1 e2).resolve_left hb0
  have htop : (⊤ : Submodule F (KaehlerDifferential k F)) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨f, rfl⟩
    exact hall f
  have hsub : Subsingleton (KaehlerDifferential k F) :=
    ⟨fun a b => by
      have ha : a ∈ (⊥ : Submodule F (KaehlerDifferential k F)) := htop ▸ Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule F (KaehlerDifferential k F)) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at ha hb
      rw [ha, hb]⟩
  rw [Module.finrank_zero_of_subsingleton] at hOm
  exact zero_ne_one hOm

end V
end PadicSections
