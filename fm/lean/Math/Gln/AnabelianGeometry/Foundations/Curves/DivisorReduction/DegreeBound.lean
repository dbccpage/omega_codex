import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ChartStatement
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.RiemannRochUniformizer
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
namespace SumOfPlacesDegree
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
theorem deg_sum_single_eq_card₂ (hF : IsFunField K L) (S : Finset (HPlace K L)) :
    HDiv.deg (∑ W ∈ S, Finsupp.single W (1 : ℤ) : HDiv K L) = S.card := by
  have hdeg1 := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.2.1
  induction S using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, divisor_deg_add₄, ih, divisor_deg_single₃, hdeg1, Finset.card_insert_of_notMem ha]
    push_cast; ring
theorem sum_single_place_apply (S : Finset (HPlace K L)) (V : HPlace K L) :
    (∑ W ∈ S, Finsupp.single W (1 : ℤ) : HDiv K L) V = if V ∈ S then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]
theorem core (hF : IsFunField K L) (Z : HDiv K L) (B : Finset (HPlace K L)) (P : HPlace K L) (hZ : 0 ≤ Z)
    (hPB : P ∉ B) (hZB : ∀ W ∈ B, Z W = 0) {W : HPlace K L} (hW : W ∈ B) :
    ∃ (f : L) (c : K), Val W f c ∧ c ≠ 0 ∧ (∀ V, V ≠ P → ∀ π, IsUnif V π → V.1.valuation f ≤ V.1.valuation π ^ (Z V)) ∧
      ∀ W' ∈ B, W' ≠ W → W'.1.valuation f < 1 := by
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree (K := K) (F := L) hF
  have hdeg1 := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.2.1
  set N : ℕ := 2 * g + Z.deg.toNat + B.card
  set D : HDiv K L := Finsupp.single P (N : ℤ) - Z - ∑ W' ∈ B.erase W, Finsupp.single W' (1 : ℤ)
  have hcard := Finset.card_erase_le (s := B) (a := W)
  have hD : 2 * (g : ℤ) ≤ D.deg := by
    simp only [D, divisor_deg_sub₄, divisor_deg_single₃, hdeg1, deg_sum_single_eq_card₂ hF]
    have := Int.self_le_toNat Z.deg
    push_cast; omega
  have hDV : ∀ V, D V = (if V = P then (N : ℤ) else 0) - Z V - (if V ∈ B.erase W then 1 else 0) := by
    intro V
    simp only [D, Finsupp.coe_sub, Pi.sub_apply, sum_single_place_apply, Finsupp.single_apply]
    by_cases h : V = P
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  have hWP : W ≠ P := fun h => hPB (h ▸ hW)
  obtain ⟨f, E, ⟨hf0, hE⟩, hle, hEW⟩ := hsec D hD W
  have hEW0 : E W = 0 := by
    have h1 := hDV W
    rw [if_neg hWP, hZB W hW, if_neg (by simp)] at h1
    have h2 : (E + D) W = 0 := hEW
    rw [Finsupp.add_apply, h1] at h2
    omega
  obtain ⟨s, hs⟩ := ZeroSetFiniteness.unif_ex hF W
  have hv1 : W.1.valuation f = 1 := by rw [hE W s hs, hEW0, zpow_zero]
  have hfW : f ∈ W.1 := (W.1.valuation_le_one_iff _).1 hv1.le
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hF W hfW
  have hc0 : c ≠ 0 := by
    rintro rfl
    unfold Val PadicSections.V.IsValueAtPlace at hc
    simp only [map_zero, sub_zero] at hc
    rw [hv1] at hc; exact lt_irrefl _ hc
  refine ⟨f, c, hc, hc0, fun V hV π hπ => ?_, fun W' hW' hne => ?_⟩
  · rw [hE V π hπ, valuation_zpow_le_zpow_iff_of_isUnif₂ hπ]
    have h1 := hle V
    have h2 := hDV V
    rw [if_neg hV] at h2
    rw [Finsupp.add_apply, h2] at h1
    have h3 : (Finsupp.instLE.le 0 Z) := hZ
    split_ifs at h1 <;> simp at h1 <;> omega
  · obtain ⟨s', hs'⟩ := ZeroSetFiniteness.unif_ex hF W'
    rw [hE W' s' hs']
    have h1 := hle W'
    have h2 := hDV W'
    have hW'P : W' ≠ P := fun h => hPB (h ▸ hW')
    rw [if_neg hW'P, if_pos (Finset.mem_erase.2 ⟨hne, hW'⟩)] at h2
    rw [Finsupp.add_apply, h2] at h1
    have hz : 0 ≤ Z W' := hZ W'
    simp at h1
    exact lt_of_le_of_lt (ZeroSetFiniteness.valuation_uniformizer_zpow_le_self hF hs' (by omega)) hs'.1
end SumOfPlacesDegree
theorem sectionWithPrescribedZeros_holds : SectionWithPrescribedZeros := by
  intro K L _ _ _ _ hF Z B P hZ hPB hZB
  by_cases hB : B = ∅
  · subst hB
    obtain ⟨g, hsec, -⟩ := riemannRoch_exists_section_basePointFree (K := K) (F := L) hF
    have hdeg1 := (PadicSections.V.CBaseT_base K L hF).2.2.2.2.2.1
    set N : ℕ := g + Z.deg.toNat
    set D : HDiv K L := Finsupp.single P (N : ℤ) - Z
    have hD : (g : ℤ) ≤ D.deg := by
      simp only [D, divisor_deg_sub₄, divisor_deg_single₃, hdeg1]
      have := Int.self_le_toNat Z.deg
      push_cast; omega
    obtain ⟨f, E, ⟨hf0, hE⟩, hle⟩ := hsec D hD
    refine ⟨f, hf0, fun V hV π hπ => ?_, fun W hW => absurd hW (Finset.notMem_empty W)⟩
    rw [hE V π hπ, valuation_zpow_le_zpow_iff_of_isUnif₂ hπ]
    have h1 := hle V
    simp only [D, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.single_eq_of_ne hV] at h1
    omega
  have hex : ∀ W : HPlace K L, ∃ (f : L) (c : K), W ∈ B → (Val W f c ∧ c ≠ 0 ∧
      (∀ V, V ≠ P → ∀ π, IsUnif V π → V.1.valuation f ≤ V.1.valuation π ^ (Z V)) ∧
      ∀ W' ∈ B, W' ≠ W → W'.1.valuation f < 1) := by
    intro W
    by_cases hW : W ∈ B
    · obtain ⟨f, c, h⟩ := SumOfPlacesDegree.core hF Z B P hZ hPB hZB hW
      exact ⟨f, c, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hW⟩
  choose f c hfc using hex
  set φ : L := ∑ W ∈ B, algebraMap K L (c W)⁻¹ * f W
  have hterm : ∀ W ∈ B, ∀ V : HPlace K L, V.1.valuation (algebraMap K L (c W)⁻¹ * f W) = V.1.valuation (f W) := by
    intro W hW V
    rw [map_mul, ZeroSetFiniteness.valuation_const_eq_one (W := V) (inv_ne_zero (hfc W hW).2.1), one_mul]
  have hval : ∀ W ∈ B, Val W φ 1 := by
    intro W hW
    unfold Val PadicSections.V.IsValueAtPlace
    have e : φ - algebraMap K L 1 = (algebraMap K L (c W)⁻¹ * f W - 1) +
        ∑ W' ∈ B.erase W, algebraMap K L (c W')⁻¹ * f W' := by
      simp only [φ, map_one]
      rw [← Finset.add_sum_erase B _ hW]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · have e2 : algebraMap K L (c W)⁻¹ * f W - 1 = algebraMap K L (c W)⁻¹ * (f W - algebraMap K L (c W)) := by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ (hfc W hW).2.1, map_one]
      rw [e2, map_mul, ZeroSetFiniteness.valuation_const_eq_one (W := W) (inv_ne_zero (hfc W hW).2.1), one_mul]
      exact (hfc W hW).1
    · refine Valuation.map_sum_lt _ one_ne_zero fun W' hW' => ?_
      obtain ⟨hne, hW'B⟩ := Finset.mem_erase.1 hW'
      rw [hterm W' hW'B]
      exact (hfc W' hW'B).2.2.2 W hW (Ne.symm hne)
  obtain ⟨W0, hW0⟩ := Finset.nonempty_iff_ne_empty.2 hB
  have hφ0 : φ ≠ 0 := by
    intro h
    have := hval W0 hW0
    unfold Val PadicSections.V.IsValueAtPlace at this
    rw [h, map_one, zero_sub, Valuation.map_neg, Valuation.map_one] at this
    exact lt_irrefl _ this
  refine ⟨φ, hφ0, fun V hV π hπ => ?_, hval⟩
  refine Valuation.map_sum_le _ fun W hW => ?_
  rw [hterm W hW]
  exact (hfc W hW).2.2.1 V hV π hπ
end PadicSections.G.LocalCurveModels
