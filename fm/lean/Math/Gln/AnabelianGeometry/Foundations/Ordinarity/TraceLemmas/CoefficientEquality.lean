import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.Reciprocity

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem hDiv_push_push_inv₂ (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s (HDiv.push s.inv D) = D := by
  ext V
  obtain ⟨W, rfl⟩ : ∃ W, V = HPlace.push s W := ⟨HPlace.push s.inv V, (HPlace.push_inv s V).symm⟩
  rw [HDiv.push_apply]
  conv_lhs => rw [← HPlace.inv_push s W]
  exact HDiv.push_apply s.inv D (HPlace.push s W)

theorem hDiv_push_inv_apply (s : ConstantPreservingAut₃ k F) (D : HDiv k F) (W : HPlace k F) :
    HDiv.push s.inv D W = D (HPlace.push s W) := by
  conv_lhs => rw [← HPlace.inv_push s W]
  exact HDiv.push_apply s.inv D (HPlace.push s W)

theorem exists_iterate_push_eq_le_card_support (σ : ConstantPreservingAut₃ k F) (E : HDiv k F) (hE : HDiv.push σ E = E)
    (V : HPlace k F) (hV : E V ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i ≤ E.support.card ∧ (HPlace.push σ)^[i] V = V := by
  classical
  have hmaps : ∀ W, E W ≠ 0 → E (HPlace.push σ W) ≠ 0 := by
    intro W hW
    have h := HDiv.push_apply σ E W
    rw [hE] at h
    rw [h]; exact hW
  have hit : ∀ n : ℕ, (HPlace.push σ)^[n] V ∈ E.support := by
    intro n
    induction n with
    | zero => simpa using hV
    | succ n ih =>
      rw [Function.iterate_succ_apply', Finsupp.mem_support_iff]
      exact hmaps _ (Finsupp.mem_support_iff.1 ih)
  obtain ⟨x, hx, y, hy, hxy, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (E.support.card + 1)) (t := E.support)
    (by simp) (f := fun n => (HPlace.push σ)^[n] V) (fun n _ => hit n)
  simp only [Finset.mem_range] at hx hy
  have key : ∀ a b : ℕ, a < b → b < E.support.card + 1 →
      (HPlace.push σ)^[a] V = (HPlace.push σ)^[b] V →
      ∃ i : ℕ, 0 < i ∧ i ≤ E.support.card ∧ (HPlace.push σ)^[i] V = V := by
    intro a b hab hb h
    refine ⟨b - a, by omega, by omega, ?_⟩
    apply ((HPlace.push_injective σ).iterate a)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
    exact h.symm
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h hy he
  · exact key y x h hx he.symm

theorem card_support_le_deg₂ (hD1 : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F)
    (hpos : ∀ V, 0 ≤ E V) : (E.support.card : ℤ) ≤ E.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum]
  simp only [hD1, Nat.cast_one, mul_one]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro V hV
  have h1 := Finsupp.mem_support_iff.1 hV
  have h2 := hpos V
  push_cast
  omega

theorem divisorValue_ne_zero [IsAlgClosed k] (hF : IsFunField k F) {f : F} {E : HDiv k F}
    (hf : ∀ V, E V ≠ 0 → V.1.valuation f = 1) : DivisorValue f E ≠ 0 := by
  unfold DivisorValue
  rw [Finsupp.prod, Finset.prod_ne_zero_iff]
  intro V hV
  exact zpow_ne_zero _ (placeValue_ne_zero_of_valuation_eq_one hF V (hf V (Finsupp.mem_support_iff.1 hV)))

theorem mem_of_valuation_eq_one₃ {V : HPlace k F} {f : F} (h : V.1.valuation f = 1) : f ∈ V.1 :=
  (ValuationSubring.valuation_le_one_iff V.1 f).1 h.le

theorem divisorValue_eq_of_isCharDatum [IsAlgClosed k] (hF : IsFunField k F) {q : ℕ} (m : FrobeniusModel q k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hC : ∀ f : F, f ≠ 0 → IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c)
    {N E D1 D2 : HDiv k F} {h1 h2 : F} (hE : m.IsRat E) (hE0 : E.deg = 0)
    (d1 : m.IsCharDatum N E D1 h1) (d2 : m.IsCharDatum N E D2 h2) :
    DivisorValue h1 E = DivisorValue h2 E := by
  obtain ⟨c1, h10, hd1, ho1⟩ := d1
  obtain ⟨c2, h20, hd2, ho2⟩ := d2
  have hP : D1 - D2 ∈ Prin k F := by
    have := sub_mem c1 c2
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨u, hu0, hu⟩ := hP
  have hσu := isDivOf_map_push m.pi hu
  have hL := isDivOf_mul_add₁₇ hd1 hσu
  have hR := isDivOf_mul_add₁₇ hd2 (isDivOf_pow_nsmul₁₀ hu m.Q)
  have heq : m.Q • D1 - HDiv.push m.pi D1 + HDiv.push m.pi (D1 - D2) =
      m.Q • D2 - HDiv.push m.pi D2 + m.Q • (D1 - D2) := by
    rw [map_sub, smul_sub]; abel
  have hσ0 : m.pi.σ u ≠ 0 := (map_ne_zero m.pi.σ).2 hu0
  have hden : h2 * u ^ m.Q ≠ 0 := mul_ne_zero h20 (pow_ne_zero _ hu0)
  have hne : h1 * m.pi.σ u / (h2 * u ^ m.Q) ≠ 0 := div_ne_zero (mul_ne_zero h10 hσ0) hden
  have hf : IsDivOf k F (h1 * m.pi.σ u / (h2 * u ^ m.Q)) 0 := by
    have := isDivOf_div_sub₃ hL hR
    rwa [heq, sub_self] at this
  obtain ⟨c, hc⟩ := hC _ hne hf
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hne hc
  have key : h1 * m.pi.σ u = algebraMap k F c * (h2 * u ^ m.Q) := by
    rw [← hc, div_mul_cancel₀ _ hden]
  have vD : ∀ V, E V ≠ 0 → D1 V = 0 ∧ D2 V = 0 ∧ HDiv.push m.pi D1 V = 0 ∧
      HDiv.push m.pi D2 V = 0 := fun V hV =>
    ⟨(ho1 V hV).1, (ho2 V hV).1, (ho1 V hV).2, (ho2 V hV).2⟩
  have v1 : ∀ V, E V ≠ 0 → V.1.valuation h1 = 1 := fun V hV => by
    obtain ⟨a1, -, a3, -⟩ := vD V hV
    exact valuation_eq_one_of_isDivOf_eq_zero (hU V) hd1 (by simp [a1, a3])
  have v2 : ∀ V, E V ≠ 0 → V.1.valuation h2 = 1 := fun V hV => by
    obtain ⟨-, a2, -, a4⟩ := vD V hV
    exact valuation_eq_one_of_isDivOf_eq_zero (hU V) hd2 (by simp [a2, a4])
  have vu : ∀ V, E V ≠ 0 → V.1.valuation u = 1 := fun V hV => by
    obtain ⟨a1, a2, -, -⟩ := vD V hV
    exact valuation_eq_one_of_isDivOf_eq_zero (hU V) hu (by simp [a1, a2])
  have vσ : ∀ V, E V ≠ 0 → V.1.valuation (m.pi.σ u) = 1 := fun V hV => by
    obtain ⟨-, -, a3, a4⟩ := vD V hV
    exact valuation_eq_one_of_isDivOf_eq_zero (hU V) hσu (by rw [map_sub]; simp [a3, a4])
  have mu : ∀ V, E V ≠ 0 → u ∈ V.1 := fun V hV => mem_of_valuation_eq_one₃ (vu V hV)
  have hX := divisorValue_ne_zero hF vu
  have e1 := congrArg (fun x => DivisorValue x E) key
  rw [divisorValue_mul hF (fun V hV => mem_of_valuation_eq_one₃ (v1 V hV))
      (fun V hV => mem_of_valuation_eq_one₃ (vσ V hV)),
    divisorValue_mul hF (fun V _ => V.2.1 c)
      (fun V hV => mul_mem (mem_of_valuation_eq_one₃ (v2 V hV)) (pow_mem (mu V hV) _)),
    divisorValue_mul hF (fun V hV => mem_of_valuation_eq_one₃ (v2 V hV)) (fun V hV => pow_mem (mu V hV) _),
    divisorValue_pow hF mu, divisorValue_algebraMap_of_deg_eq_zero PadicSections.V.CPDeg1_all hF hc0 hE0, one_mul] at e1
  have hpu := divisorValue_push_frobenius hF m mu
  have hE' : HDiv.push m.pi E = E := hE
  rw [hE'] at hpu
  rw [hpu] at e1
  exact mul_right_cancel₀ (pow_ne_zero _ hX) e1

theorem charSumEqDivisorValueSum_holds (q : ℕ) : CharSumEqDivisorValueSum.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hPD hCart hConst hDeg1 M D a hT
  classical
  have hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t := fun V =>
    exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m V
  have hC := hConst k F hq hk hF g hg hg2 hgq m
  have hD1 := hDeg1 k F hq hk hF g hg hg2 hgq m
  unfold FrobeniusModel.cCoef
  apply finsum_mem_congr rfl
  intro E hE
  obtain ⟨hER, hEpos, hEdeg⟩ := hE
  have hER' : HDiv.push m.pi E = E := hER
  set E' := E - (g - 1) • Finsupp.single m.P0 (1 : ℤ) with hE'
  set P := HDiv.push m.pi.inv D with hPdef
  have hrat : ∀ W, E (HPlace.push m.pi W) = E W := by
    intro W
    have h := HDiv.push_apply m.pi E W
    rw [hER'] at h
    exact h
  have hfix : ∀ W, (E W ≠ 0 ∨ W = m.P0) → D W = 0 := by
    rintro W (hW | rfl)
    · obtain ⟨i, hi0, hic, hiW⟩ := exists_iterate_push_eq_le_card_support m.pi E hER' W hW
      have hc := card_support_le_deg₂ hD1 E hEpos
      exact hT.off i W hi0 (by omega) hiW
    · exact hT.off 1 m.P0 one_pos (by omega) (by simpa using m.P0_rat)
  have hsupp : ∀ W, E' W ≠ 0 → (E W ≠ 0 ∨ W = m.P0) := by
    intro W hW
    by_contra hc
    push Not at hc
    apply hW
    simp [hE', Ne.symm hc.2, hc.1]
  have hoff : ∀ W, E' W ≠ 0 → D W = 0 ∧ D (HPlace.push m.pi W) = 0 := by
    intro W hW
    refine ⟨hfix W (hsupp W hW), hfix _ ?_⟩
    rcases hsupp W hW with h | h
    · left; rw [hrat]; exact h
    · right; rw [h]; exact m.P0_rat
  have hPapp : ∀ W, P W = D (HPlace.push m.pi W) := fun W => hDiv_push_inv_apply m.pi D W
  have hdat : m.IsCharDatum (-(HDiv.push m.pi.inv M)) E' (-P) a := by
    refine ⟨?_, hT.ne, ?_, ?_⟩
    · have h := neg_mem (push_mem_Prin m.pi.inv hT.cls)
      convert h using 1
      rw [map_sub]; abel
    · convert hT.div using 1
      rw [map_neg, hDiv_push_push_inv₂, smul_neg]; abel
    · intro W hW
      obtain ⟨h1, h2⟩ := hoff W hW
      refine ⟨?_, ?_⟩
      · rw [Finsupp.neg_apply, hPapp, h2, neg_zero]
      · rw [map_neg, hDiv_push_push_inv₂, Finsupp.neg_apply, h1, neg_zero]
  have hx : ∃ p : HDiv k F × F, m.IsCharDatum (-(HDiv.push m.pi.inv M)) E' p.1 p.2 := ⟨(-P, a), hdat⟩
  have hE'rat : m.IsRat E' := by
    show HDiv.push m.pi E' = E'
    have hs : HDiv.push m.pi (Finsupp.single m.P0 (1 : ℤ)) = Finsupp.single m.P0 1 := by
      simp [HDiv.push, Finsupp.mapDomain_single, m.P0_rat]
    rw [hE', map_sub, map_zsmul, hER', hs]
  have hE'deg : E'.deg = 0 := by
    have h1 : HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = 1 := by
      simp [HDiv.deg, Finsupp.sum_single_index, hD1]
    show degHom k F (E - (g - 1) • Finsupp.single m.P0 (1 : ℤ)) = 0
    rw [map_sub, map_zsmul]
    show HDiv.deg E - (g - 1) • HDiv.deg (Finsupp.single m.P0 (1 : ℤ)) = 0
    rw [h1, hEdeg, smul_eq_mul, mul_one, sub_self]
  rw [FrobeniusModel.ch, dif_pos hx,
    divisorValue_eq_of_isCharDatum hF m hU hC hE'rat hE'deg hx.choose_spec hdat]
  have va : ∀ W, (E W ≠ 0 ∨ W = m.P0) → W.1.valuation a = 1 := by
    intro W hW
    have h1 := hfix W hW
    have h2 : D (HPlace.push m.pi W) = 0 := by
      apply hfix
      rcases hW with h | h
      · left; rw [hrat]; exact h
      · right; rw [h]; exact m.P0_rat
    exact valuation_eq_one_of_isDivOf_eq_zero (hU W) hT.div (by simp [h1, ← hPdef, hPapp, h2])
  have hsplit : E' = E + Finsupp.single m.P0 (-(g - 1)) := by
    rw [hE', Finsupp.smul_single, smul_eq_mul, mul_one, sub_eq_add_neg, Finsupp.single_neg]
  rw [hsplit, divisorValue_add hF (fun W hW => va W (Or.inl hW))
    (fun W hW => va W (Or.inr (by
      by_contra hc
      exact hW (by simp [Ne.symm hc]))))]
  have hs : DivisorValue a (Finsupp.single m.P0 (-(g - 1))) = 1 := by
    unfold DivisorValue
    rw [Finsupp.prod_single_index (zpow_zero _), hT.norm, one_zpow]
  rw [hs, mul_one]

end

end O
end PadicSections
