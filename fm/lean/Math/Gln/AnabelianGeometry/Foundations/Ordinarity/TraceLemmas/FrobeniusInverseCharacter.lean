import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero
import Gln.AnabelianGeometry.Foundations.Ordinarity.CharacterValues.Reciprocity

universe u

namespace PadicSections
namespace O
open PadicSections.B

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem push_push_inv_hDiv (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s (HDiv.push s.inv D) = D := by
  ext V
  conv_lhs => rw [← HPlace.push_inv s V]
  rw [HDiv.push_apply, HDiv.push_apply]

private theorem divisor_push_inv_cancel (s : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push s.inv (HDiv.push s D) = D := by
  ext V
  conv_lhs => rw [← HPlace.inv_push s V]
  rw [HDiv.push_apply, HDiv.push_apply]

private theorem frobenius_ringHom_map_finsum_mem {ι R : Type*} [Field R] (φ : R →+* R) (S : Set ι) (f : ι → R) :
    φ (∑ᶠ i ∈ S, f i) = ∑ᶠ i ∈ S, φ (f i) := by
  rw [finsum_mem_def, finsum_mem_def]
  have e : (fun i => φ (S.indicator f i)) = S.indicator (fun i => φ (f i)) := by
    ext i; by_cases h : i ∈ S <;> simp [h]
  have hs : Function.support (fun i => φ (S.indicator f i)) = Function.support (S.indicator f) :=
    Function.support_comp_eq φ (map_eq_zero_iff φ φ.injective) _
  by_cases hf : (Function.support (S.indicator f)).Finite
  · rw [map_finsum φ hf, e]
  · rw [finsum_of_infinite_support hf, map_zero, ← e, finsum_of_infinite_support (by rwa [hs])]

private theorem divisorValue_indep_of_isCharDatum {q : ℕ} [IsAlgClosed k] (hF : IsFunField k F) (m : FrobeniusModel q k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hC : ∀ f : F, f ≠ 0 → IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c)
    {M E D1 D2 : HDiv k F} {h1 h2 : F} (hE : m.IsRat E) (hd : E.deg = 0)
    (d1 : m.IsCharDatum M E D1 h1) (d2 : m.IsCharDatum M E D2 h2) : DivisorValue h1 E = DivisorValue h2 E := by
  obtain ⟨c1, h10, hh1, o1⟩ := d1
  obtain ⟨c2, h20, hh2, o2⟩ := d2
  obtain ⟨u, hu0, hu⟩ : D2 - D1 ∈ Prin k F := by
    have := sub_mem c2 c1; rwa [sub_sub_sub_cancel_right] at this
  have hpu := isDivOf_map_push m.pi hu
  have hQu := isDivOf_pow_nsmul₁₀ hu m.Q
  have hpu0 : m.pi.σ u ≠ 0 := by simpa using hu0
  have hb0 : h1 * u ^ m.Q ≠ 0 := mul_ne_zero h10 (pow_ne_zero _ hu0)
  have hw : IsDivOf k F (h2 * m.pi.σ u / (h1 * u ^ m.Q)) 0 := by
    have := isDivOf_div_sub₃ (isDivOf_mul_add₁₇ hh2 hpu) (isDivOf_mul_add₁₇ hh1 hQu)
    have e : m.Q • D2 - HDiv.push m.pi D2 + HDiv.push m.pi (D2 - D1) -
        (m.Q • D1 - HDiv.push m.pi D1 + m.Q • (D2 - D1)) = 0 := by
      simp only [map_sub, smul_sub]; abel
    rwa [e] at this
  have hw0 : h2 * m.pi.σ u / (h1 * u ^ m.Q) ≠ 0 := div_ne_zero (mul_ne_zero h20 hpu0) hb0
  obtain ⟨c, hc⟩ := hC _ hw0 hw
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact hw0 hc
  have key : h2 * m.pi.σ u = algebraMap k F c * (h1 * u ^ m.Q) := by
    rw [← hc, div_mul_cancel₀ _ hb0]
  have vh1 : ∀ V, E V ≠ 0 → V.1.valuation h1 = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hh1 (by simp [(o1 V hV).1, (o1 V hV).2])
  have vh2 : ∀ V, E V ≠ 0 → V.1.valuation h2 = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hh2 (by simp [(o2 V hV).1, (o2 V hV).2])
  have vu : ∀ V, E V ≠ 0 → V.1.valuation u = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hu (by simp [(o1 V hV).1, (o2 V hV).1])
  have vpu : ∀ V, E V ≠ 0 → V.1.valuation (m.pi.σ u) = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_eq_zero (hU V) hpu (by simp [map_sub, (o1 V hV).2, (o2 V hV).2])
  have mem : ∀ {x : F}, (∀ V, E V ≠ 0 → V.1.valuation x = 1) → ∀ V, E V ≠ 0 → x ∈ V.1 :=
    fun hx V hV => (V.1.valuation_le_one_iff _).1 (hx V hV).le
  have hx0 : DivisorValue u E ≠ 0 := by
    unfold DivisorValue Finsupp.prod
    exact Finset.prod_ne_zero_iff.2 fun V hV =>
      zpow_ne_zero _ (placeValue_ne_zero_of_valuation_eq_one hF V (vu V (Finsupp.mem_support_iff.1 hV)))
  have hev := congrArg (fun x => DivisorValue x E) key
  rw [divisorValue_mul hF (mem vh2) (mem vpu),
    divisorValue_mul hF (fun V _ => V.2.1 c) (fun V hV => mul_mem (mem vh1 V hV) (pow_mem (mem vu V hV) _)),
    divisorValue_mul hF (mem vh1) (fun V hV => pow_mem (mem vu V hV) _),
    divisorValue_pow hF (mem vu), divisorValue_algebraMap_of_deg_eq_zero PadicSections.V.CPDeg1_all hF hc0 hd, one_mul] at hev
  have hpe : DivisorValue (m.pi.σ u) E = DivisorValue u E ^ m.Q := by
    conv_lhs => rw [← hE]
    exact divisorValue_push_frobenius hF m (mem vu)
  rw [hpe] at hev
  exact (mul_right_cancel₀ (pow_ne_zero _ hx0) hev).symm

private theorem exists_isCharDatum_of_inKer {q : ℕ} [IsAlgClosed k] [CharP k q] (hq : q.Prime)
    (hk : ∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) (hF : IsFunField k F) (g : ℤ)
    (hg : IsGenus k F g) (hg2 : 2 ≤ g) (hgq : g < (q : ℤ)) (m : FrobeniusModel q k F)
    (hMv : MovingLemma.{u} q) {X : HDiv k F} (hX : m.InKer X) (E : HDiv k F) :
    ∃ (D : HDiv k F) (h : F), m.IsCharDatum X E D h := by
  classical
  let T : Set (HPlace k F) := ↑E.support ∪ HPlace.push m.pi.inv '' ↑E.support
  have hT : T.Finite := (Finset.finite_toSet _).union ((Finset.finite_toSet _).image _)
  obtain ⟨D, hDX, hDT⟩ := hMv k F hq hk hF g hg hg2 hgq m X T hT
  have h1 : HDiv.push m.pi D - m.Q • D ∈ Prin k F := by
    have e : HDiv.push m.pi D - m.Q • D =
        (HDiv.push m.pi X - m.Q • X) + (HDiv.push m.pi (D - X) - m.Q • (D - X)) := by
      simp only [map_sub, smul_sub]; abel
    rw [e]
    exact add_mem hX (sub_mem (push_mem_Prin _ hDX) (AddSubgroup.nsmul_mem _ hDX _))
  obtain ⟨h, h0, hh⟩ := neg_mem h1
  refine ⟨D, h, hDX, h0, by rwa [neg_sub] at hh, fun V hV => ⟨hDT V (Or.inl (by simpa using hV)), ?_⟩⟩
  rw [divisor_push_apply]
  exact hDT _ (Or.inr ⟨V, by simpa using hV, rfl⟩)

private theorem isCharDatum_push_inv_and_divisorValue_pow {q : ℕ} [IsAlgClosed k] (hF : IsFunField k F) (m : FrobeniusModel q k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {X E D : HDiv k F} {h : F} (hE : m.IsRat E)
    (d : m.IsCharDatum X E D h) :
    m.IsCharDatum (HDiv.push m.pi.inv X) E (HDiv.push m.pi.inv D) (m.pi.σ.symm h) ∧
      DivisorValue (m.pi.σ.symm h) E ^ m.Q = DivisorValue h E := by
  obtain ⟨c, h0, hh, o⟩ := d
  have hE' : ∀ V, E V ≠ 0 → E (HPlace.push m.pi V) ≠ 0 := fun V hV => by
    have := HDiv.push_apply m.pi E V
    rw [hE] at this
    rwa [this]
  have hd : IsDivOf k F (m.pi.σ.symm h)
      (m.Q • HDiv.push m.pi.inv D - HDiv.push m.pi (HDiv.push m.pi.inv D)) := by
    have := isDivOf_map_push m.pi.inv hh
    rw [map_sub, map_nsmul, divisor_push_inv_cancel] at this
    rw [push_push_inv_hDiv]
    exact this
  have hoff : ∀ V, E V ≠ 0 → HDiv.push m.pi.inv D V = 0 ∧
      HDiv.push m.pi (HDiv.push m.pi.inv D) V = 0 := fun V hV => by
    refine ⟨?_, by rw [push_push_inv_hDiv]; exact (o V hV).1⟩
    have e : HDiv.push m.pi.inv D V = D (HPlace.push m.pi V) := by
      conv_lhs => rw [← HPlace.inv_push m.pi V]
      exact HDiv.push_apply _ _ _
    rw [e]; exact (o _ (hE' V hV)).1
  refine ⟨⟨?_, ?_, hd, hoff⟩, ?_⟩
  · rw [← map_sub]; exact push_mem_Prin _ c
  · simpa using h0
  · have hv : ∀ V, E V ≠ 0 → m.pi.σ.symm h ∈ V.1 := fun V hV =>
      (V.1.valuation_le_one_iff _).1
        (valuation_eq_one_of_isDivOf_eq_zero (hU V) hd (by simp [(hoff V hV).1, (hoff V hV).2])).le
    rw [← divisorValue_push_frobenius hF m hv, RingEquiv.apply_symm_apply, hE]

private theorem pairingChar_eq_divisorValue_of_datum {q : ℕ} [IsAlgClosed k] (hF : IsFunField k F) (m : FrobeniusModel q k F)
    (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hC : ∀ f : F, f ≠ 0 → IsDivOf k F f 0 → ∃ c : k, f = algebraMap k F c)
    {M E D : HDiv k F} {h : F} (hE : m.IsRat E) (hd : E.deg = 0) (d : m.IsCharDatum M E D h) :
    m.ch M E = DivisorValue h E := by
  have hx : ∃ p : HDiv k F × F, m.IsCharDatum M E p.1 p.2 := ⟨(D, h), d⟩
  unfold FrobeniusModel.ch
  rw [dif_pos hx]
  exact divisorValue_indep_of_isCharDatum hF m hU hC hE hd hx.choose_spec d

theorem charSumFrobeniusInvPow_holds (q : ℕ) : CharSumFrobeniusInvPow.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hPD _ hCn hMv X hX
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t := fun V =>
    exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m V
  have hC := hCn k F hq hk hF g hg hg2 hgq m
  have hQ : ∀ x : k, x ^ m.Q = iterateFrobenius k q m.s x := fun x => by
    rw [iterateFrobenius_def]; rfl
  unfold FrobeniusModel.cCoef
  rw [hQ, frobenius_ringHom_map_finsum_mem]
  refine finsum_mem_congr rfl fun E hE => ?_
  obtain ⟨hEr, -, hEd⟩ := hE
  rw [← hQ]
  have hs : HDiv.push m.pi (Finsupp.single m.P0 (1 : ℤ)) = Finsupp.single m.P0 1 := by
    simp [HDiv.push, Finsupp.mapDomain_single, m.P0_rat]
  have hr : m.IsRat (E - (g - 1) • Finsupp.single m.P0 (1 : ℤ)) := by
    show HDiv.push m.pi _ = _
    rw [map_sub, map_zsmul, hEr, hs]
  have hd : (E - (g - 1) • Finsupp.single m.P0 (1 : ℤ)).deg = 0 := by
    have h1 : HDiv.deg (Finsupp.single m.P0 (1:ℤ) : HDiv k F) = 1 := by
      simp [HDiv.deg, Finsupp.sum_single_index, PadicSections.V.CPDeg1_all k F hF m.P0]
    change degHom k F (E - (g - 1) • Finsupp.single m.P0 (1 : ℤ)) = 0
    rw [map_sub, map_zsmul]
    change E.deg - (g - 1) • HDiv.deg (Finsupp.single m.P0 (1:ℤ) : HDiv k F) = 0
    rw [hEd, h1]; simp
  obtain ⟨D, h, dat⟩ := exists_isCharDatum_of_inKer hq hk hF g hg hg2 hgq m hMv hX
    (E - (g - 1) • Finsupp.single m.P0 (1 : ℤ))
  obtain ⟨dat', hval⟩ := isCharDatum_push_inv_and_divisorValue_pow hF m hU hr dat
  rw [pairingChar_eq_divisorValue_of_datum hF m hU hC hr hd dat', pairingChar_eq_divisorValue_of_datum hF m hU hC hr hd dat, hval]

end O
end PadicSections
