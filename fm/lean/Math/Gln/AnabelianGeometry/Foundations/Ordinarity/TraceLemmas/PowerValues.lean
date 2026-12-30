import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.ValueNonzero
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceLemmas.EvaluationMultiplicative

universe u

namespace PadicSections
namespace O
open PadicSections.B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem apply_mem_place_push (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (b : F) (hb : b ∈ V.1) :
    s.σ b ∈ (HPlace.push s V).1 := by
  simp [HPlace.push, ValuationSubring.mem_comap, hb]

theorem symm_apply_mem_of_mem_place_push (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (c : F) (hc : c ∈ (HPlace.push s V).1) :
    s.σ.symm c ∈ V.1 := by
  simpa [HPlace.push, ValuationSubring.mem_comap] using hc

theorem iterate_mem_iterate_push_place (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (j : ℕ) (b : F) (hb : b ∈ V.1) :
    (⇑s.σ)^[j] b ∈ ((HPlace.push s)^[j] V).1 := by
  induction j with
  | zero => exact hb
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact apply_mem_place_push s _ _ ih

theorem symm_iterate_mem_of_mem_iterate_push (s : ConstantPreservingAut₃ k F) (V : HPlace k F) (j : ℕ) (c : F)
    (hc : c ∈ ((HPlace.push s)^[j] V).1) : (⇑s.σ.symm)^[j] c ∈ V.1 := by
  induction j generalizing c with
  | zero => exact hc
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply'] at hc
    exact ih _ (symm_apply_mem_of_mem_place_push s _ _ hc)

theorem iterate_apply_iterate_symm₂ (s : ConstantPreservingAut₃ k F) (j : ℕ) (c : F) :
    (⇑s.σ)^[j] ((⇑s.σ.symm)^[j] c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply, ih]

theorem place_push_inv_inv (s : ConstantPreservingAut₃ k F) (V : HPlace k F) :
    HPlace.push s.inv.inv V = HPlace.push s V := by
  apply Subtype.ext
  ext x
  simp [HPlace.push, ConstantPreservingAut₃.inv, ValuationSubring.mem_comap]

theorem placeValue_pow_eq [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) (b : F)
    (hb : b ∈ V.1) (N : ℕ) : PlaceValue₂ V (b ^ N) = PlaceValue₂ V b ^ N := by
  induction N with
  | zero => simp [placeValue_one_eq_one₂]
  | succ N ih =>
    rw [pow_succ, placeValue_mul₄ hF V (V.1.pow_mem hb N) hb, ih, pow_succ]

theorem placeValue_prod_range [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) (b : ℕ → F)
    (n : ℕ) (hb : ∀ j < n, b j ∈ V.1) :
    (∏ j ∈ Finset.range n, b j) ∈ V.1 ∧
      PlaceValue₂ V (∏ j ∈ Finset.range n, b j) = ∏ j ∈ Finset.range n, PlaceValue₂ V (b j) := by
  induction n with
  | zero => simp [placeValue_one_eq_one₂, V.1.one_mem]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
    have hn := hb n (Nat.lt_succ_self n)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ⟨V.1.mul_mem _ _ h1 hn, by rw [placeValue_mul₄ hF V h1 hn, h2]⟩

theorem placeValue_iterate_frobenius [IsAlgClosed k] (hF : IsFunField k F) {q : ℕ} (m : FrobeniusModel q k F)
    (V : HPlace k F) (b : F) (hb : b ∈ V.1) (j : ℕ) :
    PlaceValue₂ ((HPlace.push m.pi)^[j] V) ((⇑m.pi.σ)^[j] b) = PlaceValue₂ V b ^ (m.Q ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      placeValue_push_frobenius hF m _ (iterate_mem_iterate_push_place m.pi V j b hb), ih, ← pow_mul, pow_succ]

end

theorem iteratedValueEqOrbitSumValue_holds (q : ℕ) : IteratedValueEqOrbitSumValue.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 hgq m hPD _ D a ha hD i x hi hx hoff
  classical
  set y : ℕ → HPlace k F := fun j => (HPlace.push m.pi)^[j] x with hy
  have hB : ∀ j < i, (D - m.Q • HDiv.push m.pi.inv D) (y j) = 0 := by
    intro j hj
    have h1 : D (y j) = 0 := hoff j hj
    have h2 : HDiv.push m.pi.inv D (y j) = 0 := by
      rw [divisor_push_apply, place_push_inv_inv]
      have e : HPlace.push m.pi (y j) = (HPlace.push m.pi)^[j + 1] x := by
        simp only [hy]; rw [Function.iterate_succ_apply']
      rw [e]
      rcases Nat.lt_or_ge (j + 1) i with h | h
      · exact hoff _ h
      · have : j + 1 = i := le_antisymm hj h
        rw [this, hx]
        exact hoff 0 hi
    simp [Finsupp.sub_apply, Finsupp.smul_apply, h1, h2]
  have hv : ∀ j < i, (y j).1.valuation a = 1 := fun j hj =>
    valuation_eq_one_of_isDivOf_eq_zero (exists_isUnif_of_frobeniusModel q hPD k F hq hk hF g hg hg2 hgq m (y j)) hD (hB j hj)
  have hmem : ∀ j < i, a ∈ (y j).1 := fun j hj =>
    ((y j).1.valuation_le_one_iff a).1 (hv j hj).le
  have hne : ∀ j < i, PlaceValue₂ (y j) a ≠ 0 := fun j hj => placeValue_ne_zero_of_valuation_eq_one hF (y j) (hv j hj)
  have hbm : ∀ j < i, (⇑m.pi.σ.symm)^[j] a ∈ x.1 := fun j hj =>
    symm_iterate_mem_of_mem_iterate_push m.pi x j a (hmem j hj)
  have hfac : ∀ j < i, PlaceValue₂ x (((⇑m.pi.σ.symm)^[j] a) ^ (m.Q ^ j)) = PlaceValue₂ (y j) a := by
    intro j hj
    rw [placeValue_pow_eq hF x _ (hbm j hj), ← placeValue_iterate_frobenius hF m x _ (hbm j hj) j,
      iterate_apply_iterate_symm₂]
  obtain ⟨_, hprod⟩ := placeValue_prod_range hF x (fun j => ((⇑m.pi.σ.symm)^[j] a) ^ (m.Q ^ j)) i
    (fun j hj => x.1.pow_mem (hbm j hj) _)
  unfold FrobeniusModel.powFn
  rw [hprod, Finset.prod_congr rfl (fun j hj => hfac j (Finset.mem_range.1 hj))]
  have hev : ∀ n ≤ i, DivisorValue a (PlaceOrbitSum m.pi n x) = ∏ j ∈ Finset.range n, PlaceValue₂ (y j) a := by
    intro n
    induction n with
    | zero => intro _; simp [PlaceOrbitSum, DivisorValue]
    | succ n ih =>
      intro hn
      have hsupp : ∀ V, (PlaceOrbitSum m.pi n x) V ≠ 0 → PlaceValue₂ V a ≠ 0 := by
        intro V hV
        unfold PlaceOrbitSum at hV
        rw [Finsupp.finsetSum_apply] at hV
        obtain ⟨j, hj, hjV⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
        have hjy : y j = V := by
          by_contra hc
          exact hjV (Finsupp.single_eq_of_ne (Ne.symm hc))
        rw [← hjy]
        exact hne j (lt_of_lt_of_le (Finset.mem_range.1 hj) (Nat.le_of_succ_le hn))
      have hsing : ∀ V, (Finsupp.single (y n) (1 : ℤ)) V ≠ 0 → PlaceValue₂ V a ≠ 0 := by
        intro V hV
        have hjy : y n = V := by
          by_contra hc
          exact hV (Finsupp.single_eq_of_ne (Ne.symm hc))
        rw [← hjy]
        exact hne n hn
      have e : PlaceOrbitSum m.pi (n + 1) x = PlaceOrbitSum m.pi n x + Finsupp.single (y n) 1 := by
        unfold PlaceOrbitSum; rw [Finset.sum_range_succ]
      rw [e, divisorEvalMul_holds q k F hq hk hF g hg hg2 hgq m a _ _ hsupp hsing, ih (Nat.le_of_succ_le hn),
        Finset.prod_range_succ]
      congr 1
      unfold DivisorValue
      rw [Finsupp.prod_single_index (by simp), zpow_one]
  exact (hev i le_rfl).symm

end O
end PadicSections
