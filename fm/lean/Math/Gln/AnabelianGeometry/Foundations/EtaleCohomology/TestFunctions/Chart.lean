import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.TestFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.GL1Converse
import Gln.AnabelianGeometry.Foundations.Valuations.Places.InfinitelyMany
noncomputable section
open Classical Filter MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.IsCompactTestForm
open HE B
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
def pl (ka : Type) [Field ka] [Finite ka] [Algebra ka K] (V : ValuationSubring K) (h : V ≠ ⊤) : HPlace ka K := ⟨V, CapGL1AConvA.const_mem V, h⟩
theorem ev_mem {σ : Type} (t : σ → K) (V : ValuationSubring K) (h : ∀ i, t i ∈ V) (P : MvPolynomial σ ka) : aeval t P ∈ V := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using CapGL1AConvA.const_mem V a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h i)
omit [Finite ka] in
theorem unif_pos {V : HPlace ka K} {t : K} (h : IsUnif V t) : 0 < V.1.valuation t := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V.1 := by
    by_contra hn; push Not at hn; exact V.2.2 (eq_top_iff.2 fun a _ => hn a)
  have h1 : 1 < V.1.valuation a := not_le.1 fun h' => ha ((V.1.valuation_le_one_iff a).1 h')
  have h2 := h.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1)
  rw [map_inv₀] at h2
  exact (inv_pos.2 (zero_lt_one.trans h1)).trans_le h2
include hK
theorem ord {V : HPlace ka K} {t : K} (h : IsUnif V t) {a : K} (ha : a ≠ 0) : ∃ n : ℤ, V.1.valuation a = V.1.valuation t ^ n := by
  obtain ⟨D, hD⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.1 a ha
  exact ⟨_, hD V t h⟩
theorem arch {V : ValuationSubring K} {w : K} (hw : 1 < V.valuation w) (b : K) : ∀ᶠ n in atTop, V.valuation b < V.valuation (w ^ n) := by
  have hV : V ≠ ⊤ := by rintro rfl; exact hw.not_ge ((ValuationSubring.valuation_le_one_iff _ _).2 trivial)
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).1 (pl ka V hV)
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  by_cases hb : b = 0
  · exact Eventually.of_forall fun n => by rw [hb, map_zero, map_pow]; exact pow_pos (zero_lt_one.trans hw) n
  obtain ⟨i, hi : V.valuation w = V.valuation t ^ i⟩ := ord hK ht hw0
  obtain ⟨j, hj : V.valuation b = V.valuation t ^ j⟩ := ord hK ht hb
  have h0 : 0 < V.valuation t := unif_pos ht
  have h1 : V.valuation t < 1 := ht.1
  rw [hi, one_lt_zpow_iff_right_of_lt_one₀ h0 h1] at hw
  filter_upwards [eventually_gt_atTop j.natAbs] with n hn
  rw [map_pow, hi, hj, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1]
  have : -j < n := by omega
  nlinarith
theorem fin_ne {a : K} (ha : a ≠ 0) : {V : ValuationSubring K | V.valuation a ≠ 1}.Finite := by
  obtain ⟨D, hD⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.1 a ha
  refine (D.support.finite_toSet.image (·.1)).subset fun V hV => ?_
  have h : V ≠ ⊤ := by
    rintro rfl
    refine hV (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 trivial) ?_)
    have := (ValuationSubring.valuation_le_one_iff ⊤ a⁻¹).2 trivial
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ha)] at this
  obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).1 (pl ka V h)
  refine ⟨pl ka V h, Finsupp.mem_support_iff.2 fun h0 => hV ?_, rfl⟩
  have := hD _ t ht
  rwa [h0, zpow_zero] at this
theorem pole (R : Subsemiring K) (T : Set (ValuationSubring K)) (hT : T.Finite) (h : ∀ V ∈ T, ∃ b ∈ R, 1 < V.valuation b) : ∃ w ∈ R, ∀ V ∈ T, 1 < V.valuation w := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨0, R.zero_mem, by simp⟩
  | @insert V T _ hT ih =>
    obtain ⟨w, hw, h1⟩ := ih fun W hW => h W (Or.inr hW)
    obtain ⟨b, hb, h2⟩ := h V (Or.inl rfl)
    rcases lt_or_ge 1 (V.valuation w) with h3 | h3
    · exact ⟨w, hw, Set.forall_mem_insert.2 ⟨h3, h1⟩⟩
    obtain ⟨n, hn⟩ := ((eventually_all_finite hT).2 fun W hW => (arch hK (h1 W hW) b).and (arch hK (h1 W hW) 1)).exists
    refine ⟨w ^ n + b, R.add_mem (R.pow_mem hw n) hb, Set.forall_mem_insert.2 ⟨?_, fun W hW => ?_⟩⟩
    · rwa [Valuation.map_add_eq_of_lt_right]
      rw [map_pow]; exact (pow_le_one' h3 n).trans_lt h2
    · rw [Valuation.map_add_eq_of_lt_left _ (hn W hW).1]; simpa using (hn W hW).2
theorem prime_to {p : ℕ} (hp : 1 < p) (T : Set (ValuationSubring K)) (hT : T.Finite) : ∃ x : K, x ≠ 0 ∧ ∀ V ∈ T, V ≠ ⊤ → ∀ u, V.valuation x ≠ V.valuation (u ^ p) := by
  choose t ht using (FunctionFieldLFunctionRoots.base_holds ka K hK).1
  have hf : {V : HPlace ka K | V.1 ∈ T}.Finite := hT.preimage Subtype.val_injective.injOn
  obtain ⟨x, hx⟩ := (FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.2.1 hf.toFinset t t 2 fun V _ => ht V
  have key : ∀ V ∈ T, V ≠ ⊤ → ∀ u, V.valuation x ≠ V.valuation (u ^ p) := by
    intro V hV h u e
    have h0 : 0 < V.valuation (t (pl ka V h)) := unif_pos (ht (pl ka V h))
    have h1 : V.valuation (t (pl ka V h)) < 1 := (ht (pl ka V h)).1
    have h2 : V.valuation (x - t (pl ka V h)) < V.valuation (t (pl ka V h)) ^ (1 : ℤ) :=
      lt_of_le_of_lt (hx (pl ka V h) (hf.mem_toFinset.2 hV)) (zpow_lt_zpow_right_of_lt_one₀ h0 h1 (by norm_num))
    rw [zpow_one] at h2
    rw [Valuation.map_eq_of_sub_lt _ h2, map_pow] at e
    have hu : u ≠ 0 := by rintro rfl; rw [map_zero, zero_pow (by omega)] at e; exact h0.ne' e
    obtain ⟨i, hi : V.valuation u = V.valuation _ ^ i⟩ := ord hK (ht (pl ka V h)) hu
    rw [hi, ← zpow_natCast, ← zpow_mul] at e
    have := zpow_right_injective₀ h0 h1.ne ((zpow_one _).trans e)
    have := Int.eq_one_of_mul_eq_one_left (by omega) this.symm
    omega
  by_cases h0 : x = 0
  · exact ⟨1, one_ne_zero, fun V hV h => (key V hV h 0 (by rw [h0, zero_pow (by omega)])).elim⟩
  · exact ⟨x, h0, key⟩
omit hK
variable {C : CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S)
include h
omit [Finite ka] in
theorem frac (a : K) (ha : a ≠ 0) : ∃ b c : MvPolynomial (Fin C.m) ka, aeval C.t c ≠ 0 ∧ a * aeval C.t c = aeval C.t b := by
  obtain ⟨V, -, hV⟩ := (GoodPlacesInfinite.good_infinite h.2.2.2.1 (RingHom.id K) S h.2.2.2.2.1).nonempty
  have key : ∀ a ∈ V, ∃ b c : MvPolynomial (Fin C.m) ka, aeval C.t c ≠ 0 ∧ a * aeval C.t c = aeval C.t b := by
    intro a ha
    obtain ⟨b, hb, c, hc, h1, h2⟩ := (h.2.2.2.2.2.1 V hV).2 a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at hb hc
    obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
    exact ⟨b, c, fun e => by rw [show (aeval C.t).toRingHom c = 0 from e] at h1; simp at h1, h2⟩
  rcases V.mem_or_inv_mem a with h1 | h1
  · exact key a h1
  · obtain ⟨b, c, h2, h3⟩ := key _ h1
    exact ⟨c, b, h3 ▸ mul_ne_zero (inv_ne_zero ha) h2, by rw [← h3]; field_simp⟩
theorem vanish (T : Set (ValuationSubring K)) (hT : T.Finite) : ∃ v : MvPolynomial (Fin C.m) ka, aeval C.t v ≠ 0 ∧
    ∀ V ∈ T, V ≠ ⊤ → (∀ i, C.t i ∈ V) → V.valuation (aeval C.t v) < 1 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert V T _ hT ih =>
    obtain ⟨v, h0, hv⟩ := ih
    by_cases hV : V = ⊤
    · exact ⟨v, h0, Set.forall_mem_insert.2 ⟨fun e => (e hV).elim, hv⟩⟩
    obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K h.2.2.2.1).1 (pl ka V hV)
    have ht0 : t ≠ 0 := (Valuation.pos_iff _).1 (unif_pos ht)
    obtain ⟨b, c, h1, h2⟩ := frac h t ht0
    refine ⟨b * v, by rw [map_mul, ← h2]; exact mul_ne_zero (mul_ne_zero ht0 h1) h0, Set.forall_mem_insert.2 ⟨fun _ hm => ?_, fun W hW e hm => ?_⟩⟩
    · rw [map_mul, ← h2, mul_assoc, ← map_mul, map_mul]
      exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (ev_mem _ V hm _))).trans_lt ht.1
    · rw [map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (ev_mem _ W hm _))).trans_lt (hv W hW e hm)
theorem chart {D : ℕ} (m : Fin D → K) : ∃ (S' : ValuationSubringSet K) (v u : MvPolynomial (Fin C.m) ka) (f : K), S ⊆ S' ∧ S'.Finite ∧ (∃ V ∈ S', V ∉ S ∧ V ≠ ⊤) ∧
    aeval C.t v ≠ 0 ∧ f * aeval C.t v = aeval C.t u ∧ (∀ V ∉ S', V.valuation (aeval C.t v) = 1) ∧ ∀ V ∈ S', V ≠ ⊤ →
      ((∀ i, C.t i ∈ V) → V.valuation (aeval C.t v) < 1) ∧ 1 < V.valuation f ∧ (∀ i, V.valuation (m i) < V.valuation f) ∧ ∀ u, V.valuation f ≠ V.valuation (u ^ C.p) := by
  have hK := h.2.2.2.1
  obtain ⟨V₀, hV₀, hV₁⟩ := (GoodPlacesInfinite.good_infinite hK (RingHom.id K) S h.2.2.2.2.1).nonempty
  obtain ⟨v, h0, hv⟩ := vanish h _ (h.2.2.2.2.1.insert V₀)
  let S' : ValuationSubringSet K := S ∪ {V | V.valuation (aeval C.t v) ≠ 1}
  have hS' : S'.Finite := h.2.2.2.2.1.union (fin_ne hK h0)
  have hlt : ∀ V ∈ S', V ≠ ⊤ → (∀ i, C.t i ∈ V) → V.valuation (aeval C.t v) < 1 := by
    rintro V (hV | hV) e hm
    · exact hv V (Or.inr hV) e hm
    · exact lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (ev_mem _ V hm _)) hV
  let R : Subsemiring K :=
    { carrier := {x | ∃ (k : ℕ) (u : MvPolynomial (Fin C.m) ka), x * aeval C.t v ^ k = aeval C.t u}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨k, u, e⟩ ⟨k', u', e'⟩
        exact ⟨k + k', u * v ^ k' + u' * v ^ k, by simp only [map_add, map_mul, map_pow, ← e, ← e']; ring⟩
      mul_mem' := by
        rintro a b ⟨k, u, e⟩ ⟨k', u', e'⟩
        exact ⟨k + k', u * u', by simp only [map_mul, ← e, ← e']; ring⟩ }
  have hT := hS'.inter_of_left {V | V ≠ ⊤}
  obtain ⟨w, hw, hw1⟩ := pole hK R _ hT (by
    rintro V ⟨hV, e⟩
    by_cases hm : ∀ i, C.t i ∈ V
    · exact ⟨(aeval C.t v)⁻¹, ⟨1, 1, by simp [h0]⟩, by rw [map_inv₀]; exact (one_lt_inv₀ ((Valuation.pos_iff _).2 h0)).2 (hlt V hV e hm)⟩
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      exact ⟨C.t i, ⟨0, X i, by simp⟩, not_le.1 fun h' => hi ((V.valuation_le_one_iff _).1 h')⟩)
  obtain ⟨x, hx0, hx⟩ := prime_to hK h.1.one_lt S' hS'
  obtain ⟨b, c, hc, hb⟩ := frac h x hx0
  obtain ⟨q, hq⟩ : ∃ q, C.p = q + 1 := Nat.exists_eq_succ_of_ne_zero h.1.ne_zero
  set y := x * aeval C.t c ^ C.p with hy
  have hy0 : y ≠ 0 := mul_ne_zero hx0 (pow_ne_zero _ hc)
  have hyR : y ∈ R := ⟨0, b * c ^ q, by rw [hy, hq, map_mul, map_pow, ← hb]; ring⟩
  have hwp : ∀ V ∈ S' ∩ {V | V ≠ ⊤}, 1 < V.valuation (w ^ C.p) := fun V hV => by rw [map_pow]; exact one_lt_pow₀ (hw1 V hV) h.1.ne_zero
  obtain ⟨n, hn⟩ := ((eventually_all_finite hT).2 fun V hV => (arch hK (hwp V hV) (1 / y)).and (eventually_all.2 fun i => arch hK (hwp V hV) (m i / y))).exists
  obtain ⟨k, u, e⟩ := R.mul_mem (R.pow_mem (R.pow_mem hw C.p) n) hyR
  refine ⟨S', v ^ (k + 1), u * v, (w ^ C.p) ^ n * y, Set.subset_union_left, hS', ⟨V₀, Or.inr (hv V₀ (Or.inl rfl) hV₀ (h.2.2.2.2.2.1 V₀ hV₁).1).ne, hV₁, hV₀⟩,
    by rw [map_pow]; exact pow_ne_zero _ h0, by rw [map_pow, map_mul, ← e]; ring, fun V hV => ?_, fun V hV e => ⟨fun hm => ?_, ?_, fun i => ?_, fun z ez => ?_⟩⟩
  · rw [map_pow, map_pow, not_not.1 fun e => hV (Or.inr e), one_pow]
  · rw [map_pow, map_pow]; exact pow_lt_one₀ zero_le (hlt V hV e hm) (by omega)
  · have := (hn V ⟨hV, e⟩).1
    rwa [map_div₀, div_lt_iff₀ ((Valuation.pos_iff _).2 hy0), map_one, ← map_mul] at this
  · have := (hn V ⟨hV, e⟩).2 i
    rwa [map_div₀, div_lt_iff₀ ((Valuation.pos_iff _).2 hy0), ← map_mul] at this
  · have hw0 : w ≠ 0 := fun e0 => by simpa [e0] using hw1 V ⟨hV, e⟩
    refine hx V hV e (z / (w ^ n * aeval C.t c)) ?_
    rw [div_pow, map_div₀, ← ez, ← map_div₀]
    congr 1
    rw [hy, mul_pow, ← pow_mul, ← pow_mul, mul_comm n]; field_simp
end PadicSections.G.FunctionFieldLanglands.IsCompactTestForm
