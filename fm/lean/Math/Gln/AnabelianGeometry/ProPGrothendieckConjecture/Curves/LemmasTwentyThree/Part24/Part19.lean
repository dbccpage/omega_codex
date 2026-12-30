import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part18

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H ProPGrothendieck.CurveTowers.W.X Finset
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {W W' : ValuationSubring X.E} {s s' a f : X.E}
theorem valuation_parameter_eq_valuation_parameter (h : X.IsParameterAtPlace W s) (h' : X.IsParameterAtPlace W s') : W.valuation s = W.valuation s' := le_antisymm (h'.2.2.2 _ h.2.2.1) (h.2.2.2 _ h'.2.2.1)
theorem valuation_lt_one_iff_inv_notMem₃ {y : X.E} (y0 : y ≠ 0) : W.valuation y < 1 ↔ y⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 y0))]
theorem exists_fixed_pBasis_expansion (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) (V : OpenSubgroup X.F) (hs : X.IsParameterAtPlace W s) (f : X.IsFixedBySubgroup₆ V a) :
    ∃ b : Fin p → X.E, (∀ i, X.IsFixedBySubgroup₆ V (b i)) ∧ a = ∑ i, b i ^ p * s ^ i.1 := by
  have := Fact.mk hp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  obtain ⟨r, l⟩ := p2_loc hs ev
  obtain ⟨b, e⟩ := ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, (hK s).2 fun γ _ => hs.2.1 γ trivial⟩ r l ⟨a, (hK a).2 f⟩).2
  change a = ∑ i, b i ^ p * s ^ i.1 at e
  refine ⟨b, fun i γ m => by_contra fun n => l.s0 ?_, e⟩
  have e' := f γ m
  rw [e, smul_sum, ← sub_eq_zero, ← sum_sub_distrib] at e'
  simp only [smul_mul', smul_pow', hs.2.1 γ trivial, ← sub_mul, ← sub_pow_char] at e'
  have := l.bas (a := fun j => s⁻¹ / (γ • b i - b i) * (γ • b j - b j)) (by
    simp only [mul_pow, mul_assoc, ← mul_sum, e', mul_zero]
    exact zero_mem W) i
  simpa [sub_ne_zero.2 n] using this
theorem derivation_level_map_chain_rule (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) (hs : X.IsParameterAtPlace W s) {V : OpenSubgroup X.F} {σ β} (be : IsLevelMapOver X V σ β) (f : X.IsFixedBySubgroup₆ V a) :
    X.d (β a) = β (X.d a) * X.d (β X.x) := by
  have := Fact.mk hp
  obtain ⟨R, r⟩ := l4_R be
  have dk : ∀ a, X.IsFixedBySubgroup₆ V a → X.d a ∈ subfieldOfSubgroup V.toSubgroup := fun a f => fixed_derivation ok f
  have sk := l4_up V.toSubgroup hs.2.1
  have k : ∀ a, X.IsFixedBySubgroup₆ V a → ∃ u, β (X.d a) = u * β (X.d s) ∧ X.d (β a) = u * X.d (β s) := fun a f => by
    obtain ⟨b, m, rfl⟩ := exists_fixed_pBasis_expansion hp ok ev V hs f
    lift b to Fin p → subfieldOfSubgroup V.toSubgroup using m
    lift s to subfieldOfSubgroup V.toSubgroup using sk
    refine ⟨∑ i, R (b i) ^ p * (i.1 * R s ^ (i.1 - 1)), ?_, ?_⟩
    · have := r ((∑ i, b i ^ p * (i.1 * s ^ (i.1 - 1))) * ⟨_, dk s s.2⟩)
      rw [p2L.der]
      simpa [r ⟨_, dk s s.2⟩] using this.symm
    · have := r (∑ i, b i ^ p * s ^ i.1)
      rw [← r s, ← p2L.der]
      exact congrArg _ (by simpa using this.symm)
  obtain ⟨u, u1, u2⟩ := k a f
  obtain ⟨v, v1, v2⟩ := k _ (l4_up _ ok.2.2.2.1)
  rw [ok.2.2.2.2.1, show β 1 = 1 by simpa using be.2.1 1] at v1
  rw [u1, u2, v2]
  linear_combination (u * X.d (β s)) * v1
theorem derivation_parameter_ne_zero {V : Subgroup X.F} (q : ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, W.valuation (m / X.d s) = 1) (h : X.IsParameterAtPlace W s) : X.d s ≠ 0 := fun e => by
  obtain ⟨m, -, u⟩ := q W s h
  simp [e] at u
theorem logDeriv_div_sub_order_mul_inv_mem (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) (hs : X.IsParameterAtPlace W s) (d0 : X.d s ≠ 0) {n : ℤ} (f0 : f ≠ 0) (o : HasOrderAt₂ X W f n) :
    X.d f / f / X.d s - n * s⁻¹ ∈ W := by
  have := Fact.mk hp
  obtain ⟨r, l⟩ := p2_loc hs ev
  have s0 := p5_s0 hs
  have e := o s hs
  obtain ⟨y, rfl⟩ : ∃ y, f = y * s ^ n := ⟨f / s ^ n, (div_mul_cancel₀ _ (zpow_ne_zero _ s0)).symm⟩
  rw [map_mul, map_zpow₀, mul_eq_right₀ (zpow_ne_zero _ ((W.valuation.ne_zero_iff).2 s0))] at e
  have y0 := left_ne_zero_of_mul f0
  have := l.reg X.d ((W.valuation_le_one_iff y).1 e.le) ((exists_fixed_pBasis_expansion hp ok ev ⟨MulAction.stabilizer _ y, ok.2.2.1 y⟩ hs fun _ => id).imp fun _ => And.right)
  convert mul_mem this (show y⁻¹ ∈ W by rw [← W.valuation_le_one_iff, map_inv₀, e, inv_one]) using 1
  have := zpow_ne_zero n s0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ s0]
  simp only [smul_eq_mul, zsmul_eq_mul]
  field
theorem logDeriv_regular_iff_order_cast_eq_zero (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c) (q : ∀ s, X.IsParameterAtPlace W s → X.d s ≠ 0) (hs : X.IsParameterAtPlace W s) {n : ℤ} (f0 : f ≠ 0) (o : HasOrderAt₂ X W f n) :
    IsRegularFormAt X W (X.d f / f) ↔ (n : X.E) = 0 := by
  constructor
  · intro h
    by_contra c
    have a1 := sub_mem (h s hs) (logDeriv_div_sub_order_mul_inv_mem hp ok ev hs (q _ hs) f0 o)
    rw [sub_sub_cancel] at a1
    have a2 : ((n : X.E))⁻¹ ∈ W := by simpa using SurfaceActionLimitTower.A.place_algebraMap_mem hs.1 ((n : X.k)⁻¹)
    exact inv_notMem_of_valuation_lt_one hs.2.2.1 (p5_s0 hs) (by rw [← inv_mul_cancel_left₀ c s⁻¹]; exact mul_mem a2 a1)
  · intro h s' hs'
    have := logDeriv_div_sub_order_mul_inv_mem hp ok ev hs' (q _ hs') f0 o
    rwa [h, zero_mul, sub_zero] at this
theorem exists_place_mem_iff_of_two_embeddings {L : Type} [Field L] (i j : L →+* X.E) (hs : X.IsParameterAtPlace W s) (r : s ∈ i.range) (c : ∀ c, ∃ a c', j a = algebraMap X.k _ c ∧ i a = algebraMap X.k _ c') :
    ∃ W', IsPlaceTrivialOnConstants X.k W' ∧ ∀ a, j a ∈ W' ↔ i a ∈ W := by
  obtain ⟨W', e⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension j (W.comap i)
  have k : ∀ a, j a ∈ W' ↔ i a ∈ W := fun a => SetLike.ext_iff.1 e a
  refine ⟨W', SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed ?_ fun d => ?_, k⟩
  · rintro rfl
    obtain ⟨s, rfl⟩ := r
    exact inv_notMem_of_valuation_lt_one hs.2.2.1 (p5_s0 hs) (by simpa using (k s⁻¹).1 trivial)
  · obtain ⟨a, c', u, v⟩ := c d
    rw [← u, k, v]; exact SurfaceActionLimitTower.A.place_algebraMap_mem hs.1 _
section
variable {V : Subgroup X.F} {σ : X.k ≃+* X.k} {β : X.E → X.E} (be : IsLevelMapOver X V σ β)
include be
theorem exists_carriesValuationSubring (hs' : X.IsParameterAtPlace W' s') : ∃ W, carriesValuationSubring V β W W' := by
  obtain ⟨R, r⟩ := l4_R be
  obtain ⟨W, u, v⟩ := exists_place_mem_iff_of_two_embeddings R (subfieldOfSubgroup V).subtype hs' (let ⟨a, m, e⟩ := be.1.2.2 (l4_up V hs'.2.1); ⟨⟨a, m⟩, (r _).trans e⟩) fun c => ⟨⟨_, l4_c V c⟩, _, rfl, (r _).trans (be.2.1 c)⟩
  exact ⟨W, u, hs'.1, fun a h => by simpa [r] using (v ⟨a, h⟩).symm⟩
variable (M : carriesValuationSubring V β W W')
include M
theorem valuation_level_map_lt_one_iff {y : X.E} (hy : X.IsFixedBySubgroup₆ V y) : W'.valuation (β y) < 1 ↔ W.valuation y < 1 := by
  obtain ⟨R, r⟩ := l4_R be
  by_cases y0 : y = 0
  · subst y0
    have : β 0 = 0 := by simpa using (r 0).symm
    simp [this]
  have b0 : β y ≠ 0 := by
    rw [← r ⟨y, hy⟩]
    exact (map_ne_zero R).2 fun e => y0 (congrArg Subtype.val e)
  have bi : β y⁻¹ = (β y)⁻¹ := by
    have := map_inv₀ R ⟨y, hy⟩
    rwa [r, r] at this
  rw [valuation_lt_one_iff_inv_notMem₃ y0, valuation_lt_one_iff_inv_notMem₃ b0, ← bi, M.2.2 _ (inv_mem (show y ∈ subfieldOfSubgroup V from hy))]
theorem ev_level_map_iff {b : X.E} (hb : X.IsFixedBySubgroup₆ V b) (c : X.k) : X.HasValueAtPlace₈ W' (β b) (σ c) ↔ X.HasValueAtPlace₈ W b c := by
  obtain ⟨R, r⟩ := l4_R be
  have := map_sub R ⟨b, hb⟩ ⟨_, l4_c V c⟩
  rw [r, r, r, be.2.1] at this
  rw [CharPTower.HasValueAtPlace₈, CharPTower.HasValueAtPlace₈, ← valuation_level_map_lt_one_iff be M (sub_mem (show b ∈ subfieldOfSubgroup V from hb) (l4_c V c))]
  exact iff_of_eq (congrArg (fun t => W'.valuation t < 1) this.symm)
theorem order_level_map (hs : X.IsParameterAtPlace W s) (hs' : X.IsParameterAtPlace W' s') {n : ℤ} (ha : X.IsFixedBySubgroup₆ V a) (o : HasOrderAt₂ X W a n) : HasOrderAt₂ X W' (β a) n := by
  obtain ⟨R, r⟩ := l4_R be
  have sK : s ∈ subfieldOfSubgroup V := l4_up V hs.2.1
  have s0 := p5_s0 hs
  have v0 : W.valuation s ≠ 0 := (W.valuation.ne_zero_iff).2 s0
  have l1 : W'.valuation (β s) ≤ W'.valuation s' := hs'.2.2.2 _ ((valuation_level_map_lt_one_iff be M sK).2 hs.2.2.1)
  have l2 : W'.valuation s' ≤ W'.valuation (β s) := by
    obtain ⟨b, bK, e⟩ := be.1.2.2 (l4_up V hs'.2.1)
    have b1 : W.valuation b ≤ W.valuation s := hs.2.2.2 _ ((valuation_level_map_lt_one_iff be M bK).1 (e ▸ hs'.2.2.1))
    have b2 : b / s ∈ W := by rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ b1 zero_le
    have b3 := (M.2.2 _ (div_mem (show b ∈ subfieldOfSubgroup V from bK) sK)).2 b2
    have b4 := map_div₀ R ⟨b, bK⟩ ⟨s, sK⟩
    rw [r, r, r, e] at b4
    rw [show β (b / s) = _ from b4, ← W'.valuation_le_one_iff, map_div₀] at b3
    have p0 : 0 < W'.valuation (β s) := zero_lt_iff.2 ((W'.valuation.ne_zero_iff).2 (by
      rw [← r ⟨s, sK⟩]
      exact (map_ne_zero R).2 fun e => s0 (congrArg Subtype.val e)))
    exact (div_le_one₀ p0).1 b3
  have yK : a / s ^ n ∈ subfieldOfSubgroup V := div_mem (show a ∈ subfieldOfSubgroup V from ha) (zpow_mem sK n)
  have y1 : W.valuation (a / s ^ n) = 1 := by rw [map_div₀, map_zpow₀, o s hs, div_self (zpow_ne_zero _ v0)]
  have u1 : ¬ W'.valuation (β (a / s ^ n)) < 1 := fun c => ((valuation_level_map_lt_one_iff be M yK).1 c).ne y1
  have u2 : W'.valuation (β (a / s ^ n)) ≤ 1 := (W'.valuation_le_one_iff _).2 ((M.2.2 _ yK).2 ((W.valuation_le_one_iff _).1 y1.le))
  have u3 := le_antisymm u2 (not_lt.1 u1)
  have e := map_div₀ R ⟨a, ha⟩ (⟨s, sK⟩ ^ n)
  rw [map_zpow₀, r, r, r] at e
  rw [show β (a / s ^ n) = _ from e, map_div₀, map_zpow₀, le_antisymm l1 l2] at u3
  intro s'' hs''
  rw [valuation_parameter_eq_valuation_parameter hs'' hs']
  exact (div_eq_one_iff_eq (zpow_ne_zero _ ((W'.valuation.ne_zero_iff).2 (p5_s0 hs')))).1 u3
end
end ProPGrothendieck.CurveTowers.W
