import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F]

theorem isAlgebraic_adjoin_of_transcendental₄ {u x : F} (tu : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F)
    (tx : Transcendental (Qb p) x) : Algebra.IsAlgebraic (Qb p)⟮x⟯ F :=
  (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((AbsoluteGenusZero.N.trdeg_eq_of_isAlgebraic_intermediate (Qb p)⟮u⟯).symm.trans (FourPuncturedLine.pt_tr tu)) _ (mem_adjoin_simple_self _ x) tx).2

theorem discFieldCondition_of_hasSingleZeroOn₂ (h1 : H1) (h2 : H2) (h3 : H3) {y : F} {L : IntermediateField (Qb p) F} (ty : Transcendental (Qb p) y)
    (al : Algebra.IsAlgebraic (Qb p)⟮y⟯ F) (yL : y ∈ L) (fg : L.FG) (one : HasSingleZeroOn y L) : DiscFieldCondition y L := by
  obtain ⟨w, hw, hU⟩ := h3 p F y L ty al yL fg one
  refine h2 p F y L ty al yL fg (Qb p)⟮y⟯ (adjoin_simple_le_iff.2 yL) w {w} (mem_adjoin_simple_self _ y) hw hU ?_
    (h1 p F y L ty al yL fg).2
  intro w' hw'
  rw [Finset.mem_singleton] at hw'
  subst hw'
  obtain ⟨_, r, hr⟩ := hw
  refine ⟨hr.1, fun w'' hw'' => ?_⟩
  rw [Finset.mem_singleton] at hw''
  subst hw''
  exact fun ε hε => ⟨ε, hε, fun a _ h => h⟩

variable {V : ValuationSubring F}

theorem place_algebraMap_mem₂ (hV : IsPlaceTrivialOnConstants (Qb p) V) (c : Qb p) : algebraMap _ F c ∈ V := hV.2 _ (isAlgebraic_algebraMap c)

theorem place_valuation_algebraMap_eq_one₄ (hV : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (hc : c ≠ 0) : V.valuation (algebraMap _ F c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (place_algebraMap_mem₂ hV c)
  have h2 := (V.valuation_le_one_iff _).2 (place_algebraMap_mem₂ hV c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.valuation (algebraMap _ F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using hc)
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem place_aeval_mem₂ (hV : IsPlaceTrivialOnConstants (Qb p) V) {x : F} (hx : x ∈ V) (f : (Qb p)[X]) : aeval x f ∈ V :=
  aeval_induction_on_roots f (· ∈ V) (fun a b => V.mul_mem a b) (place_algebraMap_mem₂ hV) (fun z _ => V.sub_mem hx (place_algebraMap_mem₂ hV z))

theorem place_mem_of_valuation_sub_const_lt_one (hV : IsPlaceTrivialOnConstants (Qb p) V) {x : F} {α : Qb p} (hx : V.valuation (x - algebraMap _ F α) < 1) : x ∈ V := by
  have := V.add_mem _ _ ((V.valuation_le_one_iff _).1 hx.le) (place_algebraMap_mem₂ hV α)
  simpa using this

theorem place_valuation_aeval_eq_one (hV : IsPlaceTrivialOnConstants (Qb p) V) {x : F} {α : Qb p} (hx : V.valuation (x - algebraMap _ F α) < 1) (f : (Qb p)[X])
    (hf : eval α f ≠ 0) : V.valuation (aeval x f) = 1 := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := α) (p := f)
  have e : aeval x f = (x - algebraMap _ F α) * aeval x q + algebraMap _ F (eval α f) := by
    have := congrArg (aeval x) hq
    rw [map_sub, map_mul, map_sub, aeval_X, aeval_C, aeval_C] at this
    rw [← this]; ring
  have hlt : V.valuation ((x - algebraMap _ F α) * aeval x q) < V.valuation (algebraMap _ F (eval α f)) := by
    rw [place_valuation_algebraMap_eq_one₄ hV hf, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (place_aeval_mem₂ hV (place_mem_of_valuation_sub_const_lt_one hV hx) q))) hx
  rw [e, Valuation.map_add_eq_of_lt_right _ hlt, place_valuation_algebraMap_eq_one₄ hV hf]

theorem exists_valuation_aeval_eq_valuation_sub_pow {x : F} (α : Qb p) {f : (Qb p)[X]} (hf : f ≠ 0) : ∃ i : ℕ, ∀ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V →
    V.valuation (x - algebraMap _ F α) < 1 → V.valuation (aeval x f) = V.valuation (x - algebraMap _ F α) ^ i := by
  obtain ⟨q, hq, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf α
  refine ⟨rootMultiplicity α f, fun V hV hx => ?_⟩
  have hq0 : eval α q ≠ 0 := fun h0 => hd (dvd_iff_isRoot.2 h0)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, place_valuation_aeval_eq_one hV hx q hq0, mul_one]

theorem mem_iff_mem_on_adjoin_of_same_point {x : F} (tx : Transcendental (Qb p) x) {α : Qb p} {V V' : ValuationSubring F} (hV : IsPlaceTrivialOnConstants (Qb p) V)
    (hV' : IsPlaceTrivialOnConstants (Qb p) V') (h : V.valuation (x - algebraMap _ F α) < 1) (h' : V'.valuation (x - algebraMap _ F α) < 1) :
    ∀ a ∈ (Qb p)⟮x⟯, a ∈ V ↔ a ∈ V' := by
  intro a ha
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff _ a).1 ha
  by_cases hf : f = 0
  · simp [hf, V.zero_mem, V'.zero_mem]
  by_cases hg : g = 0
  · simp [hg, V.zero_mem, V'.zero_mem]
  obtain ⟨i, hi⟩ := exists_valuation_aeval_eq_valuation_sub_pow (x := x) α hf
  obtain ⟨j, hj⟩ := exists_valuation_aeval_eq_valuation_sub_pow (x := x) α hg
  have key : ∀ W : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) W → W.valuation (x - algebraMap _ F α) < 1 →
      (aeval x f / aeval x g ∈ W ↔ j ≤ i) := by
    intro W hW hx
    have h0 : 0 < W.valuation (x - algebraMap _ F α) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (sub_algebraMap_ne_zero_of_transcendental tx α))
    rw [← W.valuation_le_one_iff, map_div₀, hi W hW hx, hj W hW hx, div_le_one₀ (pow_pos h0 j),
      pow_le_pow_iff_right_of_lt_one₀ h0 hx]
  rw [key V hV h, key V' hV' h']

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
