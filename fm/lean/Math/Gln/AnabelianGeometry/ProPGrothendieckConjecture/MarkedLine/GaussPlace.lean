import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.InertiaAndHopfProperty
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ResidueValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.GaussPlace

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Polynomial
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {V : ValuationSubring k} {W : ValuationSubring Ω}
variable (t V W) in
def IsOverGaussValuation : Prop := ∀ q : k[X], (∀ i, q.coeff i ∈ V) → aeval t q ∈ W ∧ (W.valuation (aeval t q) < 1 ↔ ∀ i, V.valuation (q.coeff i) < 1)
theorem IsOverGaussValuation.c (h : IsOverGaussValuation t V W) (c : k) : (W.valuation (algebraMap k Ω c) < 1 ↔ V.valuation c < 1) ∧ (algebraMap k Ω c ∈ W ↔ c ∈ V) := by
  have a : ∀ c ∈ V, algebraMap k Ω c ∈ W ∧ (W.valuation (algebraMap k Ω c) < 1 ↔ V.valuation c < 1) := fun c m => by
    have := h (C c) fun i => by rw [coeff_C]; split_ifs; exacts [m, zero_mem _]
    rw [aeval_C] at this
    exact ⟨this.1, this.2.trans ⟨fun o => by simpa using o 0, fun o i => by rw [coeff_C]; split_ifs; exacts [o, by simp]⟩⟩
  have b : ∀ c, algebraMap k Ω c ∈ W ↔ c ∈ V := fun c => ⟨fun m => by_contra fun n => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 ((a _ ((V.mem_or_inv_mem c).resolve_left n)).2.2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by simpa))))).elim
    (fun e => n (by simp_all)) (· (by simpa)), fun m => (a c m).1⟩
  exact ⟨by rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, b, map_eq_zero], b c⟩
variable (V) in
theorem sz_nf {w} (m : w ∈ k⟮t⟯) : ∃ (c : k) (a b : k[X]), w = algebraMap k Ω c * (aeval t a / aeval t b) ∧ (∀ i, a.coeff i ∈ V) ∧ (∀ i, b.coeff i ∈ V) ∧
    ∀ W, IsOverGaussValuation t V W → W.valuation (aeval t a) = 1 ∧ W.valuation (aeval t b) = 1 := by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_simple_iff k w).1 m
  have o : ∀ i, (1 : k[X]).coeff i ∈ V := fun i => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain rfl | a0 := eq_or_ne a 0
  · exact ⟨0, 1, 1, by simp, o, o, by simp⟩
  obtain rfl | b0 := eq_or_ne b 0
  · exact ⟨0, 1, 1, by simp, o, o, by simp⟩
  obtain ⟨c, -, a, rfl, a1, a2⟩ := FinitelyGeneratedFields.GaussPlace.pv V a0
  obtain ⟨d, -, b, rfl, b1, b2⟩ := FinitelyGeneratedFields.GaussPlace.pv V b0
  exact ⟨c / d, a, b, by simp [mul_div_mul_comm], a1, b1, fun W h => ⟨((W.valuation_le_one_iff _).2 (h a a1).1).eq_of_not_lt (mt (h a a1).2.1 a2),
    ((W.valuation_le_one_iff _).2 (h b b1).1).eq_of_not_lt (mt (h b b1).2.1 b2)⟩⟩
theorem IsOverGaussValuation.eq {W'} (h : IsOverGaussValuation t V W) (g : IsOverGaussValuation t V W') : W.comap (algebraMap k⟮t⟯ Ω) = W'.comap (algebraMap k⟮t⟯ Ω) := SetLike.ext fun w => by
  obtain ⟨c, a, b, e, -, -, o⟩ := sz_nf V w.2
  have : ∀ W, IsOverGaussValuation t V W → (w.1 ∈ W ↔ c ∈ V) := fun W h => by rw [← W.valuation_le_one_iff, e, map_mul, map_div₀, (o W h).1, (o W h).2, div_one, mul_one, W.valuation_le_one_iff, (h.c c).2]
  exact (this W h).trans (this W' g).symm
theorem IsOverGaussValuation.mv (h : IsOverGaussValuation t V W) (s : Ω ≃+* Ω) (σ : k ≃+* k) (a : ∀ c, s (algebraMap k Ω c) = algebraMap k Ω (σ c)) (b : s t = t) (v : ∀ c, σ c ∈ V ↔ c ∈ V) : IsOverGaussValuation t V (W.comap (s : Ω →+* Ω)) := fun q m => by
  have e : s (aeval t q) = aeval t (q.map (σ : k →+* k)) := (map_aeval_eq_aeval_map (φ := (σ : k →+* k)) (ψ := (s : Ω →+* Ω)) (RingHom.ext fun c => (a c).symm) q t).trans (congrArg (aeval · _) b)
  have := h (q.map (σ : k →+* k)) fun i => by rw [coeff_map]; exact (v _).2 (m i)
  rw [← e] at this
  refine ⟨this.1, .trans (by rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀ s, map_eq_zero s]; rfl) (this.2.trans (forall_congr' fun i => ?_))⟩
  rw [coeff_map, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, map_eq_zero]
  exact or_congr_right (v _).not
theorem IsOverGaussValuation.one [IsAlgClosed k] [Algebra.IsAlgebraic k⟮t⟯ Ω] (h : IsOverGaussValuation t V W) (n : ∀ m : ℕ, m ≠ 0 → W.valuation m = 1) {F : Type} [Field F] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] {d : Ω ≃ₐ[F] Ω}
    (a : ∀ c, d (algebraMap k Ω c) = algebraMap k Ω c) (i : ∀ y ∈ W, W.valuation (d y - y) < 1) : d = 1 := eq_one_of_valuation_sub_lt_valuation n fun r r0 => by
  obtain ⟨m, m0, w, e⟩ := exists_valuation_pow_eq_valuation_algebraMap (F := k⟮t⟯) (V := W) r
  obtain ⟨c, _, _, u, -, -, o⟩ := sz_nf V w.2
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero m0)
  rw [show algebraMap _ Ω w = _ from u, map_mul, map_div₀, (o W h).1, (o W h).2, div_one, mul_one, map_pow, map_pow, pow_left_inj₀ zero_le zero_le m0] at e
  have z : 0 < W.valuation r := zero_lt_iff.2 (by simpa)
  have := i (r / algebraMap k Ω c) ((W.valuation_le_one_iff _).1 (by rw [map_div₀, ← e, div_self z.ne']))
  rwa [map_div₀, a, ← sub_div, map_div₀, ← e, div_lt_one₀ z] at this
def szR {R : Type} [Field R] (r : W →+* R) (s : Function.Surjective r) (L : Subfield Ω) : Subfield R := ⟨(L.toSubring.comap W.subtype).map r, by
  rintro _ ⟨z, m, rfl⟩
  by_cases o : r z = 0
  · exact ⟨z, m, by rw [o, inv_zero]⟩
  have := not_or.1 (mt (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ W z).2 (mt (HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s z).2 o))
  exact ⟨⟨_, not_not.1 this.2⟩, L.inv_mem m, eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one r]; exact congrArg r (Subtype.ext (inv_mul_cancel₀ this.1)))⟩⟩
variable {k0 : Type} [Field k0] (j : k0 →+* k) (jv : ∀ c, j c ∈ V) (js : ∀ y ∈ V, ∃ c, V.valuation (y - j c) < 1)
include jv js
theorem IsOverGaussValuation.rs (h : IsOverGaussValuation t V W) {R : Type} [Field R] [Algebra k0 R] {r : W →+* R} (s : Function.Surjective r) (rc : ∀ c m, r ⟨algebraMap k Ω (j c), m⟩ = algebraMap k0 R c) (m : t ∈ W) (y : R) :
    y ∈ k0⟮r ⟨t, m⟩⟯ ↔ ∃ z : W, z.1 ∈ k⟮t⟯ ∧ r z = y := by
  refine ⟨fun o => (adjoin_simple_le_iff (K := (szR r s k⟮t⟯.toSubfield).toIntermediateField fun c => ⟨⟨_, (h.c _).2.2 (jv c)⟩, k⟮t⟯.algebraMap_mem _, rc ..⟩)).2
    ⟨_, mem_adjoin_simple_self k t, rfl⟩ o, ?_⟩
  rintro ⟨z, o, rfl⟩
  have A : ∀ c m', r ⟨algebraMap k Ω c, m'⟩ ∈ k0⟮r ⟨t, m⟩⟯ := fun c m' => by
    obtain ⟨d, e⟩ := js c ((h.c c).2.1 m')
    rw [sub_eq_zero.1 ((map_sub r ..).symm.trans ((HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s (⟨_, m'⟩ - ⟨_, (h.c _).2.2 (jv d)⟩)).2 (by simpa using (h.c _).1.2 e))), rc]
    exact IntermediateField.algebraMap_mem _ d
  have B : ∀ (q : k[X]) (u : ∀ i, q.coeff i ∈ V), r ⟨aeval t q, (h q u).1⟩ ∈ k0⟮r ⟨t, m⟩⟯ := fun q u => by
    rw [show (⟨_, (h q u).1⟩ : W) = ∑ i ∈ .range (q.natDegree + 1), ⟨_, (h.c _).2.2 (u i)⟩ * ⟨t, m⟩ ^ i from Subtype.ext (by simp [aeval_eq_sum_range, Algebra.smul_def]), map_sum]
    exact sum_mem fun i _ => by rw [map_mul, map_pow]; exact mul_mem (A _ _) (pow_mem (mem_adjoin_simple_self k0 _) i)
  obtain ⟨c, a, b, e, a1, b1, u⟩ := sz_nf V o
  have c1 : algebraMap k Ω c ∈ W := (W.valuation_le_one_iff _).1 (by simpa [e, u W h] using W.valuation_le_one z)
  rw [eq_div_of_mul_eq (mt (HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s ⟨_, (h b b1).1⟩).1 (u W h).2.not_lt) ((map_mul r z _).symm.trans ((congrArg r (Subtype.ext (by
    have : aeval t b ≠ 0 := fun z => by simpa [z] using (u W h).2
    simp [e, mul_assoc, this]))).trans (map_mul r ⟨_, c1⟩ ⟨_, (h a a1).1⟩)))]
  exact div_mem (mul_mem (A _ _) (B a a1)) (B b b1)
theorem sz_res [CharZero k] [IsAlgClosed Ω] (n : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ Ω] {R : Type} [Field R] [IsAlgClosed R] [Algebra k0 R] {u : R} (n0 : Transcendental k0 u)
    [Algebra.IsAlgebraic k0⟮u⟯ R] : ∃ (W : ValuationSubring Ω) (r : W →+* R), IsOverGaussValuation t V W ∧ Function.Surjective r ∧ (∀ c m, r ⟨algebraMap k Ω (j c), m⟩ = algebraMap k0 R c) ∧ ∃ m, r ⟨t, m⟩ = u := by
  obtain ⟨W, h : IsOverGaussValuation t V W⟩ := FinitelyGeneratedFields.GaussPlace.ga n V
  have m : t ∈ W := by simpa using (h X fun i => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _]).1
  obtain ⟨S, _, r, s⟩ : ∃ (S : Type) (_ : Field S) (r : W →+* S), Function.Surjective r := ⟨_, _, IsLocalRing.residue W, IsLocalRing.residue_surjective⟩
  let i := ((algebraMap k Ω).comp j).codRestrict W fun c => (h.c _).2.2 (jv c)
  let := (r.comp i).toAlgebra
  have n1 : Transcendental k0 (r ⟨t, m⟩) := transcendental_iff.2 fun q o => Polynomial.ext fun l => by
    have := (HigherDimensionalSources.residue_eq_zero_iff_valuation_lt_one₇ s _).1 ((hom_eval₂ q i r ⟨t, m⟩).trans o)
    rw [show ((q.eval₂ i ⟨t, m⟩ : W) : Ω) = aeval t (q.map j) from (hom_eval₂ q i W.subtype _).trans (eval₂_map j (algebraMap k Ω) t).symm, (h _ fun i => coeff_map j i ▸ jv _).2] at this
    exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (coeff_map j l ▸ this l)).elim (map_eq_zero j).1 (· (map_inv₀ j _ ▸ jv _) |>.elim)
  have := hs_gal k⟮t⟯
  have := HigherDimensionalSources.isAlgClosed_residue_of_surjective₂ s
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic (HigherDimensionalSources.residue_automorphism_lifts_decomposition (F := k⟮t⟯) (F0 := k0⟮r ⟨t, m⟩⟯) s fun y => by simpa using h.rs j jv js s (fun _ _ => rfl) m y).1
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic ‹Algebra.IsAlgebraic k0⟮u⟯ R›
  let e := (RatFunc.algEquivOfTranscendental _ n1).symm.trans (RatFunc.algEquivOfTranscendental _ n0)
  have f := IsAlgClosure.equivOfEquiv_algebraMap S R e.toRingEquiv
  exact ⟨W, (IsAlgClosure.equivOfEquiv S R e.toRingEquiv).toRingHom.comp r, h, (IsAlgClosure.equivOfEquiv S R e.toRingEquiv).surjective.comp s, fun c _ => (f (algebraMap k0 _ c)).trans (congrArg Subtype.val (e.commutes c)), m,
    (f (AdjoinSimple.gen k0 _)).trans (by simp [e])⟩
end ProPGrothendieck.MarkedLine
