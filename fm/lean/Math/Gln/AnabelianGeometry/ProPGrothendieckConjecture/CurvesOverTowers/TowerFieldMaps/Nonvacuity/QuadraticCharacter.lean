import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.LyingOver
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PadicCurves.Nonemptiness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.GeometricIsomorphism.Nonemptiness

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.HyperbolicCurves Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x y : Ω}
theorem sqrt_notMem_adjoin_of_squarefree (n : Transcendental K x) {g : K[X]} (s : Squarefree g) (d : g.natDegree ≠ 0) (e : y ^ 2 = aeval x g) : y ∉ K⟮x⟯ := fun m => by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_simple_iff K y).1 m
  have i := transcendental_iff_injective.1 n
  have b0 : aeval x b ≠ 0 := fun o => s.ne_zero (i (by rw [← e, o]; simp))
  have q : a ^ 2 = b ^ 2 * g := i (by rw [map_mul, ← e, map_pow, map_pow]; field_simp)
  obtain ⟨c, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 ⟨_, q⟩
  rw [mul_pow, mul_right_inj' (pow_ne_zero _ fun o => b0 (by rw [o, map_zero]))] at q
  rw [← q, natDegree_pow, natDegree_eq_zero_of_isUnit (s c (by rw [← q, sq]))] at d
  exact d rfl
theorem apply_eq_of_mem_adjoin_pair (σ : Ω ≃+* Ω) (h : ∀ c, σ (algebraMap K Ω c) = algebraMap K Ω c) (a : σ x = x) (b : σ y = y) {z : Ω} (m : z ∈ adjoin K {x, y}) : σ z = z := by
  induction m using adjoin_induction with
  | mem z h => rcases h with rfl | rfl <;> assumption
  | algebraMap c => exact h c
  | add _ _ _ _ a b => rw [map_add, a, b]
  | inv _ _ a => rw [map_inv₀, a]
  | mul _ _ _ _ a b => rw [map_mul, a, b]
theorem apply_eq_or_eq_neg_of_sq_eq_aeval (σ : Ω ≃+* Ω) (h : ∀ c, σ (algebraMap K Ω c) = algebraMap K Ω c) (a : σ x = x) {g : K[X]} (e : y ^ 2 = aeval x g) : σ y = y ∨ σ y = -y := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  rw [← map_pow, e]
  exact apply_eq_of_mem_adjoin_pair σ h a a (algebra_adjoin_le_adjoin _ _ (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton K x)))
variable [CharZero K] [IsAlgClosed Ω] (n : Transcendental K x) [Algebra.IsAlgebraic K⟮x⟯ Ω]
include n
theorem exists_ringEquiv_fix_neg_sqrt {g : (algebraicClosure K Ω)[X]} (s : Squarefree g) (d : g.natDegree ≠ 0) (e : y ^ 2 = aeval x g) :
    ∃ σ : Ω ≃+* Ω, (∀ c, σ (algebraMap (algebraicClosure K Ω) Ω c) = algebraMap _ Ω c) ∧ σ x = x ∧ σ y = -y := by
  have := isAlgebraic_constant_extension (L := K⟮x⟯)
  have : CharZero (GeometricFunctionField K⟮x⟯) := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed (GeometricFunctionField K⟮x⟯) Ω
  obtain ⟨σ, h⟩ := not_forall.1 (mt (InfiniteGalois.mem_bot_iff_fixed (k := GeometricFunctionField K⟮x⟯) y).2 fun m => by
    obtain ⟨w, rfl⟩ := mem_bot.1 m
    exact sqrt_notMem_adjoin_of_squarefree n.algebraicClosure s d e ((constantExtension_adjoin_eq_adjoin_algebraicClosure {x}).le w.2))
  have a : ∀ c, σ.toRingEquiv (algebraMap (algebraicClosure K Ω) Ω c) = algebraMap _ Ω c := fun c => σ.commutes (algebraMap _ _ c)
  have b : σ.toRingEquiv x = x := σ.commutes ⟨x, subset_adjoin _ _ (mem_adjoin_simple_self K x)⟩
  exact ⟨_, a, b, (apply_eq_or_eq_neg_of_sq_eq_aeval _ a b e).resolve_left h⟩
theorem mem_range_algebraMap_of_isAlgebraic_adjoin_sqrt {f : K[X]} (s : f.Separable) (d : f.natDegree ≠ 0) (e : y ^ 2 = aeval x f) {z : Ω} (m : z ∈ adjoin K {x, y}) (al : IsAlgebraic K z) : ∃ c, algebraMap K Ω c = z := by
  obtain ⟨σ, a, b, c⟩ := exists_ringEquiv_fix_neg_sqrt n (y := y) (s.map (f := algebraMap K (algebraicClosure K Ω))).squarefree (by rwa [natDegree_map]) (by rwa [aeval_map_algebraMap])
  have : CharZero K⟮x⟯ := algebraRat.charZero _
  obtain ⟨_, _⟩ := isGalois_and_compactSpace_of_isAlgClosed K⟮x⟯ Ω
  obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := K⟮x⟯) z).2 fun τ => by
    have a' : ∀ c, τ.toRingEquiv (algebraMap K Ω c) = algebraMap _ Ω c := fun c => τ.commutes (algebraMap _ _ c)
    have b' : τ.toRingEquiv x = x := τ.commutes ⟨x, mem_adjoin_simple_self K x⟩
    rcases apply_eq_or_eq_neg_of_sq_eq_aeval _ a' b' e with o | o
    · exact apply_eq_of_mem_adjoin_pair _ a' b' o m
    have := apply_eq_of_mem_adjoin_pair (σ.trans τ.toRingEquiv) (fun k => (congrArg τ.toRingEquiv (a (algebraMap K _ k))).trans (a' k)) ((congrArg τ.toRingEquiv b).trans b') (by rw [RingEquiv.trans_apply, c, map_neg, o, neg_neg]) m
    rwa [RingEquiv.trans_apply, show σ z = z from a ⟨z, mem_algebraicClosure_iff.2 al⟩] at this)
  obtain ⟨D, cv, -⟩ := exists_cv_and_tp n
  obtain ⟨c, h⟩ := mem_bot.1 (cv.2.2.1.le (mem_algebraicClosure_iff.2 ((isAlgebraic_algebraMap_iff (algebraMap K⟮x⟯ Ω).injective).1 al)))
  exact ⟨c, congrArg Subtype.val h⟩
theorem exists_quadratic_character_of_factor {g h : (algebraicClosure K Ω)[X]} (s : (g * h).Separable) (d : g.natDegree ≠ 0) (d' : h.natDegree ≠ 0) (e : y ^ 2 = aeval x (g * h)) {u : Ω} (eu : u ^ 2 = aeval x g)
    [Algebra.IsAlgebraic (adjoin K {x, y}) Ω] {C} (hC : ∀ V, IsPlaceTrivialOnConstants K V → (V.comap (algebraMap (adjoin K {x, y}) Ω) ∈ C ↔ x ∉ V)) :
    ∃ χ : Ge (adjoin K {x, y}) →* ℤˣ, openKernelUnramifiedOutside _ C χ ∧ (∀ t, t.1 u = χ t • u) ∧ ∃ t : Ge (adjoin K {x, y}), t.1 u ≠ u := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have u0 : u ≠ 0 := fun o => s.of_mul_left.ne_zero (transcendental_iff_injective.1 n.algebraicClosure (by rw [← eu, o]; simp))
  obtain ⟨w, rfl⟩ : ∃ w, y = u * w := ⟨y / u, by field_simp⟩
  rw [mul_pow, map_mul, ← eu, mul_right_inj' (pow_ne_zero _ u0)] at e
  have nu : -u ≠ u := fun o => u0 (by linear_combination (-1 / 2 : Ω) * o)
  have fx : ∀ t : Ge (adjoin K {x, u * w}), t.1 x = x := fun t => t.1.commutes ⟨x, subset_adjoin _ _ (by simp)⟩
  have pm : ∀ t : Ge (adjoin K {x, u * w}), t.1 u = u ∨ t.1 u = -u := fun t => apply_eq_or_eq_neg_of_sq_eq_aeval t.1.toRingEquiv (geometricGroup_fixes_algebraicClosure _ t) (fx t) eu
  have ij : ∀ a b : ℤˣ, a • u = b • u → a = b := fun a b o => by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> simp_all [nu.symm]
  choose c hc using fun t : Ge (adjoin K {x, u * w}) => show ∃ a : ℤˣ, t.1 u = a • u from (pm t).elim (fun o => ⟨1, by simpa using o⟩) fun o => ⟨-1, by simpa using o⟩
  have k : ∀ t, c t = 1 ↔ t.1 u = u := fun t => ⟨fun o => by rw [hc, o, one_smul], fun o => ij _ _ (by rw [← hc, o, one_smul])⟩
  refine ⟨.mk' c fun a b => ij _ _ ?_, ⟨?_, fun V v o t i => (k t).2 ((pm t).resolve_right fun q => ?_)⟩, hc, ?_⟩
  · rw [← hc, mul_comm (c a), mul_smul, ← hc, Units.smul_def, ← map_zsmul, ← Units.smul_def, ← hc]
    rfl
  · exact (congrArg IsOpen (Set.ext k : (_ : Set (Ge (adjoin K {x, u * w}))) = _)).mpr ((stabilizer_isOpen_of_isIntegral (K := adjoin K {x, u * w}) u).preimage continuous_subtype_val)
  · have m := not_not.1 (mt (hC V v).2 o)
    have A : ∀ r : (algebraicClosure K Ω)[X], V.valuation (aeval x r) ≤ 1 := fun r => (V.valuation_le_one_iff _).2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun j _ => mul_mem (v.2 _ (mem_algebraicClosure_iff.1 (r.coeff j).2)) (pow_mem m j))
    have B : ∀ (z : Ω) (r : (algebraicClosure K Ω)[X]), z ^ 2 = aeval x r → t.1 z = -z → V.valuation (aeval x r) < 1 := fun z r e o => by
      have := i z ((V.valuation_le_one_iff _).1 ((pow_le_one_iff two_ne_zero).1 (by rw [← map_pow, e]; exact A r)))
      rw [← e, map_pow, pow_lt_one_iff two_ne_zero, show z = (t.1 z - z) * aeval x (Polynomial.C (-2⁻¹ : algebraicClosure K Ω)) by rw [o, aeval_C, map_neg, map_inv₀, map_ofNat]; ring, map_mul]
      exact mul_lt_one_of_lt_of_le this (A _)
    have q' : t.1 w = -w := mul_left_cancel₀ (neg_ne_zero.2 u0) (by
      rw [neg_mul_neg, ← q, ← map_mul]
      exact t.1.commutes ⟨u * w, subset_adjoin _ _ (by simp)⟩)
    obtain ⟨a, b, ab⟩ := s.isCoprime
    have := V.valuation.map_add_lt ((V.valuation.map_mul (aeval x g) (aeval x a)).trans_lt (mul_lt_one_of_lt_of_le (B _ _ eu q) (A a)))
      ((V.valuation.map_mul (aeval x h) (aeval x b)).trans_lt (mul_lt_one_of_lt_of_le (B _ _ e q') (A b)))
    rw [← map_mul, ← map_mul, ← map_add, mul_comm g, mul_comm h, ab, map_one, map_one] at this
    exact this.ne rfl
  obtain ⟨σ, a, b, q, q'⟩ : ∃ σ : Ω ≃+* Ω, (∀ c, σ (algebraMap (algebraicClosure K Ω) Ω c) = algebraMap _ Ω c) ∧ σ x = x ∧ σ u = -u ∧ σ w = -w := by
    obtain ⟨σ, a, b, q⟩ := exists_ringEquiv_fix_neg_sqrt n s.of_mul_left.squarefree d eu
    obtain ⟨τ, a', b', q'⟩ := exists_ringEquiv_fix_neg_sqrt n s.of_mul_right.squarefree d' e
    rcases apply_eq_or_eq_neg_of_sq_eq_aeval σ a b e with o | o
    · rcases apply_eq_or_eq_neg_of_sq_eq_aeval τ a' b' eu with o' | o'
      · exact ⟨σ.trans τ, fun c => (congrArg τ (a c)).trans (a' c), (congrArg τ b).trans b', by simp [q, o'], by simp [o, q']⟩
      · exact ⟨τ, a', b', o', q'⟩
    · exact ⟨σ, a, b, q, o⟩
  exact ⟨⟨.ofRingEquiv (f := σ) fun z => apply_eq_of_mem_adjoin_pair σ (fun k => a (algebraMap K _ k)) b (by rw [map_mul, q, q', neg_mul_neg]) z.2,
    fun z => a ⟨z, mem_algebraicClosure_iff.2 z.2⟩⟩, fun o => nu (q.symm.trans o)⟩
end ProPGrothendieck.CurvesOverTowers
