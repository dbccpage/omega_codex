import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
namespace ArtinSoluble.L.Loc.Quad
open C.Rec IsUltrametricDist
open scoped IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] {x : K} {b c : ℤ}

variable (p) in
structure Gen (x : K) (b c : ℤ) : Prop where
  eq : x ^ 2 + b * x = c
  irr : ∀ z : ZMod p, z ^ 2 + b * z ≠ c

theorem near_trans [IsUltrametricDist K] {x y z : K} (h : ‖x - y‖ < 1) (k : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  simpa only [sub_add_sub_cancel] using (norm_add_le_max _ _).trans_lt (max_lt h k)

theorem near_symm {x y : K} (h : ‖x - y‖ < 1) : ‖y - x‖ < 1 := by rwa [norm_sub_rev]

variable (K) in
theorem exists_res [IsUltrametricDist K] : ∃ (O : ValuationSubring K) (k : Type) (_ : Field k) (r : O →+* k),
    (∀ x : K, ‖x‖ ≤ 1 → ∃ y : O, y = x) ∧ ∀ x y : O, r x = r y ↔ ‖x.1 - y‖ < 1 :=
  ⟨(NormedField.valuation (K := K)).valuationSubring, _, inferInstance, IsLocalRing.residue _, fun x h => ⟨⟨x, h⟩, rfl⟩,
    fun x y => Ideal.Quotient.eq.trans (Valuation.mem_maximalIdeal_iff K _)⟩

theorem near_pow [IsUltrametricDist K] {x y : K} (hx : ‖x‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  obtain ⟨O, k, _, r, m, e⟩ := exists_res K
  obtain ⟨y, rfl⟩ := m y (by simpa using (norm_add_le_max _ _).trans (max_le (near_symm h).le hx))
  obtain ⟨x, rfl⟩ := m x hx
  exact (e (x ^ n) (y ^ n)).1 (by rw [map_pow, map_pow, (e x y).2 h])

variable (p) in
theorem one_lt_sq : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt

variable [NormedAlgebra ℚ_[p] K]

namespace Gen
variable (h : Gen p x b c)
include h

theorem conj : Gen p (-b - x) b c := ⟨by linear_combination h.eq, h.irr⟩

theorem norm_le : ‖x‖ ≤ 1 := not_lt.1 fun l => by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  refine (lt_self_pow₀ l one_lt_two).not_ge ?_
  rw [← norm_pow, eq_add_neg_of_add_eq h.eq]
  exact (norm_add_le_max _ _).trans (max_le ((norm_intCast_le_one K c).trans l.le)
    (by simpa using mul_le_of_le_one_left (norm_nonneg x) (norm_intCast_le_one K b)))

theorem residue : ¬ ‖x ^ p - x‖ < 1 ∧ ∀ u : ℤ_[p], 1 ≤ ‖x - algebraMap ℚ_[p] K u‖ ∧ ∀ v : ℤ_[p],
    ‖(algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * x) ^ p - (algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * (-b - x))‖ < 1 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨O, k, _, r, m, e⟩ := exists_res K
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by simpa using (e p 0).2 (by simpa using LF.norm_p_lt p K))
  obtain ⟨x, rfl⟩ := m x h.norm_le
  have e1 : r x ^ 2 + b * r x = c := by simpa using congrArg r (show x ^ 2 + b * x = c from Subtype.ext h.eq)
  have ne : r x ^ p ≠ r x := fun fix => by
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 fix)
    exact h.irr n ((ZMod.castHom dvd_rfl k).injective (by simpa only [map_add, map_pow, map_mul, map_intCast, ← hn] using e1))
  have e2 := congrArg (frobenius k p) e1
  simp only [map_add, map_pow, map_mul, map_intCast] at e2
  rw [frobenius_def] at e2
  have fr : r x ^ p = -b - r x := mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e2 - e1)
  choose i hi using fun u : ℤ_[p] => m (algebraMap ℚ_[p] K u) ((norm_algebraMap' _ _).trans_le u.2)
  have fi (u) : r (i u) ^ p = r (i u) := by
    obtain ⟨n, -, hn⟩ := u.exists_mem_range
    rw [(e (i u) n).2 (by simpa [hi] using (norm_algebraMap' K ((u : ℚ_[p]) - n)).trans_lt (PadicInt.mem_nonunits.1 hn)),
      map_natCast, ← frobenius_def, map_natCast]
  simp only [← hi]
  exact ⟨fun k => ne (by simpa using (e (x ^ p) x).2 k), fun u => ⟨not_lt.1 fun k => ne (by rw [(e _ _).2 k, fi]),
    fun v => (e ((i u + i v * x) ^ p) (i u + i v * (-b - x))).1 (by simp [add_pow_char, mul_pow, fi, fr])⟩⟩

theorem norm_eq (u v : ℚ_[p]) : ‖algebraMap _ K u + algebraMap _ K v * x‖ = max ‖u‖ ‖v‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have one : ‖x‖ = 1 := h.norm_le.antisymm (by simpa using (h.residue.2 0).1)
  obtain ne | e := ne_or_eq ‖u‖ ‖v‖
  · rw [norm_add_eq_max_of_norm_ne_norm] <;> simp [one, ne]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  refine ((norm_add_le_max _ _).trans_eq (by simp [one])).antisymm ?_
  rw [show algebraMap _ K u + algebraMap _ K v * x = algebraMap _ K v * (x - algebraMap _ K (-u / v)) by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ v0, map_neg]; ring, e, max_self, norm_mul, norm_algebraMap']
  exact le_mul_of_one_le_right (norm_nonneg _) (h.residue.2 ⟨-u / v, by simp [e, v0]⟩).1

variable (sp : ∀ k : K, ∃ u v : ℚ_[p], k = algebraMap _ K u + algebraMap _ K v * x)
include sp

theorem finrank : Module.finrank ℚ_[p] K = 2 := by
  refine Module.finrank_eq_card_basis (.mk (v := ![1, x]) (LinearIndependent.pair_iff.2 fun u v e => ?_) fun k _ => ?_)
  · simp only [Algebra.smul_def, mul_one] at e
    simpa [e] using (h.norm_eq u v).ge
  · obtain ⟨u, v, rfl⟩ := sp k
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨![u, v], by simp [Algebra.smul_def]⟩

theorem exists_norm (k : K) : ∃ u : ℚ_[p], ‖k‖ = ‖u‖ := by
  obtain ⟨u, v, rfl⟩ := sp k
  rw [h.norm_eq]; exact (max_choice ‖u‖ ‖v‖).elim (⟨u, ·⟩) (⟨v, ·⟩)

theorem exists_int {k : K} (hk : ‖k‖ ≤ 1) : ∃ u v : ℤ_[p], k = algebraMap ℚ_[p] K u + algebraMap ℚ_[p] K v * x := by
  obtain ⟨u, v, rfl⟩ := sp k
  rw [h.norm_eq, max_le_iff] at hk; exact ⟨⟨u, hk.1⟩, ⟨v, hk.2⟩, rfl⟩

variable [FiniteDimensional ℚ_[p] K]

theorem f_eq (U : Unif p K) : U.f = 2 := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have ne : U.f ≠ 1 := fun e => by
    obtain ⟨t, ht, l⟩ := (U.existsUnique_digit h.norm_le).exists
    rw [e, pow_one] at ht
    exact h.residue.1 (near_trans (near_pow h.norm_le l p) (by rwa [ht, norm_sub_rev]))
  have sub : {t : K | t ^ p ^ U.f = t} ⊆ (.X ^ p ^ 2 - .X : Polynomial K).rootSet K := fun t (ht : _ = _) => by
    have l : ‖t‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l (Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt)).ne (by rw [← norm_pow, ht])
    suffices t ^ p ^ 2 = t from Polynomial.mem_rootSet.2 ⟨FiniteField.X_pow_card_sub_X_ne_zero _ (one_lt_sq p), by simp [this]⟩
    refine (U.existsUnique_digit l).unique ⟨by rw [pow_right_comm, ht], near_symm ?_⟩ ⟨ht, by simp⟩
    obtain ⟨u, v, rfl⟩ := h.exists_int sp l
    rw [sq, pow_mul]
    exact near_trans (near_pow ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) l)) ((h.residue.2 u).2 v) p)
      (by simpa using (h.conj.residue.2 u).2 v)
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 (U.card_digits.ge.trans (((Set.ncard_le_ncard sub).trans
    (Polynomial.ncard_rootSet_le _ _)).trans_eq (FiniteField.X_pow_card_sub_X_natDegree_eq _ (one_lt_sq p))))
  have := U.f_pos
  omega

theorem digit {k : K} (hk : ‖k‖ ≤ 1) : ∃! t : K, t ^ p ^ 2 = t ∧ ‖k - t‖ < 1 := by
  simpa only [h.f_eq sp] using (Classical.arbitrary (Unif p K)).existsUnique_digit hk

theorem exists_teich : ∃ t : K, t ^ p ^ 2 = t ∧ t ^ p ≠ t ∧ ∃ u v : ℚ_[p], x = (t - algebraMap _ K u) / algebraMap _ K v := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  obtain ⟨t, ht, l⟩ := (h.digit sp h.norm_le).exists
  refine ⟨t, ht, fun e => h.residue.1 (near_trans (near_pow h.norm_le l p) (by rwa [e, norm_sub_rev])), ?_⟩
  obtain ⟨u, v, rfl⟩ := sp t
  have v0 : v ≠ 0 := fun e => l.not_ge (by simpa [e, neg_add_eq_sub] using (le_max_right _ _).trans (h.norm_eq (-u) 1).ge)
  exact ⟨u, v, by simp [v0]⟩

theorem teich {σ τ : C.Rec.Emb p K} (ne : τ ≠ σ) {k : K} (hk : k ^ p ^ 2 = k) : τ k = σ k ^ p := by
  have e (σ : C.Rec.Emb p K) : σ x ^ 2 + b * σ x = c := by simpa using congrArg σ h.eq
  have n : τ x ≠ σ x := fun e => ne (AlgHom.ext fun k => by obtain ⟨u, v, rfl⟩ := sp k; simp [e])
  have ex : τ x = -b - σ x := mul_left_cancel₀ (sub_ne_zero.2 n) (by linear_combination e τ - e σ)
  have l : ‖k‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l (one_lt_sq p)).ne (by rw [← norm_pow, hk])
  obtain ⟨t, near, et⟩ : ∃ t, ‖k ^ p - t‖ < 1 ∧ τ k = σ t := by
    obtain ⟨u, v, rfl⟩ := h.exists_int sp l
    exact ⟨_, (h.residue.2 u).2 v, by simp [ex]⟩
  have ht : σ (t ^ p ^ 2) = σ t := by rw [map_pow, ← et, ← map_pow, hk]
  rw [et, ← map_pow]
  exact congrArg σ ((h.digit sp ((norm_pow k p).trans_le (pow_le_one₀ (norm_nonneg _) l))).unique ⟨σ.injective ht, near⟩
    ⟨by rw [pow_right_comm, hk], by simp⟩)

end Gen

theorem le_iff {K : PField p} : Q2 p ≤ K ↔ HasQuad K := by
  have l := one_lt_sq p
  have e (x : PadicAlgCl p) : x ^ p ^ 2 = x ↔ x ^ (p ^ 2 - 1) = 1 ∨ x = 0 := by
    rw [← pow_sub_one_mul (show p ^ 2 ≠ 0 by omega), mul_left_eq_self₀]
  simp only [Q2, IntermediateField.adjoin_le_iff, Set.subset_def, Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt l)]
  exact ⟨fun h => ⟨fun x k => ((e x).1 k).elim (h x) fun k => k ▸ zero_mem _⟩, fun h x k => h.mem x ((e x).2 (.inl k))⟩

theorem gen_adjoin {x : PadicAlgCl p} (h : Gen p x b c) {K : PField p} (e : K = ℚ_[p]⟮x⟯) :
    ∃ y : K, y = x ∧ Gen p y b c ∧ ∀ k : K, ∃ u v : ℚ_[p], k = algebraMap _ K u + algebraMap _ K v * y := by
  refine ⟨⟨x, e ▸ IntermediateField.mem_adjoin_simple_self _ x⟩, rfl, ⟨Subtype.ext (by simpa using h.eq), h.irr⟩, fun ⟨k, hk⟩ => ?_⟩
  suffices ∃ u v : ℚ_[p], k = algebraMap _ _ u + algebraMap _ _ v * x from let ⟨u, v, e⟩ := this; ⟨u, v, Subtype.ext e⟩
  rw [e, ← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra] at hk
  induction hk using Algebra.adjoin_induction with
  | mem _ m => exact ⟨0, 1, by simpa using m⟩
  | algebraMap u => exact ⟨u, 0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨u, v, rfl⟩, u', v', rfl⟩ := And.intro a b
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  | mul _ _ _ _ a a' =>
    obtain ⟨⟨u, v, rfl⟩, u', v', rfl⟩ := And.intro a a'
    refine ⟨u * u' + v * v' * c, u * v' + v * u' - v * v' * b, ?_⟩
    simp only [map_add, map_mul, map_sub, map_intCast]
    linear_combination algebraMap _ (PadicAlgCl p) v * algebraMap _ (PadicAlgCl p) v' * h.eq

theorem eq_adjoin {x : PadicAlgCl p} (h : Gen p x b c) : Q2 p = ℚ_[p]⟮x⟯ := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  obtain ⟨y, e, g, sp⟩ := gen_adjoin h rfl
  refine (le_iff.2 ⟨fun z hz => ?_⟩).antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
  · have m (z : PadicAlgCl p) (hz : z ^ p ^ 2 = z) : z ∈ (.X ^ p ^ 2 - .X : Polynomial ℚ_[p]).rootSet (PadicAlgCl p) :=
      Polynomial.mem_rootSet.2 ⟨FiniteField.X_pow_card_sub_X_ne_zero _ (one_lt_sq p), by simp [hz]⟩
    have c := (Classical.arbitrary (Unif p ℚ_[p]⟮x⟯)).card_digits
    rw [g.f_eq sp] at c
    obtain ⟨t, -, rfl⟩ := Set.surj_on_of_inj_on_of_ncard_le (s := {t : ℚ_[p]⟮x⟯ | t ^ p ^ 2 = t}) (fun t _ => t.1)
      (fun t (ht : _ = _) => m _ (by simpa using congrArg Subtype.val ht)) (fun _ _ _ _ => Subtype.ext)
      ((Polynomial.ncard_rootSet_le _ _).trans_eq ((FiniteField.X_pow_card_sub_X_natDegree_eq _ (one_lt_sq p)).trans c.symm))
      (Set.toFinite _) z (m z hz)
    exact t.2
  · obtain ⟨t, ht, -, u, v, rfl⟩ := g.exists_teich sp
    rw [← e]
    exact div_mem (sub_mem ((le_iff.1 le_rfl).mem t.1 (by simpa using congrArg Subtype.val ht)) ((Q2 p).algebraMap_mem u))
      ((Q2 p).algebraMap_mem v)

variable (p) in
theorem exists_gen : ∃ (y : Q2 p) (b c : ℤ), Gen p y b c ∧ ∀ k : Q2 p, ∃ u v : ℚ_[p], k = algebraMap _ _ u + algebraMap _ _ v * y := by
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, ∀ z, z ^ 2 + z ≠ c := by
    by_contra! h
    simpa using @Finite.injective_iff_surjective _ _ (fun z : ZMod p => z ^ 2 + z) |>.2 h |>.eq_iff (a := 0) (b := -1)
  obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (4 * c + 1 : PadicAlgCl p)
  have g : Gen p ((s - 1) / 2) 1 c := ⟨by push_cast; linear_combination -hs / 4, by simpa using hc⟩
  obtain ⟨y, -, h⟩ := gen_adjoin g (eq_adjoin g)
  exact ⟨y, 1, c, h⟩

theorem isCompact_Z2 : IsCompact (Z2 p : Set (PadicAlgCl p)) := by
  have := FiniteDimensional.proper ℚ_[p] (Q2 p)
  have e : (Z2 p : Set (PadicAlgCl p)) = Subtype.val '' Metric.closedBall (0 : Q2 p) 1 :=
    Set.ext fun x => ⟨fun h => ⟨⟨x, h.1⟩, mem_closedBall_zero_iff.2 h.2, rfl⟩,
      fun ⟨y, h, e⟩ => e ▸ ⟨y.2, (mem_closedBall_zero_iff (a := y)).1 h⟩⟩
  exact e ▸ (isCompact_closedBall _ _).image continuous_subtype_val

end ArtinSoluble.L.Loc.Quad
