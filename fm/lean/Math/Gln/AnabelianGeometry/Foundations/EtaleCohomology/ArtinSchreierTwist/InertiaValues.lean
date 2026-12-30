import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.Frobenius
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.InertiaValues
open HE FunctionFieldLanglands
theorem indep {k W ι J : Type} [Field k] [AddCommGroup W] [Module k W] (v : ι → W) (F : J → W →ₗ[k] W)
    (h0 : ∀ i, v i ≠ 0) (h : ∀ i j, ∃ c : k, F j (v i) = c • v i) (hd : ∀ a b, a ≠ b → ∃ (j : J) (c c' : k), c ≠ c' ∧ F j (v a) = c • v a ∧ F j (v b) = c' • v b) :
    LinearIndependent k v := by
  choose χ hχ using h
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    rw [Finset.sum_insert ha] at hg
    have h1 : ∀ b ∈ s, g b = 0 := fun b hb => by
      obtain ⟨j, c, c', n, e1, e2⟩ := hd a b (fun e => ha (e ▸ hb))
      have e3 : χ b j = c' := smul_left_injective k (h0 b) ((hχ b j).symm.trans e2)
      have := ih (fun i => g i * (χ i j - c)) (by
        have h2 := congrArg (F j) hg
        have h3 := congrArg (c • ·) hg
        simp only [map_add, map_sum, map_smul, map_zero, smul_add, Finset.smul_sum, smul_zero, e1] at h2 h3
        simp only [hχ] at h2
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, mul_smul, smul_comm (g _) c]
        rw [smul_comm] at h2
        rw [eq_neg_of_add_eq_zero_right h2, eq_neg_of_add_eq_zero_right h3, sub_self]) b hb
      exact (mul_eq_zero.1 this).resolve_right (by rw [e3]; exact sub_ne_zero.2 n.symm)
    rw [Finset.sum_eq_zero fun b hb => by rw [h1 b hb, zero_smul], add_zero] at hg
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (smul_eq_zero.1 hg).resolve_right (h0 _)
    · exact h1 i hi
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
theorem root {F : Type} [Field F] [Algebra ka F] {x : F} (h : x ^ Nat.card ka = x) : ∃ c : ka, algebraMap ka F c = x := by
  have := Fintype.ofFinite ka
  obtain ⟨p, hp⟩ := CharP.exists ka
  rw [Nat.card_eq_fintype_card] at h
  have s : (X ^ Fintype.card ka - X : ka[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card]; rfl
  exact s.mem_range_of_isRoot (i := algebraMap ka F) (FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card) (by simp [h])
theorem sub_pow_natCard {F : Type} [Field F] [Algebra ka F] (x y : F) : (x - y) ^ Nat.card ka = x ^ Nat.card ka - y ^ Nat.card ka := by
  have := Fintype.ofFinite ka
  rw [Nat.card_eq_fintype_card]
  simpa using map_sub (FiniteField.frobeniusAlgHom ka F) x y
theorem shift {F : Type} [Field F] [Algebra ka F] {x y : F} (h : x ^ Nat.card ka - x = y ^ Nat.card ka - y) : ∃ c : ka, x = y + algebraMap ka F c := by
  obtain ⟨c, hc⟩ := root (ka := ka) (x := x - y) (by rw [sub_pow_natCard]; linear_combination h)
  exact ⟨c, by rw [hc]; ring⟩
theorem valuation_eq_one_of_isIntegral {F : Type} [Field F] [Algebra ka F] (s : ValuationSubring F) {c : F} (hc : IsIntegral ka c) (h0 : c ≠ 0) : s.valuation c = 1 := by
  obtain ⟨M, hM, e⟩ := CentredValuation.per hc
  obtain ⟨n, hn⟩ : ∃ n, Nat.card ka ^ M = n + 1 + 1 := ⟨Nat.card ka ^ M - 2, by
    have := Nat.one_lt_pow (n := M) (by omega) (Finite.one_lt_card (α := ka)); omega⟩
  rw [hn, pow_succ, mul_eq_right₀ h0] at e
  have := congrArg s.valuation e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff.1 this).resolve_right (by omega)
theorem vle {F : Type} [Field F] [Algebra ka F] (s : ValuationSubring F) {c : F} (hc : IsIntegral ka c) : c ∈ s := by
  by_cases h : c = 0
  · rw [h]; exact s.zero_mem
  · exact (s.valuation_le_one_iff _).1 (valuation_eq_one_of_isIntegral s hc h).le
theorem inertia_fixes_isIntegral {s : ValuationSubring (Cl K)} {h : GK K} (hi : InertAt h s) {c : Cl K} (hc : IsIntegral ka c) : h c = c := by
  by_contra n
  exact (hi.2 c (vle s hc)).ne (valuation_eq_one_of_isIntegral s ((hc.map (h.restrictScalars ka)).sub hc) (sub_ne_zero.2 n))
theorem mv {s : ValuationSubring (Cl K)} {h : GK K} (hi : InertAt h s) {τ y : Cl K} {f : K} (hc : IsIntegral ka τ)
    (hy : y ^ Nat.card ka - y = τ * algebraMap K _ f) : ∃ c : ka, h y = y + algebraMap ka _ c :=
  shift (by rw [← map_pow, ← map_sub, hy, map_mul, inertia_fixes_isIntegral hi hc, h.commutes])
omit [Algebra ka K] [Finite ka] in
theorem base {u : Cl K} (hs : IsSeparable K u) (hg : ∀ g : GK K, g u = u) : u ∈ (algebraMap K (Cl K)).range := by
  by_contra n
  obtain ⟨y, hy, h⟩ := (notMem_iff_exists_ne_and_isConjRoot hs (IsAlgClosed.splits _)).1 (by rwa [Algebra.mem_bot])
  obtain ⟨g, rfl⟩ := h.symm.exists_algEquiv
  exact hy (hg g).symm
theorem val (hD : ProductFormulaTraceTheory.DifferentInCovers) (l : ℕ) [Fact l.Prime] (hl : (l : ka) ≠ 0) (hK : B.IsFunField ka K) {V : P ka K} {t : K} (ht : B.IsUnif V t) {s : ValuationSubring (Cl K)} (hs : below s = V.1)
    {u : Cl K} (hu : IsSeparable K u) (hf : ∀ h, InertAt h s → h u = u) (h1 : s.valuation u < 1) : s.valuation u ≤ s.valuation (algebraMap K _ t) := by
  obtain ⟨p, hp⟩ := CharP.exists ka
  have D := hD l p ka K ⟨CharP.char_is_prime ka p, fun e => hl (by rw [e]; exact CharP.cast_eq_zero ka p), inferInstance, hp, hK⟩
  have st : s ≠ ⊤ := by rintro rfl; exact V.2.2 (hs ▸ rfl)
  have o : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ (MulAction.stabilizer (GK K) u) := stabilizer_isOpen_of_isIntegral u
  obtain ⟨t', ht'⟩ := (D _ s o st).1
  obtain ⟨k, -, -, e⟩ := (D ⊤ s isOpen_univ st).2 _ le_top 1 o (by
    rw [ProductFormulaTraceTheory.ee, ProductFormulaTraceTheory.ee, Subgroup.relIndex_top_left, Subgroup.relIndex_eq_one.2 (show ProductFormulaTraceTheory.InertiaGroupAt s ≤ MulAction.stabilizer (GK K) u from (Subgroup.closure_le _).2 fun h a => hf h a)])
  have q := FrobeniusValuationCriterion.eqv s
  rw [hs] at q
  rw [e _ t' ⟨⟨isSeparable_algebraMap t, fun g _ => g.commutes t⟩, q.lt_one_iff_lt_one.1 ht.1, fun y hy h => ?_⟩ ht', pow_one]
  · exact ht'.2.2 u ⟨hu, fun g hg => hg⟩ h1
  · obtain ⟨x, rfl⟩ := base hy.1 fun g => hy.2 g trivial
    exact (q x t).1 (ht.2 x (q.lt_one_iff_lt_one.2 h))
theorem sep {τ y : Cl K} {f : K} (hc : IsIntegral ka τ) (hy : y ^ Nat.card ka - y = τ * algebraMap K _ f) : IsSeparable K y := by
  have h1 : IsSeparable K τ := IsSeparable.tower_top K (PerfectField.separable_of_irreducible (minpoly.irreducible hc))
  let w : separableClosure K (Cl K) := ⟨τ * algebraMap K _ f, Field.isSeparable_mul h1 (isSeparable_algebraMap f)⟩
  refine IsSeparable.of_algebra_isSeparable_of_isSeparable K (E := separableClosure K (Cl K)) ?_
  have h2 : (X ^ Nat.card ka - X - C w).Separable := by
    have : ((Nat.card ka : ℕ) : separableClosure K (Cl K)) = 0 := by
      have := Fintype.ofFinite ka
      rw [← map_natCast ((algebraMap K _).comp (algebraMap ka K)), Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, map_zero]
    rw [Separable]
    simp [derivative_X_pow, this, isCoprime_one_right.neg_right]
  exact h2.of_dvd (minpoly.dvd _ _ (by simp [w, hy]))
end PadicSections.G.PurityGeneralLinear.InertiaValues
