import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FieldOfCover
import Gln.AnabelianGeometry.Foundations.Curves.Residues.BoundedPoleProjection
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FinitelyManyRamifiedPlaces
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {s : ClosureValuationSubring K}
theorem exists_place_eq_below [Finite ka] (hs : s ≠ ⊤) : ∃ v : B.HPlace ka K, v.1 = below s := by
  refine ⟨⟨below s, fun c => ?_, fun e => hs (eq_top_iff.2 fun x _ => ?_)⟩, rfl⟩
  · by_cases h : c = 0
    · simp [h]
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (Units.mk0 c h))
    have e' : c ^ n = 1 := by simpa using congrArg Units.val e
    rw [← ValuationSubring.valuation_le_one_iff, ← pow_le_one_iff hn.ne', ← map_pow, ← map_pow, e', map_one, map_one]
  · rw [← ValuationSubring.valuation_le_one_iff]
    refine root s.valuation (minpoly K x) (minpoly.monic (Algebra.IsIntegral.isIntegral x)) x (minpoly.aeval K x) 1 le_rfl fun i => ?_
    rw [ValuationSubring.valuation_le_one_iff]
    show _ ∈ below s
    rw [e]; trivial
theorem exists_effective_divisor_bounding_poles (hB : FunctionFieldBasicProperties ka K) (A : Finset K) : ∃ E : B.HDiv ka K, (∀ v, 0 ≤ E v) ∧ ∀ a ∈ A, ∀ v, Og v a (-E v) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, fun _ => le_rfl, by simp⟩
  | insert a A _ ih =>
    obtain ⟨E, h0, h⟩ := ih
    obtain ⟨E', h0', h'⟩ := BoundedPoleProjection.pole hB a
    refine ⟨E + E', fun v => add_nonneg (h0 v) (h0' v), fun x hx v => ?_⟩
    have := h0 v; have := h0' v
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact BoundedPoleProjection.mono (h' v) (by rw [Finsupp.add_apply]; omega)
    · exact BoundedPoleProjection.mono (h x hx v) (by rw [Finsupp.add_apply]; omega)
def FinitePolesOfConjugates (K : Type) [Field K] : Prop := ∀ A : Finset (Cl K), ∃ (Z : ValuationSubringSet K) (m : ℕ), Z.Finite ∧ ∀ x ∈ A, ∀ s : ClosureValuationSubring K, s ≠ ⊤ → ∀ g : GK K,
    (below s ∉ Z → g x ∈ s) ∧ ∀ t, IsUniformizerFixedBy ⊤ s t → s.valuation (g x) ≤ s.valuation t ^ (-m : ℤ)
theorem pk [Finite ka] (hK : B.IsFunField ka K) : FinitePolesOfConjugates K := by
  intro A
  have hB := base_holds ka K hK
  obtain ⟨E, h0, h⟩ := exists_effective_divisor_bounding_poles hB (insert 0 (A.biUnion fun x => (minpoly K x).coeffs))
  refine ⟨Subtype.val '' (E.support : Set (B.HPlace ka K)), E.support.sup fun v => (E v).toNat, E.support.finite_toSet.image _, fun x hx s hs g => ?_⟩
  obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
  have hc : ∀ i, Og v ((minpoly K x).coeff i) (-E v) := fun i => h _ (by
    by_cases e : (minpoly K x).coeff i = 0
    · simp [e]
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, coeff_mem_coeffs e⟩)) v
  have hr := root s.valuation (minpoly K x) (minpoly.monic (Algebra.IsIntegral.isIntegral x)) (g x)
    (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
  refine ⟨fun hz => ?_, fun t ht => ?_⟩
  · have e : E v = 0 := by
      by_contra e; exact hz ⟨v, Finset.mem_coe.2 (Finsupp.mem_support_iff.2 e), hv⟩
    rw [← ValuationSubring.valuation_le_one_iff]
    refine hr 1 le_rfl fun i => ?_
    rw [ValuationSubring.valuation_le_one_iff]
    show _ ∈ below s
    rw [← hv]; exact BoundedPoleProjection.mem (hB.1 v) (by simpa [e] using hc i)
  · obtain ⟨a, rfl⟩ := mem_range_algebraMap_of_fixedBy_top ht.1
    obtain ⟨v, hv'⟩ := v
    subst hv
    have ha : B.IsUnif ⟨below s, hv'⟩ a := ⟨(vlt _ _ _).2 ht.2.1, fun b hb => (vle _ _ _ _).2
      (ht.2.2 _ ⟨isSeparable_algebraMap b, fun g _ => g.commutes b⟩ ((vlt _ _ _).1 hb))⟩
    refine hr _ (one_le_zpow_of_nonpos₀ (zero_lt_iff.2 (by simpa using BoundedPoleProjection.ne0 ha)) ht.2.1.le (by omega)) fun i =>
      (comap_valuation_le_zpow_iff _ _ _ _ _).1 (BoundedPoleProjection.mono (hc i) ?_ a ha)
    by_cases e : E ⟨below s, hv'⟩ = 0
    · omega
    · have := Finset.le_sup (f := fun v => (E v).toNat) (Finsupp.mem_support_iff.2 e)
      omega
theorem idem (N : Subgroup (GK K)) (hN : IsOpenGaloisSubgroup₂ N) (hG : ∀ g : GK K, (∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy N y → g y = y) → g ∈ N) :
    ∃ (n : ℕ) (x y : Fin n → Cl K), (∀ i, ProductFormulaTraceTheory.IsSeparableFixedBy N (y i)) ∧ ∀ g : GK K, ∑ i, x i * g (y i) = if g ∈ N then 1 else 0 := by
  have := fi hN
  have := Fintype.ofFinite (GK K ⧸ N)
  have h : ∀ q : {q : GK K ⧸ N // q.out ∉ N}, ∃ y, ProductFormulaTraceTheory.IsSeparableFixedBy N y ∧ q.1.out y ≠ y := fun q => by
    by_contra e; push Not at e; exact q.2 (hG _ e)
  choose a ha ha' using h
  let S : Submonoid (GK K → Cl K) :=
    { carrier := {f | ∃ y, ProductFormulaTraceTheory.IsSeparableFixedBy N y ∧ f = fun g => g y}
      one_mem' := ⟨1, (fx _).2 (one_mem _), by ext; simp⟩
      mul_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y * z, (fx _).2 (mul_mem ((fx _).1 hy) ((fx _).1 hz)), by ext; simp⟩ }
  have hm : (∏ q, (a q - q.1.out (a q))⁻¹ • ((fun g : GK K => g (a q)) - algebraMap (Cl K) _ (q.1.out (a q)))) ∈
      Algebra.adjoin (Cl K) (S : Set (GK K → Cl K)) :=
    prod_mem fun q _ => Subalgebra.smul_mem _ (sub_mem (Algebra.subset_adjoin (by exact ⟨_, ha q, rfl⟩)) (Subalgebra.algebraMap_mem _ _)) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.mem_span_set'] at hm
  obtain ⟨n, x, f, e⟩ := hm
  choose y hy hy' using fun i => (f i).2
  refine ⟨n, x, y, hy, fun g => ?_⟩
  have := congrFun e g
  simp only [hy', Finset.sum_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [this]
  split_ifs with hg
  · exact Finset.prod_eq_one fun q _ => by rw [(ha q).2 g hg, inv_mul_cancel₀ (sub_ne_zero.2 (ha' q).symm)]
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul N g
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨(g : GK K ⧸ N), by rw [hu]; exact fun e => hg ((N.mul_mem_cancel_right u.2).1 e)⟩) ?_
    simp only [hu, AlgEquiv.mul_apply, (ha _).2 _ u.2, sub_self, mul_zero]
theorem ram (P : FinitePolesOfConjugates K) (N : Subgroup (GK K)) (hN : IsOpenGaloisSubgroup₂ N) (hG : ∀ g : GK K, (∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy N y → g y = y) → g ∈ N) :
    ∃ Z : ValuationSubringSet K, Z.Finite ∧ InertiaOff₂ Z ⊆ N := by
  obtain ⟨n, x, y, -, h⟩ := idem N hN hG
  obtain ⟨Z, m, hZ, hp⟩ := P (Finset.univ.image x ∪ Finset.univ.image y)
  refine ⟨Z, hZ, ?_⟩
  rintro g ⟨s, hs, hg⟩
  by_contra hn
  have : s.valuation (∑ i, x i * (g (y i) - (1 : GK K) (y i))) < 1 := s.valuation.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((s.valuation_le_one_iff _).2 ((hp (x i) (by simp) s hs.1 1).1 hs.2))).trans_lt
      (hg.2 _ ((hp (y i) (by simp) s hs.1 1).1 hs.2))
  simp only [mul_sub, Finset.sum_sub_distrib, h, N.one_mem, if_true, if_neg (show g ∉ N from hn)] at this
  simp at this
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FinitelyManyRamifiedPlaces
