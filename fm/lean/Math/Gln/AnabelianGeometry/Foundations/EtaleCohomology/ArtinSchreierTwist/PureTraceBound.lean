import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.PlacesAndPoints.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.PureTraceBound
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
variable {ka kb A : Type} [Field ka] [Finite ka] [Field kb] [Algebra ka kb] [CommRing A] [IsDomain A] [Algebra ka A] {f : A}
theorem int (h : HasTamePolesAtMissingPlaces ka f) (x : A) : ∃ p : ka[X][X], p.Monic ∧ p.eval₂ (aeval f).toRingHom x = 0 := by
  let K := FractionRing A
  let β := (aeval (R := ka) (algebraMap A K f)).toRingHom
  have m : algebraMap A K x ∈ (integralClosure (Subring.closure (β.range : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    by_cases e : V = ⊤
    · subst e; trivial
    let W : P ka K := ⟨V, fun c => hV ⟨C c, by simp [β]⟩, e⟩
    obtain ⟨t, ht⟩ := (FunctionFieldLFunctionRoots.base_holds ka K h.1).1 W
    refine (h.2 W t ht).elim (fun a => a x) fun ⟨m, m1, m2⟩ => absurd m2 (ne_of_lt ?_)
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hV ⟨X, aeval_X _⟩))).trans_lt (pow_lt_one₀ zero_le ht.1 (by rintro rfl; simp at m1))
  rw [Subring.closure_eq] at m
  obtain ⟨p, p1, p2⟩ := m
  obtain ⟨p, rfl, -, p3⟩ := lifts_and_natDegree_eq_and_monic (f := β.rangeRestrict) (map_surjective _ β.rangeRestrict_surjective p) p1
  refine ⟨p, p3, IsFractionRing.injective A K ?_⟩
  rw [eval₂_map] at p2
  rw [hom_eval₂, map_zero, ← p2]
  congr 1
  exact RingHom.ext fun y => (aeval_algebraMap_apply K f y).symm
theorem fib (h : HasTamePolesAtMissingPlaces ka f) (hA : Algebra.FiniteType ka A) : ∃ M : ℕ, ∀ y : kb, {z : A →ₐ[ka] kb | z f = y}.Finite ∧ ∀ Z : Finset (A →ₐ[ka] kb), (∀ z ∈ Z, z f = y) → Z.card ≤ M := by
  obtain ⟨T, hT⟩ := hA.1
  choose p p1 p2 using int h
  refine ⟨∏ x : T, (p x).natDegree, fun y => ?_⟩
  let F := Fintype.piFinset fun x : T => ((p x).map (aeval y).toRingHom).roots.toFinset
  have i : Function.Injective fun (z : A →ₐ[ka] kb) (x : T) => z x := fun z z' e => AlgHom.ext_of_adjoin_eq_top hT fun x hx => congrFun e ⟨x, hx⟩
  have m : ∀ z : A →ₐ[ka] kb, z f = y → (fun x : T => z x) ∈ F := fun z hz => Fintype.mem_piFinset.2 fun x => by
    rw [Multiset.mem_toFinset, mem_roots ((p1 x).map _).ne_zero, IsRoot, eval_map]
    have := congrArg z.toRingHom (p2 x)
    rw [hom_eval₂, map_zero] at this
    rw [← this, ← hz]
    congr 1
    exact RingHom.ext fun w => aeval_algHom_apply z f w
  refine ⟨(F.finite_toSet.preimage i.injOn).subset m, fun Z hZ => (Finset.card_le_card_of_injOn _ (fun z hz => m z (hZ z hz)) i.injOn).trans ?_⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod' fun x _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
omit [Finite ka] in
theorem bd {l : ℕ} [Fact l.Prime] {R : LadicGaloisSystem l A} {io : LadicAlgebraicClosure₂ l →+* ℂ} (h : R.Pure kb ka 1 io 0) {n : ℕ} (hn : 1 ≤ n) (z : A →ₐ[ka] kb) :
    (∀ x ∈ R.ev n z, ‖io x‖ = 1) ∧ ‖io (R.tr n z)‖ ≤ R.d := by
  have a : ∀ x ∈ R.ev n z, ‖io x‖ = 1 := fun x hx => by
    have := h n hn z (by simp) x hx
    rw [zero_mul, Real.rpow_zero] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have c : (R.ev n z).card ≤ R.d := by
    rw [LadicGaloisSystem.ev]
    split_ifs
    · exact (card_roots' _).trans (by simp)
    · simp
  refine ⟨a, ?_⟩
  rw [LadicGaloisSystem.tr, map_multiset_sum]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map, Function.comp_def, Multiset.map_congr rfl (g := fun _ => (1 : ℝ)) a]
  simpa using c
end PadicSections.G.PurityGeneralLinear.PureTraceBound
