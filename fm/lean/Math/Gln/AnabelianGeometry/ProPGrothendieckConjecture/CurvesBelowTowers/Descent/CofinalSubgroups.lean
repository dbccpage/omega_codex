import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
theorem exists_countable_cofinal_open_subgroups (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (h : IsOddProPSurfaceGroup p a b) :
    ∃ C : Set (Subgroup Q), C.Countable ∧ (∀ N ∈ C, IsOpen (N : Set Q)) ∧
      ∀ U : Subgroup Q, IsOpen (U : Set Q) → ∃ N ∈ C, N ≤ U := by
  classical
  let S : ∀ (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n))), (Fin g → P) → (Fin g → P) → Set (Subgroup Q) := fun n P α β =>
    {N | IsOpen (N : Set Q) ∧ IsPGroup p P ∧ ∃ t : (⊤ : Subgroup Q) →* P,
      (IsLocallyConstant t ∧ (∀ i, t (a i) = α i) ∧ ∀ i, t (b i) = β i) ∧ N = t.ker.map (⊤ : Subgroup Q).subtype}
  refine ⟨⋃ n, ⋃ P, ⋃ α, ⋃ β, S n P α β, ?_, ?_, fun U hU => ?_⟩
  · refine Set.countable_iUnion fun n => Set.countable_iUnion fun P => Set.countable_iUnion fun α =>
      Set.countable_iUnion fun β => Set.Subsingleton.countable ?_
    rintro _ ⟨-, hP, t, ht, rfl⟩ _ ⟨-, -, t', ht', rfl⟩
    have hr : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
      have := congrArg t h.2.2.2.1
      rw [map_list_prod, List.map_ofFn, map_one] at this
      rw [← this]
      congr 2
      funext i
      simp [ht.2.1, ht.2.2]
    rw [(h.2.2.2.2 P hP α β hr).unique ht ht']
  · intro N hN
    simp only [Set.mem_iUnion] at hN
    obtain ⟨_, _, _, _, hN⟩ := hN
    exact hN.1
  · have : Finite (Q ⧸ U) := U.quotient_finite_of_isOpen hU
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hN : IsOpen (U.normalCore : Set Q) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Q ⧸ U)
    let u : Q →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Q (Q ⧸ U))
    have hu : u.ker = U.normalCore := by
      rw [U.normalCore_eq_ker]
      ext d
      simp only [u, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact map_eq_one_iff _ e.permCongrHom.injective
    let t : (⊤ : Subgroup Q) →* u.range := u.rangeRestrict.comp (⊤ : Subgroup Q).subtype
    refine ⟨U.normalCore, ?_, U.normalCore_le⟩
    simp only [Set.mem_iUnion]
    refine ⟨n, u.range, fun i => t (a i), fun i => t (b i), hN, ?_, t, ⟨?_, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    · obtain ⟨m, hm⟩ := h.2.1 _ hN inferInstance
      rw [← hu, Subgroup.index_ker] at hm
      exact IsPGroup.of_card hm
    · refine (IsLocallyConstant.iff_eventually_eq _).2 fun d => ?_
      have hc : Continuous fun e : (⊤ : Subgroup Q) => (d.1⁻¹ * e.1 : Q) := by fun_prop
      filter_upwards [(hN.preimage hc).mem_nhds (show d.1⁻¹ * d.1 ∈ U.normalCore by simp)] with e he
      have he' : u (d.1⁻¹ * e.1) = 1 := by rw [← MonoidHom.mem_ker, hu]; exact he
      rw [map_mul, map_inv, inv_mul_eq_one] at he'
      exact Subtype.ext he'.symm
    · rw [← hu]
      ext d
      refine ⟨fun hd => ⟨⟨d, trivial⟩, Subtype.ext hd, rfl⟩, ?_⟩
      rintro ⟨d, hd, rfl⟩
      exact congrArg Subtype.val hd
section
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem exists_countable_mem_adjoin_subfield (x y : K) (hy : y ∈ k⟮x⟯) : ∃ A : Set k, A.Countable ∧ ∀ k0 : Subfield k, A ⊆ k0 → y ∈ k0⟮x⟯ := by
  induction hy using adjoin_induction with
  | mem y hy => exact ⟨∅, Set.countable_empty, fun k0 _ => subset_adjoin _ _ hy⟩
  | algebraMap c => exact ⟨{c}, Set.countable_singleton c, fun k0 h => k0⟮x⟯.algebraMap_mem ⟨c, h rfl⟩⟩
  | add y z _ _ hy hz =>
    obtain ⟨A, hA, hy⟩ := hy
    obtain ⟨B, hB, hz⟩ := hz
    exact ⟨A ∪ B, hA.union hB, fun k0 h => add_mem (hy k0 (Set.subset_union_left.trans h)) (hz k0 (Set.subset_union_right.trans h))⟩
  | inv y _ hy =>
    obtain ⟨A, hA, hy⟩ := hy
    exact ⟨A, hA, fun k0 h => inv_mem (hy k0 h)⟩
  | mul y z _ _ hy hz =>
    obtain ⟨A, hA, hy⟩ := hy
    obtain ⟨B, hB, hz⟩ := hz
    exact ⟨A ∪ B, hA.union hB, fun k0 h => mul_mem (hy k0 (Set.subset_union_left.trans h)) (hz k0 (Set.subset_union_right.trans h))⟩
theorem exists_countable_isAlgebraic_adjoin_subfield (x z : K) (hz : IsAlgebraic k⟮x⟯ z) :
    ∃ A : Set k, A.Countable ∧ ∀ k0 : Subfield k, A ⊆ k0 → IsAlgebraic k0⟮x⟯ z := by
  obtain ⟨f, hm, hf⟩ := hz.isIntegral
  choose A hA H using fun n => exists_countable_mem_adjoin_subfield x _ (f.coeff n).2
  refine ⟨⋃ n, A n, Set.countable_iUnion hA, fun k0 h => ?_⟩
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap k0⟮x⟯ K)
    (p := f.map (algebraMap k⟮x⟯ K)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨_, H n k0 ((Set.subset_iUnion A n).trans h)⟩, by rw [Polynomial.coeff_map]; rfl⟩) (hm.map _)
  exact IsIntegral.isAlgebraic ⟨q, hq', by rw [Polynomial.eval₂_eq_eval_map, hq, ← Polynomial.eval₂_eq_eval_map, hf]⟩
theorem isAlgebraic_adjoin_map_of_fixed (x : K) (τ : K →+* K) (hx : τ x = x) (hc : ∀ c, ∃ e, τ (algebraMap k K c) = algebraMap k K e)
    (z : K) (hz : IsAlgebraic k⟮x⟯ z) : IsAlgebraic k⟮x⟯ (τ z) := by
  have h : ∀ y ∈ k⟮x⟯, τ y ∈ k⟮x⟯ := fun y hy => by
    induction hy using adjoin_induction with
    | mem y hy => rw [show y = x from hy, hx]; exact mem_adjoin_simple_self k x
    | algebraMap c => obtain ⟨e, he⟩ := hc c; rw [he]; exact k⟮x⟯.algebraMap_mem e
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | inv y _ hy => rw [map_inv₀]; exact inv_mem hy
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  let f : k⟮x⟯ →+* k⟮x⟯ := (τ.comp (algebraMap k⟮x⟯ K)).codRestrict k⟮x⟯ fun y => h y y.2
  exact hz.ringHom_of_comp_eq f τ f.injective rfl
theorem isAlgebraic_adjoin_of_algHom {E : Type} [Field E] [Algebra k E] (j : E →ₐ[k] K) (x z : E) (hz : IsAlgebraic k⟮j x⟯ (j z)) :
    IsAlgebraic k⟮x⟯ z := by
  have e : k⟮x⟯.map j = k⟮j x⟯ := by rw [adjoin_map, Set.image_singleton]
  let f : k⟮x⟯ →+* k⟮j x⟯ := (j.toRingHom.comp (algebraMap k⟮x⟯ E)).codRestrict k⟮j x⟯ fun y => e ▸ ⟨y, y.2, rfl⟩
  refine IsAlgebraic.of_ringHom_of_comp_eq f j.toRingHom hz (fun y => ?_) j.injective rfl
  obtain ⟨w, hw, h⟩ : y.1 ∈ k⟮x⟯.map j := e.ge y.2
  exact ⟨⟨w, hw⟩, Subtype.ext h⟩
theorem exists_genus_adjoin_insert_finset [CharZero k] [IsAlgClosed k] (x : K) (hx : Transcendental k x) (ha : Algebra.IsAlgebraic k⟮x⟯ K) (t : Finset K)
    (F : IntermediateField k K) (hF : F = adjoin k ({x} ∪ (t : Set K))) : ∃ n, IsFunctionFieldOfGenus k F n := by
  have h0 : ∃ n, IsFunctionFieldOfGenus k (RatFunc k) n := ⟨_, inferInstance, inferInstance, inferInstance, rfl⟩
  obtain ⟨n, h0⟩ := h0
  have h1 : IsFunctionFieldOfGenus k k⟮x⟯ n := ((gn_holds₂ k _ k⟮x⟯ n h0).1 (RingEquiv.refl k) (RatFunc.algEquivOfTranscendental x hx).toRingEquiv
    (RatFunc.algEquivOfTranscendental x hx).commutes n).2 rfl
  have : FiniteDimensional k⟮x⟯ (adjoin k⟮x⟯ (t : Set K)) := finiteDimensional_adjoin fun z _ => (ha.isAlgebraic z).isIntegral
  have : IsScalarTower k k⟮x⟯ (adjoin k⟮x⟯ (t : Set K)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [hF, ← adjoin_adjoin_left]
  have h2 : ∃ m, IsFunctionFieldOfGenus k (adjoin k⟮x⟯ (t : Set K)) m := exists_genus_of_finite_extension h1
  exact h2
end
end ProPGrothendieck
