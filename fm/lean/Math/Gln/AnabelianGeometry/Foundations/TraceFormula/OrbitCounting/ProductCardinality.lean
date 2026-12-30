import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem ncard_orbit_smul₂ {Γ X : Type} [CommGroup Γ] [MulAction Γ X] (U : Subgroup Γ) (γ : Γ) (x : X) :
    (orbit U (γ • x)).ncard = (orbit U x).ncard := by
  have : orbit U (γ • x) = (fun y => γ • y) '' orbit U x := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u • x, ⟨u, rfl⟩, smul_comm γ (u : Γ) x⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, smul_comm (u : Γ) γ x⟩
  rw [this, Set.ncard_image_of_injective _ (MulAction.injective γ)]

theorem os_eq_sum_mul_ncard_orbit {Γ X Om J : Type} [CommGroup Γ] [MulAction Γ X] [Field Om] (U : Subgroup Γ)
    (f : X → Om) (hf : ∀ (γ : Γ) x, f (γ • x) = f x) (S : Finset J) (r : J → X)
    (h1 : ∀ x, f x ≠ 0 → ∃ γ : Γ, ∃ s ∈ S, γ • x = r s)
    (h2 : ∀ s ∈ S, ∀ t ∈ S, ∀ γ : Γ, γ • r s = r t → s = t) :
    os U f = ∑ s ∈ S, f (r s) * ((orbit U (r s)).ncard : Om) := by
  unfold os
  rw [finsum_eq_sum_of_support_subset
    (s := S.image fun s => (Quotient.mk _ (r s) : orbitRel.Quotient Γ X)), Finset.sum_image]
  · refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨γ, hγ⟩ : (orbitRel Γ X) (Quotient.mk (orbitRel Γ X) (r s)).out (r s) :=
      Quotient.mk_out (s := orbitRel Γ X) (r s)
    simp only at hγ
    rw [← hγ, hf, ncard_orbit_smul₂]
  · intro s hs t ht h
    obtain ⟨γ, hγ⟩ : (orbitRel Γ X) (r s) (r t) := Quotient.exact h
    exact (h2 t ht s hs γ hγ).symm
  · intro o ho
    obtain ⟨γ, s, hs, h⟩ := h1 o.out (left_ne_zero_of_mul ho)
    rw [Finset.coe_image]
    refine ⟨s, hs, ?_⟩
    rw [← Quotient.out_eq o]
    exact Quotient.sound (s := orbitRel Γ X) ⟨γ, h⟩

theorem exists_representatives_of_finitelyManyOrbits {Γ X Om : Type} [Group Γ] [MulAction Γ X] [Field Om]
    (f : X → Om) (hf : IsInvariantFinitelyManyOrbits Γ f) : ∃ R : Finset X, (∀ x, f x ≠ 0 → ∃ γ : Γ, ∃ s ∈ R, γ • x = s) ∧
      ∀ s ∈ R, ∀ t ∈ R, ∀ γ : Γ, γ • s = t → s = t := by
  obtain ⟨-, T, hT⟩ := hf
  refine ⟨T.image fun s => (Quotient.mk (orbitRel Γ X) s).out, ?_, ?_⟩
  · intro x hx
    obtain ⟨γ, h⟩ := hT x hx
    obtain ⟨δ, hδ⟩ : (orbitRel Γ X) (Quotient.mk (orbitRel Γ X) (γ • x)).out (γ • x) :=
      Quotient.mk_out (s := orbitRel Γ X) _
    exact ⟨δ * γ, _, Finset.mem_image_of_mem _ h, by rw [mul_smul]; exact hδ⟩
  · intro s hs t ht γ h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ht
    have := Quotient.sound (s := orbitRel Γ X) (show (orbitRel Γ X) _ _ from ⟨γ, h⟩)
    rw [Quotient.out_eq, Quotient.out_eq] at this
    rw [this]

theorem nonempty_pi_equiv_of_singleton_off {I : Type} {X : I → Type} (T : Finset I) (S : ∀ i, Set (X i)) (z : ∀ i, X i)
    (h : ∀ i ∉ T, S i = {z i}) : Nonempty (Set.pi Set.univ S ≃ ∀ i : T, S i) := by
  refine ⟨Equiv.ofBijective (fun y i => ⟨y.1 i, y.2 i trivial⟩) ⟨?_, ?_⟩⟩
  · intro y y' e
    ext i
    by_cases hi : i ∈ T
    · exact congrArg Subtype.val (congrFun e ⟨i, hi⟩)
    · have a := y.2 i trivial
      have b := y'.2 i trivial
      rw [h i hi] at a b
      exact a.trans b.symm
  · intro w
    refine ⟨⟨fun i => if hi : i ∈ T then (w ⟨i, hi⟩).1 else z i, fun i _ => ?_⟩, ?_⟩
    · by_cases hi : i ∈ T
      · simp only [dif_pos hi]; exact (w ⟨i, hi⟩).2
      · simp only [dif_neg hi, h i hi]; rfl
    · funext i
      apply Subtype.ext
      simp only [dif_pos i.2]

theorem restrictedProductOrbitSum_holds : OrbitSumCombinatorics.RestrictedProductOrbitSum := by
  intro I Om _ Z X _ _ U x₀ f T A hf hT hA F
  have hsm : ∀ (a : A) (x : ∀ i, X i) i, (a • x) i = a.1 i • x i := fun _ _ _ => rfl
  have hone : ∀ i ∉ T, f i (x₀ i) = 1 := fun i hi => by
    rw [(hT i hi).2, Set.indicator_of_mem (mem_orbit_self _)]; rfl
  have hF : ∀ x, {i | x i ≠ x₀ i}.Finite → F x = ∏ᶠ i, f i (x i) := fun x hx =>
    Set.indicator_of_mem (s := {x : ∀ i, X i | {i | x i ≠ x₀ i}.Finite}) hx _
  have hF0 : ∀ x, ¬ {i | x i ≠ x₀ i}.Finite → F x = 0 := fun x hx =>
    Set.indicator_of_notMem (s := {x : ∀ i, X i | {i | x i ≠ x₀ i}.Finite}) hx _
  have hfin : ∀ (a : A) (x : ∀ i, X i), {i | x i ≠ x₀ i}.Finite → {i | (a • x) i ≠ x₀ i}.Finite := by
    intro a x hx
    refine ((T.finite_toSet.union ((hA a.1).1 a.2)).union hx).subset fun i hi => ?_
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hc
    apply hi
    rw [hsm, hc.2]
    exact (hT i hc.1.1).1 hc.1.2
  have hinv : ∀ (a : A) x, F (a • x) = F x := by
    intro a x
    by_cases hx : {i | x i ≠ x₀ i}.Finite
    · rw [hF _ hx, hF _ (hfin a x hx)]
      exact finprod_congr fun i => (hf i).1.1 _ _
    · rw [hF0 _ hx, hF0]
      intro h
      have := hfin a⁻¹ _ h
      rw [inv_smul_smul] at this
      exact hx this
  have hne : ∀ x, F x ≠ 0 → {i | x i ≠ x₀ i}.Finite ∧ ∀ i, f i (x i) ≠ 0 := by
    intro x hx
    have h : {i | x i ≠ x₀ i}.Finite := by_contra fun h => hx (hF0 x h)
    refine ⟨h, fun i hi => hx ?_⟩
    rw [hF x h]
    refine finprod_eq_zero _ i hi ((T.finite_toSet.union h).subset fun j hj => ?_)
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hc
    apply hj
    show f j (x j) = 1
    rw [hc.2, hone j hc.1]
  have horb : ∀ i ∉ T, ∀ y, f i y ≠ 0 → ∃ c : Z i, c • x₀ i = y := fun i hi y hy => by
    rw [(hT i hi).2] at hy
    exact mem_orbit_iff.1 (Set.mem_of_indicator_ne_zero hy)
  have hsing : ∀ i ∉ T, ∀ y, f i y ≠ 0 → orbit (U i) y = {y} := fun i hi y hy => by
    obtain ⟨c, rfl⟩ := horb i hi y hy
    refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self _, ?_⟩
    rintro _ ⟨u, rfl⟩
    show (u : Z i) • c • x₀ i = _
    rw [smul_comm, show (u : Z i) • x₀ i = x₀ i from (hT i hi).1 u.2]
  have hU : ∀ x : ∀ i, X i, orbit ((Subgroup.pi Set.univ U).subgroupOf A) x =
      Set.pi Set.univ fun i => orbit (U i) (x i) := by
    intro x
    ext y
    constructor
    · rintro ⟨u, rfl⟩ i _
      exact ⟨⟨u.1.1 i, u.2 i trivial⟩, rfl⟩
    · intro h
      choose u hu using fun i => h i trivial
      refine ⟨⟨⟨fun i => u i, (hA _).2 ?_⟩, fun i _ => (u i).2⟩, funext hu⟩
      simp
  choose R hR1 hR2 using fun i => exists_representatives_of_finitelyManyOrbits (f i) (hf i).1
  let r : (∀ i : T, X i) → ∀ i, X i := fun w i => if hi : i ∈ T then w ⟨i, hi⟩ else x₀ i
  have hr1 : ∀ w (i : T), r w i = w i := fun w i => dif_pos i.2
  have hr2 : ∀ w, ∀ i ∉ T, r w i = x₀ i := fun w i hi => dif_neg hi
  let S : Finset (∀ i : T, X i) := Fintype.piFinset fun i : T => R i
  have h1 : ∀ x, F x ≠ 0 → ∃ γ : A, ∃ s ∈ S, γ • x = r s := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hne x hx
    have : ∀ i, ∃ c : Z i, (i ∈ T → c • x i ∈ R i) ∧
        (i ∉ T → c • x i = x₀ i ∧ (x i = x₀ i → c = 1)) := by
      intro i
      by_cases hi : i ∈ T
      · obtain ⟨c, s, hs, e⟩ := hR1 i _ (hx2 i)
        exact ⟨c, fun _ => e ▸ hs, fun h => absurd hi h⟩
      · by_cases e : x i = x₀ i
        · exact ⟨1, fun h => absurd h hi, fun _ => ⟨by rw [one_smul, e], fun _ => rfl⟩⟩
        · obtain ⟨c, hc⟩ := horb i hi _ (hx2 i)
          exact ⟨c⁻¹, fun h => absurd h hi, fun _ => ⟨by rw [← hc, inv_smul_smul], fun h => absurd h e⟩⟩
    choose c hc1 hc2 using this
    refine ⟨⟨c, (hA c).2 ((T.finite_toSet.union hx1).subset fun j hj => ?_)⟩,
      fun i => c i • x i, Fintype.mem_piFinset.2 fun i => hc1 i i.2, funext fun i => ?_⟩
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Finset.mem_coe] at hc
      apply hj
      rw [(hc2 j hc.1).2 hc.2]
      exact one_mem _
    · by_cases hi : i ∈ T
      · exact (hr1 (fun i => c i • x i) ⟨i, hi⟩).symm
      · exact (hc2 i hi).1.trans (hr2 (fun i => c i • x i) i hi).symm
  refine ⟨⟨⟨hinv, S.image r, fun x hx => ?_⟩, fun x hx => ⟨fun a ha i _ => ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨γ, s, hs, e⟩ := h1 x hx
    exact ⟨γ, e ▸ Finset.mem_image_of_mem _ hs⟩
  · exact ((hf i).2 _ ((hne x hx).2 i)).1 (congrFun ha i)
  · rw [hU]
    obtain ⟨e⟩ := nonempty_pi_equiv_of_singleton_off T (fun i => orbit (U i) (x i)) x
      fun i hi => hsing i hi _ ((hne x hx).2 i)
    have : ∀ i : T, Finite (orbit (U i) (x i)) := fun i => ((hf i).2 _ ((hne x hx).2 i)).2
    exact Finite.of_equiv _ e.symm
  · rw [os_eq_sum_mul_ncard_orbit _ F hinv S r h1, ← Finset.prod_coe_sort T]
    · simp only [fun i => os_eq_sum_mul_ncard_orbit (U i) (f i) (hf i).1.1 (R i) id (hR1 i) (hR2 i), id]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨e⟩ := nonempty_pi_equiv_of_singleton_off T (fun i => orbit (U i) (r w i)) (r w)
        fun i hi => hsing i hi _ (by rw [hr2 w i hi, hone i hi]; exact one_ne_zero)
      rw [Finset.prod_mul_distrib, hU, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi,
        hF _ (T.finite_toSet.subset fun i hi => by_contra fun h => hi (hr2 w i h)),
        finprod_eq_prod_of_mulSupport_subset (s := T), ← Finset.prod_coe_sort T]
      · simp only [hr1, Nat.card_coe_set_eq, Nat.cast_prod]
      · intro i hi
        by_contra h
        apply hi
        show f i (r w i) = 1
        rw [hr2 w i h, hone i h]
    · intro s hs t ht γ e
      funext i
      refine hR2 i _ (Fintype.mem_piFinset.1 hs i) _ (Fintype.mem_piFinset.1 ht i) (γ.1 i) ?_
      rw [← hr1 s i, ← hr1 t i]
      exact congrFun e i

end PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics
