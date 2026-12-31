import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.RegularPlace

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField Matrix
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] {T : BranchedGaloisCover k Q} {h : ℕ} {ω : Fin h → T.KK}
theorem hasValueAtPlace_mul_sum_smul {P : Place k T.KK} {y : Fin h → k} {z : T.KK} (hz : ∀ i, hasValueAtPlace₂ P (z * ω i) (y i)) (a : Fin h → k) :
    hasValueAtPlace₂ P (z * ∑ i, a i • ω i) (a ⬝ᵥ y) := by
  have := hasValueAtPlace_sum Finset.univ fun i => hasValueAtPlace_mul (cg_c (a i)) (hz i)
  have e : z * ∑ i, a i • ω i = ∑ i, algebraMap k T.KK (a i) * (z * ω i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  rw [e]
  exact this
theorem dotProduct_eq_zero_iff_valuation_sum_lt {P : Place k T.KK} {y : Fin h → k} (hy : Im T ω P y) (b : Fin h → k) :
    b ⬝ᵥ y = 0 ↔ ∃ i, P.1.valuation (∑ i, b i • ω i) < P.1.valuation (ω i) := by
  obtain ⟨h0, z, hz⟩ := hy
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have h1 := valuation_eq_one_of_hasValueAtPlace (hz j) hj
  have h2 : 0 < P.1.valuation z := zero_lt_iff.2 fun e => by simp [e] at h1
  rw [value_eq_zero_iff_valuation_lt_one (hasValueAtPlace_mul_sum_smul hz b)]
  constructor
  · intro h3
    rw [← h1, map_mul, map_mul] at h3
    exact ⟨j, lt_of_mul_lt_mul_left' h3⟩
  · rintro ⟨i, hi⟩
    refine lt_of_lt_of_le ?_ (valuation_le_one_of_hasValueAtPlace (hz i))
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hi h2
theorem exists_linearSystem_image_at_place (H : placesConstantsAndValues T) (hh : 2 ≤ h) (hω : ∀ i, ω i ≠ 0) (P : Place k T.KK) : ∃ y, Im T ω P y := by
  have : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => P.1.valuation (ω i)
  have h0 : 0 < P.1.valuation (ω j) := zero_lt_iff.2 (by simpa using hω j)
  have h1 : ∀ i, (ω j)⁻¹ * ω i ∈ P.1 := fun i => by
    rw [← P.1.valuation_le_one_iff, ← div_eq_inv_mul, map_div₀, div_le_one₀ h0]; exact hj i
  choose y hy using fun i => H.2 P _ (h1 i)
  refine ⟨y, fun e => ?_, _, hy⟩
  have := (value_eq_zero_iff_valuation_lt_one (hy j)).1 (congrFun e j)
  rw [inv_mul_cancel₀ (hω j)] at this
  simp at this
theorem algebraMap_ne_div_of_linearIndependent (hω : LinearIndependent k ω) {i j : Fin h} (hij : i ≠ j) (c : k) : algebraMap k T.KK c ≠ ω i / ω j := fun e => by
  have h1 : (1 : k) • ω i = c • ω j := by rw [Algebra.smul_def c, e, one_smul, div_mul_cancel₀ _ (hω.ne_zero j)]
  exact hij (hω.eq_of_smul_apply_eq_smul_apply _ _ _ _ one_ne_zero h1)
theorem exists_place_dotProduct_image_eq_zero (H : placesConstantsAndValues T) (hh : 2 ≤ h) (hω : LinearIndependent k ω) (b : Fin h → k) : ∃ P y, Im T ω P y ∧ b ⬝ᵥ y = 0 := by
  by_contra! hb
  have h1 : ∀ (P : Place k T.KK) i, ¬ (∑ i, b i • ω i = 0 ∨ ω i / ∑ i, b i • ω i ∉ P.1) := fun P i e => by
    obtain ⟨y, hy⟩ := exists_linearSystem_image_at_place H hh hω.ne_zero P
    exact hb P y hy ((dotProduct_eq_zero_iff_valuation_sum_lt hy b).2 ⟨i, (valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero i)).2 e⟩)
  have hij : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩ := by simp
  by_cases h0 : ∑ i, b i • ω i = 0
  · obtain ⟨c, hc⟩ := H.1 _ fun P => (h1 P ⟨0, by omega⟩ (Or.inl h0)).elim
    exact algebraMap_ne_div_of_linearIndependent hω hij c hc
  choose c hc using fun i => H.1 _ fun P => by_contra fun e => h1 P i (Or.inr e)
  exact algebraMap_ne_div_of_linearIndependent hω hij (c ⟨0, by omega⟩ / c ⟨1, by omega⟩) (by rw [map_div₀, hc, hc, div_div_div_cancel_right₀ h0])
theorem linearSystem_image_vecMul {ω' : Fin h → T.KK} {A B : Matrix (Fin h) (Fin h) k} (hAB : B * A = 1) (e : ∀ j, ω' j = ∑ i, B i j • ω i)
    {P : Place k T.KK} {y : Fin h → k} (hy : Im T ω P y) : Im T ω' P (y ᵥ* B) := by
  obtain ⟨h0, z, hz⟩ := hy
  refine ⟨fun e0 => h0 ?_, z, fun j => ?_⟩
  · rw [← Matrix.vecMul_one y, ← hAB, ← Matrix.vecMul_vecMul, e0, Matrix.zero_vecMul]
  · have := hasValueAtPlace_mul_sum_smul hz fun i => B i j
    rw [dotProduct_comm, ← e] at this
    exact this
theorem rt_le_rt_of_eq_sum_smul {ω' : Fin h → T.KK} {B : Matrix (Fin h) (Fin h) k} (hω : ∀ i, ω i ≠ 0) (e : ∀ j, ω' j = ∑ i, B i j • ω i) : rt T ω' ≤ rt T ω := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ ⟨i, j, rfl⟩
  have h1 : ∀ l, ω' l / ω i ∈ rt T ω := fun l => by
    rw [e, Finset.sum_div]
    exact sum_mem fun m _ => by
      rw [smul_div_assoc]
      exact (rt T ω).smul_mem (IntermediateField.subset_adjoin k _ ⟨m, i, rfl⟩)
  have := div_mem (h1 i) (h1 j)
  rwa [div_div_div_cancel_right₀ (hω i)] at this
theorem sum_smul_sum_smul_eq_sum_mulVec_smul (B : Matrix (Fin h) (Fin h) k) (a : Fin h → k) : ∑ j, a j • ∑ i, B i j • ω i = ∑ i, (B *ᵥ a) i • ω i := by
  simp only [Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem exists_isLinearSystemWithForm_of_equivalent {G : Type} [Group G] (r : Q →* G) {ρ ρ' : G → Matrix (Fin h) (Fin h) k} {F F' : MvPolynomial (Fin h ⊕ Fin h) k}
    (hL : IsLinearSystemWithForm T r ω ρ F) (hE : Eqv ρ F ρ' F') : ∃ ω', IsLinearSystemWithForm T r ω' ρ' F' ∧ rt T ω' = rt T ω := by
  obtain ⟨A, hA, hρ, hF⟩ := hE
  obtain ⟨B, hAB, hBA⟩ : ∃ B : Matrix (Fin h) (Fin h) k, A * B = 1 ∧ B * A = 1 := by
    have hA' : IsUnit A := by convert hA
    obtain ⟨u, rfl⟩ := hA'
    exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩
  let ω' : Fin h → T.KK := fun j => ∑ i, B i j • ω i
  have e : ∀ j, ω' j = ∑ i, B i j • ω i := fun _ => rfl
  have e' : ∀ j, ω j = ∑ i, A i j • ω' i := fun j => by
    rw [sum_smul_sum_smul_eq_sum_mulVec_smul]
    have : ∀ i, (B *ᵥ fun i => A i j) i = (1 : Matrix (Fin h) (Fin h) k) i j := fun i => by rw [← hBA]; rfl
    simp [this, Matrix.one_apply]
  have hl : LinearIndependent k ω' := Fintype.linearIndependent_iff.2 fun a ha => by
    rw [sum_smul_sum_smul_eq_sum_mulVec_smul] at ha
    have h1 : B *ᵥ a = 0 := funext (Fintype.linearIndependent_iff.1 hL.1 _ ha)
    have h2 : a = 0 := by rw [← Matrix.one_mulVec a, ← hAB, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    exact congrFun h2
  refine ⟨ω', ⟨hl, fun q j => ?_, fun a b => ?_⟩, le_antisymm (rt_le_rt_of_eq_sum_smul hL.1.ne_zero e) (rt_le_rt_of_eq_sum_smul hl.ne_zero e')⟩
  · have h1 : ρ (r q) * B = B * ρ' (r q) := by
      rw [← Matrix.one_mul (ρ _ * B), ← hBA, Matrix.mul_assoc, ← Matrix.mul_assoc A, hρ, Matrix.mul_assoc, hAB, Matrix.mul_one]
    have h2 : T.af q (ω' j) = ∑ i, B i j • ∑ l, ρ (r q) l i • ω l := by
      rw [e, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, T.lin.1, hL.2.1, ← Algebra.smul_def]
    rw [h2, sum_smul_sum_smul_eq_sum_mulVec_smul, sum_smul_sum_smul_eq_sum_mulVec_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • ω i) (congrFun (congrFun h1 i) j)
  · have h1 := hF (B *ᵥ a) (B *ᵥ b)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    rw [h1, hL.2.2]
    have h2 : ∀ c y : Fin h → k, c ⬝ᵥ (y ᵥ* B) = (B *ᵥ c) ⬝ᵥ y := fun c y => by
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    constructor
    · rintro ⟨P, y, hy, ha, hb⟩
      exact ⟨P, _, linearSystem_image_vecMul hBA e hy, by rwa [h2], by rwa [h2]⟩
    · rintro ⟨P, y, hy, ha, hb⟩
      refine ⟨P, _, linearSystem_image_vecMul hAB e' hy, ?_, ?_⟩ <;> rwa [← h2, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
theorem commonZero_key (hω : LinearIndependent k ω) {a : Fin h → k} (ha : a ≠ 0) (p : Submodule k (Fin h → k))
    (hp : ∀ b ∈ p, ∃ P y, Im T ω P y ∧ a ⬝ᵥ y = 0 ∧ b ⬝ᵥ y = 0) : ∃ P y, Im T ω P y ∧ ∀ b ∈ p, b ⬝ᵥ y = 0 := by
  obtain ⟨M, hM, hf⟩ := exists_level_finite_poles T (Set.finite_range ω)
  have hm : ∀ (b : Fin h → k) i, ω i / ∑ i, b i • ω i ∈ M := fun b i =>
    div_mem (hM ⟨i, rfl⟩) (sum_mem fun j _ => M.smul_mem (hM ⟨j, rfl⟩))
  have h0 : ∑ i, a i • ω i ≠ 0 := fun e => ha (funext (Fintype.linearIndependent_iff.1 hω _ e))
  let S : Set (Place k T.KK × (Fin h → k)) := {x | Im T ω x.1 x.2 ∧ a ⬝ᵥ x.2 = 0}
  have h1 : ((fun x => (x.1.1 : Set T.KK) ∩ M) '' S).Finite := (Set.finite_iUnion fun i => hf _ (hm a i)).subset (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := (dotProduct_eq_zero_iff_valuation_sum_lt hx.1 a).1 hx.2
    exact Set.mem_iUnion.2 ⟨i, x.1, ((valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero i)).1 hi).resolve_left h0, rfl⟩)
  obtain ⟨t, ht, htf, e⟩ := h1.exists_subset_finite_image_eq subset_rfl
  have := htf.to_subtype
  by_contra! hc
  obtain ⟨b, hb, h2⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists p (fun x : t => (dotProductBilin k k).flip x.1.2)
    fun x => hc _ _ (ht x.2).1
  obtain ⟨P, y, hy, h3, h4⟩ := hp b hb
  obtain ⟨x, hx, e1⟩ := e.ge ⟨(P, y), ⟨hy, h3⟩, rfl⟩
  obtain ⟨i, hi⟩ := (dotProduct_eq_zero_iff_valuation_sum_lt hy b).1 h4
  refine h2 ⟨x, hx⟩ ((dotProduct_eq_zero_iff_valuation_sum_lt (ht hx).1 b).2 ⟨i, (valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero i)).2 ?_⟩)
  exact ((valuation_lt_iff_eq_zero_or_div_notMem (hω.ne_zero i)).1 hi).imp_right fun h5 h6 => h5 ((Set.ext_iff.1 e1 _).1 ⟨h6, hm b i⟩).1
omit [CharZero k] [IsAlgClosed k] in
theorem single_sub_single_dotProduct (y y' : Fin h → k) (i j : Fin h) : (Pi.single i (y j) - Pi.single j (y i) : Fin h → k) ⬝ᵥ y' = y j * y' i - y i * y' j := by
  rw [sub_dotProduct, single_dotProduct, single_dotProduct]
theorem allTowerFirstProperty_of_allTowerSecondProperty : allTowerSecondProperty → allTowerFirstProperty₂ := fun H k _ _ _ Q _ _ _ _ _ _ T G _ _ r h ω ρ F hh hL => by
  have H := placesConstantsAndValues_of_allTower T H
  have hne : ∀ a : Fin h → k, a ≠ 0 → ∃ b, eval (Sum.elim a b) F ≠ 0 := fun a ha => by
    by_contra! hc
    obtain ⟨P, y, hy, h1⟩ := commonZero_key hL.1 ha ⊤ fun b _ => (hL.2.2 a b).1 (hc b)
    exact hy.1 (funext fun i => by simpa using h1 (Pi.single i 1) trivial)
  have hz : ∀ b, eval (Sum.elim 0 b) F = 0 := fun b => by
    obtain ⟨P, y, hy, h1⟩ := exists_place_dotProduct_image_eq_zero H hh hL.1 b
    exact (hL.2.2 0 b).2 ⟨P, y, hy, zero_dotProduct y, h1⟩
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 hh
  refine ⟨Set.ext fun y => ⟨fun hy => ?_, fun ⟨P, hy⟩ => ⟨hy.1, fun a b ha hb => (hL.2.2 a b).2 ⟨P, y, hy, ha, hb⟩⟩⟩,
    fun R hR => ?_, fun ρ' F' => exists_isLinearSystemWithForm_of_equivalent r hL⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hy.1
    have hj : y j ≠ 0 := hj
    obtain ⟨i, hi⟩ := exists_ne j
    have hc : ∀ i, (Pi.single i (y j) - Pi.single j (y i) : Fin h → k) ⬝ᵥ y = 0 := fun i => by rw [single_sub_single_dotProduct]; ring
    have ha : (Pi.single i (y j) - Pi.single j (y i) : Fin h → k) ≠ 0 := fun e => hj (by simpa [hi] using congrFun e i)
    obtain ⟨P, y', ⟨h0, z, hz⟩, h1⟩ := commonZero_key hL.1 ha (LinearMap.ker ((dotProductBilin k k).flip y))
      fun b hb => (hL.2.2 _ b).1 (hy.2 _ b (hc i) hb)
    have h2 : ∀ i, y j * y' i - y i * y' j = 0 := fun i => by rw [← single_sub_single_dotProduct]; exact h1 _ (hc i)
    have h3 : y' j ≠ 0 := fun e => h0 (funext fun i => by simpa [e, hj] using h2 i)
    refine ⟨P, hy.1, algebraMap k _ (y j / y' j) * z, fun i => ?_⟩
    have h4 := hasValueAtPlace_mul (cg_c (y j / y' j)) (hz i)
    have h5 : y j / y' j * y' i = y i := by field_simp; linear_combination h2 i
    rw [h5, ← mul_assoc] at h4
    exact h4
  · obtain ⟨b, hb⟩ := hne 1 one_ne_zero
    refine ⟨hR, Nat.one_le_iff_ne_zero.2 ?_, fun e => hb (by rw [e, map_zero]), fun w hw => by_contra fun h0 => ?_⟩
    · rintro rfl
      have h1 := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hR)
      have h2 := hz b
      rw [h1, eval_C] at hb h2
      exact hb h2
    · obtain ⟨c, hc⟩ := hne w h0
      exact hc (by rw [← zero_add w, hw, hz])
end ProPGrothendieck.SurfaceActionLimitTower.C
