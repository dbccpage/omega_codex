import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.LagrangianSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SeriesGrowthTranscendence Module
open scoped Matrix
variable {C : Type} [Field C] {g : ℕ}
theorem symplecticToDual_skew (a b : Ix g → C) : symplecticToDual a b = -symplecticToDual b a := by
  simp only [symplecticToDual_apply, sy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem symplecticToDual_self (a : Ix g → C) : symplecticToDual a a = 0 := by
  simp only [symplecticToDual_apply, sy]
  exact Finset.sum_eq_zero fun i _ => by ring
theorem exists_transvection_of_finrank_range_le_one (T : End C (Ix g → C)) (h : ∀ v w, symplecticToDual (T v) (T w) = symplecticToDual v w) (r : finrank C (T - 1).range ≤ 1) :
    ∃ (δ : Ix g → C) (c : C), c ≠ 0 ∧ ∀ v, T v = v + (c * symplecticToDual δ v) • δ := by
  obtain ⟨⟨δ, _⟩, hδ⟩ := finrank_le_one_iff.1 r
  choose φ hφ using fun v => hδ ⟨_, v, rfl⟩
  replace hφ : ∀ v, T v = v + φ v • δ := fun v => by
    have := congrArg Subtype.val (hφ v)
    simp at this
    simp [this]
  by_cases n : ∀ v, φ v • δ = 0
  · exact ⟨0, 1, one_ne_zero, fun v => by simp [hφ, n]⟩
  obtain ⟨w, hw⟩ : ∃ w, symplecticToDual δ w ≠ 0 := not_forall.1 fun e => n fun v => by rw [eq_zero_of_forall_sy_eq_zero₂ δ e, smul_zero]
  have k : ∀ v, φ v = φ w / symplecticToDual δ w * symplecticToDual δ v := fun v => by
    have := h v w
    simp only [hφ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, symplecticToDual_self, symplecticToDual_skew v δ, smul_eq_mul] at this
    field_simp
    linear_combination this
  exact ⟨δ, _, fun e => n fun v => by rw [k, e, zero_mul, zero_smul], fun v => k v ▸ hφ v⟩
theorem list_prod_apply_sub_mem {V : Type} [AddCommGroup V] [Module C V] (U : Submodule C V) (L : List (End C V)) (h : ∀ T ∈ L, ∀ v, T v - v ∈ U) (v : V) : L.prod v - v ∈ U := by
  induction L with
  | nil => simp
  | cons T L ih => simpa using U.add_mem (h T (by simp) (L.prod v)) (ih fun S m => h S (by simp [m]))
theorem list_prod_apply_eq_self {V : Type} [AddCommGroup V] [Module C V] (v : V) (L : List (End C V)) (h : ∀ T ∈ L, T v = v) : L.prod v = v := by
  induction L with
  | nil => simp
  | cons T L ih => simp [ih fun S m => h S (by simp [m]), h T (by simp)]
theorem apply_eq_neg_of_ofFn_prod_eq_neg {V : Type} [AddCommGroup V] [Module C V] (v : V) (n : ℕ) (T : Fin n → End C V) (j : Fin n) (i : ∀ i, Function.Injective (T i))
    (h : ∀ i ≠ j, T i v = v) (e : (List.ofFn T).prod v = -v) : T j v = -v := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, End.mul_apply] at e
    induction j using Fin.cases with
    | zero => rwa [list_prod_apply_eq_self v _ (List.forall_mem_ofFn_iff.2 fun k => h _ k.succ_ne_zero)] at e
    | succ j => exact ih (fun k => T k.succ) j (fun _ => i _) (fun k m => h _ (by simpa using m)) (i 0 (by rw [e, map_neg, h 0 j.succ_ne_zero.symm]))
theorem exists_spanning_sy_connected_family [CharZero C] (T : Fin (2 * g + 1) → End C (Ix g → C)) (h : ∀ i v w, sy (T i v) (T i w) = sy v w) (r : ∀ i, finrank C (T i - 1).range ≤ 1)
    (e : (List.ofFn T).prod = -1) : ∃ (δ : _ → Ix g → C) (c : _ → C), (∀ i, c i ≠ 0 ∧ ∀ v, T i v = v + (c i * sy (δ i) v) • δ i) ∧ Submodule.span C (Set.range δ) = ⊤ ∧
    ∀ I : Set _, (∀ i ∈ I, ∀ j ∉ I, sy (δ i) (δ j) = 0) → (∀ i ∈ I, δ i = 0) ∨ ∀ j ∉ I, δ j = 0 := by
  classical
  choose δ c hc k using fun i => exists_transvection_of_finrank_range_le_one (T i) (h i) (r i)
  have sp : Submodule.span C (Set.range δ) = ⊤ := eq_top_iff.2 fun v _ => by
    have := list_prod_apply_sub_mem (Submodule.span C (Set.range δ)) _ (List.forall_mem_ofFn_iff.2 fun i v => by
      rw [k, add_sub_cancel_left]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) ((-2⁻¹ : C) • v)
    rw [e] at this
    convert this using 1
    simp only [LinearMap.neg_apply, End.one_apply]
    module
  have key : ∀ I : Set (Fin (2 * g + 1)), (∀ i ∈ I, ∀ j ∉ I, symplecticToDual (δ j) (δ i) = 0) → I.Nonempty → finrank C (Submodule.span C (δ '' I)) < I.ncard := fun I o ⟨j, m⟩ => by
    let f : Submodule.span C (δ '' I) →ₗ[C] (↥(I \ {j}) → C) := LinearMap.pi fun i => symplecticToDual (δ i) ∘ₗ Submodule.subtype _
    have : Function.Injective f := (injective_iff_map_eq_zero _).2 fun v z => by
      have a : T j v = -v := apply_eq_neg_of_ofFn_prod_eq_neg v.1 _ T j (fun i => (injective_iff_map_eq_zero _).2 fun w n => eq_zero_of_forall_sy_eq_zero₂ w fun u => by rw [← h i, n]; simp [sy]) (fun i n => by
        have : symplecticToDual (δ i) v = 0 := by
          by_cases l : i ∈ I
          · exact congrFun z ⟨i, l, n⟩
          · exact (Submodule.span_le (p := (symplecticToDual (δ i)).ker)).2 (by rintro _ ⟨u, a, rfl⟩; exact o u a i l) v.2
        simp [k, this]) (by rw [e]; rfl)
      have b := congrArg (symplecticToDual (δ j)) a
      rw [k] at a b
      simp only [map_add, map_smul, symplecticToDual_self, map_neg, smul_zero, add_zero] at b
      rw [CharZero.eq_neg_self_iff.1 b, mul_zero, zero_smul, add_zero] at a
      exact Subtype.ext (funext fun x => CharZero.eq_neg_self_iff.1 (congrFun a x))
    have := LinearMap.finrank_le_finrank_of_injective this
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    exact this.trans_lt (Set.ncard_sdiff_singleton_lt_of_mem m)
  refine ⟨δ, c, fun i => ⟨hc i, k i⟩, sp, fun I o => ?_⟩
  by_contra n
  push Not at n
  obtain ⟨⟨i, a, -⟩, j, b, -⟩ := n
  have h1 := key I (fun i a j b => by rw [symplecticToDual_skew, symplecticToDual_apply, o i a j b, neg_zero]) ⟨i, a⟩
  have h2 := key Iᶜ (fun j b i a => o i (not_not.1 a) j b) ⟨j, b⟩
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span C (δ '' I)) (Submodule.span C (δ '' Iᶜ))
  rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ, sp, finrank_top] at h3
  have h4 := Set.ncard_add_ncard_compl I
  simp at h3 h4
  omega
def symmetricProductMap (w : Ix g → C) : (Ix g → C) →ₗ[C] End C (Ix g → C) where
  toFun u := (symplecticToDual u).smulRight w + (symplecticToDual w).smulRight u
  map_add' a b := by refine LinearMap.ext fun v => ?_; simp [add_smul]; abel
  map_smul' a b := by refine LinearMap.ext fun v => ?_; simp [smul_smul, mul_comm]
theorem symmetricProductMap_apply (w u v : Ix g → C) : symmetricProductMap w u v = symplecticToDual u v • w + symplecticToDual w v • u := rfl
theorem symmetricProductMap_comm (w u : Ix g → C) : symmetricProductMap w u = symmetricProductMap u w := add_comm _ _
theorem sum_symplecticToDual_single_smul (v : Ix g → C) : ∑ i, (symplecticToDual (Pi.single (.inl i) 1) v • Pi.single (.inr i) 1 - symplecticToDual (Pi.single (.inr i) 1) v • Pi.single (.inl i) 1) = v := by
  ext x
  rcases x with x | x <;> simp [symplecticToDual_apply, sy, Pi.single_apply, Finset.sum_apply]
theorem mem_span_rankOne_of_sy_skew [CharZero C] {J : Type} (δ : J → Ix g → C) (c : J → C) (Δ : Set (Ix g → C)) (h : ∀ i, c i ≠ 0 ∧ δ i ∈ Δ ∧ ∀ v ∈ Δ, v + (c i * sy (δ i) v) • δ i ∈ Δ)
    (sp : Submodule.span C (Set.range δ) = ⊤) (cn : ∀ I : Set J, (∀ i ∈ I, ∀ j ∉ I, sy (δ i) (δ j) = 0) → (∀ i ∈ I, δ i = 0) ∨ ∀ j ∉ I, δ j = 0)
    (A : Matrix (Ix g) (Ix g) C) (hA : ∀ v w, sy (A *ᵥ v) w + sy v (A *ᵥ w) = 0) : A ∈ Submodule.span C {N | ∃ u ∈ Δ, ∀ v, N *ᵥ v = sy u v • u} := by
  simp only [← symplecticToDual_apply] at h cn hA
  let S := (Submodule.span C {N : Matrix (Ix g) (Ix g) C | ∃ u ∈ Δ, ∀ v, N *ᵥ v = sy u v • u}).comap (LinearMap.toMatrix' (R := C)).toLinearMap
  have d : ∀ u ∈ Δ, symmetricProductMap u u ∈ S := fun u m => by
    have : (symplecticToDual u).smulRight u ∈ S := Submodule.subset_span ⟨u, m, fun v => by simp [symplecticToDual_apply]⟩
    exact S.add_mem this this
  have k : ∀ j u, symmetricProductMap (δ j) u ∈ S := fun j u => by
    let U := Submodule.span C (insert (δ j) {w ∈ Δ | symplecticToDual (δ j) w ≠ 0})
    have a : U ≤ S.comap (symmetricProductMap (δ j)) := Submodule.span_le.2 <| by
      rintro w (rfl | ⟨m, n⟩)
      · exact d _ (h j).2.1
      · have := S.sub_mem (S.sub_mem (d _ ((h j).2.2 w m)) (d w m)) (S.smul_mem ((c j * symplecticToDual (δ j) w) ^ 2) (d _ (h j).2.1))
        refine (S.smul_mem_iff (mul_ne_zero (two_ne_zero' C) (mul_ne_zero (h j).1 n))).1 ?_
        convert this using 1
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, symmetricProductMap_apply, map_add, map_smul, LinearMap.add_apply, smul_eq_mul]
        module
    rcases cn {i | δ i ∈ U} fun i m l n => by
      have z : symplecticToDual (δ j) (δ l) = 0 := by_contra fun e => n (Submodule.subset_span (.inr ⟨(h l).2.1, e⟩))
      rw [symplecticToDual_skew, neg_eq_zero]
      refine (Submodule.span_le (p := (symplecticToDual (δ l)).ker)).2 ?_ m
      rintro w (rfl | ⟨o, e⟩)
      · exact (symplecticToDual_skew _ _).trans (neg_eq_zero.2 z)
      · refine by_contra fun y => n ((U.smul_mem_iff (mul_ne_zero (h l).1 y)).1 ?_)
        exact (U.add_mem_iff_right (Submodule.subset_span (.inr ⟨o, e⟩))).1 (Submodule.subset_span (.inr ⟨(h l).2.2 w o, by simpa [z] using e⟩))
      with e | e
    · rw [symmetricProductMap_comm, e j (Submodule.subset_span (.inl rfl)), map_zero]; exact S.zero_mem
    · refine a ((sp.ge.trans (Submodule.span_le.2 ?_)) trivial)
      rintro _ ⟨i, rfl⟩
      exact by_contra fun n => n (by rw [e i n]; exact U.zero_mem)
  have l : ∀ u w, symmetricProductMap u w ∈ S := fun u w => (sp.ge.trans ((Submodule.span_le (p := S.comap (symmetricProductMap u))).2 (by
    rintro _ ⟨i, rfl⟩; exact Submodule.mem_comap.2 (symmetricProductMap_comm _ u ▸ k i u)))) trivial
  have : (2 : C) • Matrix.toLin' A ∈ S := by
    convert S.sum_mem fun i (_ : i ∈ Finset.univ) => S.sub_mem (l (Pi.single (.inl i) 1) (A *ᵥ Pi.single (.inr i) 1)) (l (Pi.single (.inr i) 1) (A *ᵥ Pi.single (.inl i) 1))
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.smul_apply, Matrix.toLin'_apply, two_smul, LinearMap.sum_apply]
    conv_lhs => congr; rw [← sum_symplecticToDual_single_smul (A *ᵥ v)]; rfl; rw [← sum_symplecticToDual_single_smul v]
    rw [Matrix.mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearMap.sub_apply, symmetricProductMap_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left (hA _ v)]
    module
  simpa [S] using (S.smul_mem_iff two_ne_zero).1 this
theorem le_T1 : ProPGrothendieck.SurfaceActionWeightCriterion.T1 := fun _ _ _ _ => exists_spanning_sy_connected_family
theorem le_T2 : ProPGrothendieck.SurfaceActionWeightCriterion.T2 := fun _ _ _ _ _ _ => mem_span_rankOne_of_sy_skew
end ProPGrothendieck.SurfaceActionWeightCriterion
