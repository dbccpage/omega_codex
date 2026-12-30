import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SimpleFactors.Count

namespace AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
open AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.HolonomyTower.SimpleObjectsUpToShift
noncomputable section
variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module K V] [Module k V]
  [IsScalarTower k K V] {E : k → k} {EK : K → K} {Θ : V → V}

theorem mem_scaledSubmodule {s : K} {U : Submodule k V} {v : V} : v ∈ sm s U ↔ ∃ u ∈ U, s • u = v := Iff.rfl
theorem mem_cap_iff₂ {La : Submodule k V} {W : Submodule K V} {v : V} : v ∈ cap La W ↔ v ∈ La ∧ v ∈ W := Iff.rfl

theorem leib_restrictScalars (h : ∀ a, EK (algebraMap k K a) = algebraMap k K (E a)) (hL : Leib EK Θ) : Leib E Θ :=
  ⟨hL.1, fun a v => by rw [← algebraMap_smul K a v, hL.2, h, algebraMap_smul, algebraMap_smul]⟩

theorem isSubquotientOf_of_shift_intertwining (hL : Leib E Θ) (f : V →ₗ[K] V) (j : ℤ) {y : SimpleObjectsUpToShift E} {U' U U1' U1 : Submodule k V}
    (hst : IsStableSubmodule₈ Θ U1') (hle : U1' ≤ U1) (hm : ∀ v ∈ U, f v ∈ U1) (hk : ∀ v ∈ U, f v ∈ U1' → v ∈ U')
    (hc : ∀ v ∈ U, Θ (f v) = f (Θ v) + (j : K) • f v) (h : IsSubquotientOf E Θ y U' U) : IsSubquotientOf E Θ y U1' U1 := by
  have := isSubquotientOf_twist_conjugate acts_classTwist_classConjugate hL f.toAddMonoidHom (RingEquiv.refl k) 0 j y U' U U1' U1 (fun _ => rfl)
    (fun a v _ => f.map_smul_of_tower a v) hst hle hm hk (fun v hv => by
      change Θ (f v) - f (Θ v) - (0 + (j : k)) • f v ∈ U1'
      rw [hc v hv, zero_add, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      simp) h
  rwa [acts_classTwist_classConjugate.ac_one, acts_classTwist_classConjugate.additiveActionZero] at this

theorem leib_apply_pow_smul (hD : Der EK) (hL : Leib EK Θ) {s : K} (hs : EK s = s) (N : ℕ) (v : V) :
    Θ (s ^ N • v) = s ^ N • Θ v + (N : K) • s ^ N • v := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_smul, hL.2, hs, ih]
    push_cast
    module

theorem stable_scaledSubmodule_pow (hD : Der EK) (hL : Leib EK Θ) {s : K} (hs : EK s = s) (N : ℕ) {U : Submodule k V}
    (hU : IsStableSubmodule₈ Θ U) : IsStableSubmodule₈ Θ (sm (s ^ N) U) := by
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨Θ u + N • u, U.add_mem (hU u hu) (U.nsmul_mem hu N), ?_⟩
  change s ^ N • (Θ u + N • u) = Θ (s ^ N • u)
  rw [leib_apply_pow_smul hD hL hs, smul_add, Nat.cast_smul_eq_nsmul, smul_comm N]

theorem scaledSubmodule_pow_le {s : K} {U : Submodule k V} (h : sm s U ≤ U) (N : ℕ) : sm (s ^ N) U ≤ U := by
  rintro _ ⟨u, hu, rfl⟩
  change s ^ N • u ∈ U
  induction N with
  | zero => simpa using hu
  | succ N ih => rw [pow_succ', mul_smul]; exact h ⟨_, ih, rfl⟩

theorem isSubquotientOf_sm_of_sm_pow (hD : Der EK) (hL : Leib EK Θ) (hL' : Leib E Θ) {s : K} (h0 : s ≠ 0) (hs : EK s = s)
    {U : Submodule k V} (hU : IsStableSubmodule₈ Θ U) (hle : sm s U ≤ U) {y : SimpleObjectsUpToShift E} (N : ℕ) (h : IsSubquotientOf E Θ y (sm (s ^ N) U) U) :
    IsSubquotientOf E Θ y (sm s U) U := by
  induction N with
  | zero => exact absurd h (not_isSubquotientOf_of_le fun u hu => ⟨u, hu, by simp⟩)
  | succ N ih =>
    have h1 : IsStableSubmodule₈ Θ (sm s U) := by simpa using stable_scaledSubmodule_pow hD hL hs 1 hU
    refine (isSubquotientOf_or_of_stable h1 h).elim (fun h2 => ih ?_) id
    refine isSubquotientOf_of_shift_intertwining hL' (LinearMap.lsmul K V s⁻¹) (-1) (stable_scaledSubmodule_pow hD hL hs N hU) (scaledSubmodule_pow_le hle N) ?_ ?_ ?_ h2
    · rintro _ ⟨u, hu, rfl⟩
      simpa [smul_smul, h0] using hu
    · rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', h3⟩
      refine ⟨u', hu', ?_⟩
      have h4 : s ^ N • u' = u := by simpa [smul_smul, h0] using h3
      change s ^ (N + 1) • u' = s • u
      rw [pow_succ', mul_smul, h4]
    · rintro _ ⟨u, hu, rfl⟩
      change Θ (s⁻¹ • s • u) = s⁻¹ • Θ (s • u) + ((-1 : ℤ) : K) • s⁻¹ • s • u
      rw [hL.2 s u, hs]
      simp [smul_smul, h0]

theorem genericPointBlockLemma_holds : GenericPointBlockLemma := by
  classical
  intro _ _ _ k K V X _ _ _ _ _ _ _ _ _ E EK Θ s La W N n S hE hD hc hL h0 hs hLa hsL hb hW hind htop hN hS
  have hL' : Leib E Θ := leib_restrictScalars hc hL
  have hint : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let dec := hint.chooseDecomposition
  let e : X → V →ₗ[K] V := fun x => (W x).subtype ∘ₗ DirectSum.component K X (fun i => W i) x ∘ₗ
    (DirectSum.decomposeLinearEquiv W).toLinearMap
  have he1 : ∀ x v, e x v ∈ W x := fun x v => (DirectSum.decompose W v x).2
  have he2 : ∀ x, ∀ v ∈ W x, e x v = v := fun x v hv => DirectSum.decompose_of_mem_same W hv
  have he3 : ∀ x x', x' ≠ x → ∀ v ∈ W x', e x v = 0 := fun x x' h v hv => DirectSum.decompose_of_mem_ne W hv h
  have he4 : ∀ v, ∑ x, e x v = v := fun v => by
    conv_rhs => rw [← DirectSum.sum_support_decompose W v]
    refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
    rw [DFinsupp.notMem_support_iff] at hx
    change ((DirectSum.decompose W v x : W x) : V) = 0
    rw [hx]; rfl
  have he5 : ∀ x v, Θ (e x v) = e x (Θ v) := by
    intro x v
    have h8 : Θ v = ∑ x', Θ (e x' v) := by
      conv_lhs => rw [← he4 v]
      exact map_sum (AddMonoidHom.mk' Θ hL.1) _ _
    rw [h8, map_sum]
    rw [Finset.sum_eq_single x (fun x' _ h => he3 x x' h _ (hW _ _ (he1 _ _))) (by simp)]
    exact (he2 x _ (hW _ _ (he1 _ _))).symm
  have he6 : ∀ x, ∀ v ∈ La, s ^ N • e x v ∈ La := by
    intro x v hv
    rw [← map_smul]
    refine Submodule.iSup_induction _ (motive := fun w => e x w ∈ La) (hN ⟨v, hv, rfl⟩) ?_ (by simp) ?_
    · intro x' w hw
      by_cases h : x' = x
      · subst h; rw [he2 _ w hw.2]; exact hw.1
      · rw [he3 x x' h w hw.2]; exact La.zero_mem
    · intro a b ha hb'; rw [map_add]; exact La.add_mem ha hb'
  have hcs : ∀ W0 : Submodule K V, sm s (cap La W0) ≤ cap La W0 := by
    rintro W0 _ ⟨u, hu, rfl⟩
    exact ⟨hsL ⟨u, hu.1, rfl⟩, W0.smul_mem s hu.2⟩
  let F : Finset X → Submodule k V := fun T => La ⊓ ⨅ x ∈ T, La.comap ((e x).restrictScalars k)
  have hF : ∀ T v, v ∈ F T ↔ v ∈ La ∧ ∀ x ∈ T, e x v ∈ La := fun T v => by simp [F]
  have key : ∀ (y : SimpleObjectsUpToShift E) (M : Submodule k V), IsSubquotientOf E Θ y M La → ∀ T : Finset X,
      IsSubquotientOf E Θ y M (F T) ∨ ∃ x ∈ T, IsSubquotientOf E Θ y (sm s (cap La (W x))) (cap La (W x)) := by
    intro y M h T
    induction T using Finset.induction_on with
    | empty => exact Or.inl (isSubquotientOf_mono le_rfl (fun v hv => (hF _ v).mpr ⟨hv, by simp⟩) h)
    | insert x T hx ih =>
      rcases ih with ih | ⟨x', h1, h2⟩
      · have hst : IsStableSubmodule₈ Θ (F (insert x T)) := fun v hv => by
          rw [hF] at hv ⊢
          exact ⟨hLa v hv.1, fun x' hx' => by rw [← he5]; exact hLa _ (hv.2 x' hx')⟩
        refine (isSubquotientOf_or_of_stable hst ih).imp id fun h3 => ⟨x, Finset.mem_insert_self _ _, ?_⟩
        have hcx : IsStableSubmodule₈ Θ (cap La (W x)) := fun v hv => ⟨hLa v hv.1, hW x v hv.2⟩
        refine isSubquotientOf_sm_of_sm_pow hD hL hL' h0 hs hcx (hcs _) N ?_
        refine isSubquotientOf_of_shift_intertwining hL' (s ^ N • e x) N (stable_scaledSubmodule_pow hD hL hs N hcx) (scaledSubmodule_pow_le (hcs _) N) ?_ ?_ ?_ h3
        · intro v hv
          exact ⟨he6 x v ((hF _ v).mp hv).1, (W x).smul_mem _ (he1 x v)⟩
        · rintro v hv ⟨u, hu, h4⟩
          have h5 : u = e x v := smul_right_injective V (pow_ne_zero N h0) h4
          rw [hF] at hv ⊢
          refine ⟨hv.1, fun x' hx' => ?_⟩
          rcases Finset.mem_insert.mp hx' with rfl | hx'
          · exact h5 ▸ hu.1
          · exact hv.2 x' hx'
        · intro v _
          change Θ (s ^ N • e x v) = s ^ N • e x (Θ v) + ((N : ℤ) : K) • s ^ N • e x v
          rw [leib_apply_pow_smul hD hL hs, he5, Int.cast_natCast]
      · exact Or.inr ⟨x', Finset.mem_insert_of_mem h1, h2⟩
  have hFM : ∀ (q : X → Prop), F (Finset.univ.filter q) ≤
      cap La (⨆ x, ⨆ _ : q x, W x) ⊔ cap La (⨆ x, ⨆ _ : ¬ q x, W x) := by
    intro q v hv
    rw [hF] at hv
    have h1 : ∑ x ∈ Finset.univ.filter q, e x v ∈ La := La.sum_mem hv.2
    have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ q fun x => e x v
    rw [he4] at h2
    rw [← h2]
    refine Submodule.add_mem_sup ⟨h1, Submodule.sum_mem (⨆ x, ⨆ _ : q x, W x) fun x hx => ?_⟩
      ⟨?_, Submodule.sum_mem (⨆ x, ⨆ _ : ¬ q x, W x) fun x hx => ?_⟩
    · exact le_iSup₂_of_le (f := fun x (_ : q x) => W x) x (by simpa using hx) le_rfl (he1 x v)
    · rw [← sub_eq_iff_eq_add'.mpr h2.symm]; exact La.sub_mem hv.1 h1
    · exact le_iSup₂_of_le (f := fun x (_ : ¬ q x) => W x) x (by simpa using hx) le_rfl (he1 x v)
  set M := cap La (⨆ x ∈ S, W x) ⊔ cap La (⨆ x ∉ S, W x) with hM
  have hstc : ∀ q : X → Prop, IsStableSubmodule₈ Θ (cap La (⨆ x, ⨆ _ : q x, W x)) := by
    intro q v hv
    refine ⟨hLa v hv.1, ?_⟩
    refine Submodule.iSup_induction _ (motive := fun w => Θ w ∈ ⨆ x, ⨆ _ : q x, W x) hv.2 ?_ ?_ ?_
    · intro x w hw
      by_cases hq : q x
      · rw [iSup_pos hq] at hw
        exact le_iSup₂_of_le (f := fun x (_ : q x) => W x) x hq le_rfl (hW x w hw)
      · rw [iSup_neg hq, Submodule.mem_bot] at hw
        rw [hw, show Θ 0 = 0 from map_zero (AddMonoidHom.mk' Θ hL.1)]; exact Submodule.zero_mem _
    · rw [show Θ 0 = 0 from map_zero (AddMonoidHom.mk' Θ hL.1)]; exact Submodule.zero_mem _
    · intro a b ha hb'; rw [hL.1]; exact Submodule.add_mem _ ha hb'
  have hsup : ∀ A B : Submodule k V, IsStableSubmodule₈ Θ A → IsStableSubmodule₈ Θ B → IsStableSubmodule₈ Θ (A ⊔ B) := by
    intro A B hA hB w hw
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp hw
    rw [hL.1]; exact Submodule.add_mem_sup (hA a ha) (hB b hb')
  have hsM : ∀ m ∈ M, s • m ∈ M := by
    intro w hw
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp hw
    rw [smul_add]; exact Submodule.add_mem_sup (hcs _ ⟨a, ha, rfl⟩) (hcs _ ⟨b, hb', rfl⟩)
  by_contra hne
  have hne' : ¬ La ≤ sm s La ⊔ M := by
    intro hle
    have h1 : ∀ i : ℕ, ∀ v ∈ La, ∃ u ∈ La, v - s ^ i • u ∈ M := by
      intro i
      induction i with
      | zero => intro v hv; exact ⟨v, hv, by simp⟩
      | succ i ih =>
        intro v hv
        obtain ⟨_, ⟨a, ha, rfl⟩, b, hb', rfl⟩ := Submodule.mem_sup.mp (hle hv)
        obtain ⟨u, hu, h2⟩ := ih a ha
        refine ⟨u, hu, ?_⟩
        convert M.add_mem (hsM _ h2) hb' using 1
        change s • a + b - _ = _
        rw [pow_succ', mul_smul, smul_sub]; abel
    refine hne fun v hv => ?_
    obtain ⟨u, hu, h2⟩ := h1 N v hv
    have h3 : s ^ N • u ∈ M := by
      refine (iSup_le fun x => ?_ : _ ≤ M) (hN ⟨u, hu, rfl⟩)
      by_cases hx : x ∈ S
      · exact le_sup_of_le_left fun w hw => ⟨hw.1, le_iSup₂_of_le (f := fun x (_ : x ∈ S) => W x) x hx le_rfl hw.2⟩
      · exact le_sup_of_le_right fun w hw => ⟨hw.1, le_iSup₂_of_le (f := fun x (_ : x ∉ S) => W x) x hx le_rfl hw.2⟩
    simpa using M.add_mem h2 h3
  obtain ⟨U'', -, -, -, a4, y, hy⟩ := exists_stable_step_unique_subquotient hL' (N := n)
    (hsup _ _ (by simpa using stable_scaledSubmodule_pow hD hL hs 1 hLa) (hsup _ _ (hstc _) (hstc _))) hLa
    (sup_le hsL (sup_le inf_le_left inf_le_left))
    (fun t v hv hi => hb t v hv fun a ha => hi a (Submodule.mem_sup_left ha)) hne'
  have hy' : IsSubquotientOf E Θ y M La := isSubquotientOf_mono le_sup_right a4 ((hy y).mpr rfl)
  obtain ⟨x, hx, h1⟩ := (key y M hy' (Finset.univ.filter (· ∈ S))).resolve_left (not_isSubquotientOf_of_le (hFM _))
  obtain ⟨x', hx', h2⟩ := (key y M hy' (Finset.univ.filter (· ∉ S))).resolve_left (not_isSubquotientOf_of_le (by
    have := hFM (· ∉ S)
    simp only [not_not] at this
    rw [sup_comm] at this
    convert this))
  exact hS x (by simpa using hx) x' (by simpa using hx') y h1 h2

end
end AbsoluteGrothendieck.HolonomyTower.IsSubquotientOf
