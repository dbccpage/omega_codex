import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem quo_prod {M : Type} [Monoid M] : ∀ (n m : ℕ) (x : Fin n → M) (J : Fin m → Fin n),
    StrictMono J → (∀ b, b ∉ Set.range J → x b = 1) →
    (List.ofFn x).prod = (List.ofFn fun a => x (J a)).prod := by
  intro n
  induction n with
  | zero =>
    intro m x J _ _
    cases m with
    | zero => rfl
    | succ m => exact (J 0).elim0
  | succ n ih =>
    intro m x J hJ hx
    rw [List.ofFn_succ, List.prod_cons]
    by_cases h0 : (0 : Fin (n + 1)) ∈ Set.range J
    · cases m with
      | zero =>
        obtain ⟨a, _⟩ := h0
        exact a.elim0
      | succ m =>
        have hJ0 : J 0 = 0 := by
          obtain ⟨a, ha⟩ := h0
          have h1 := hJ.monotone (Fin.zero_le a)
          rw [ha] at h1
          exact le_antisymm h1 (Fin.zero_le _)
        have hne : ∀ a : Fin m, J a.succ ≠ 0 := fun a h => by
          have h1 := hJ (Fin.succ_pos a)
          rw [hJ0, h] at h1
          exact lt_irrefl _ h1
        rw [List.ofFn_succ, List.prod_cons, hJ0]
        congr 1
        have h2 := ih m (fun i => x i.succ) (fun a => (J a.succ).pred (hne a)) ?_ ?_
        · simpa only [Fin.succ_pred] using h2
        · intro a b hab
          exact Fin.pred_lt_pred_iff.2 (hJ (Fin.succ_lt_succ_iff.2 hab))
        · intro b hb
          apply hx
          rintro ⟨a, ha⟩
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · rw [hJ0] at ha
            exact (Fin.succ_ne_zero b) ha.symm
          · exact hb ⟨a', by simp only [ha, Fin.pred_succ]⟩
    · rw [hx 0 h0, one_mul]
      have hne : ∀ a : Fin m, J a ≠ 0 := fun a h => h0 ⟨a, h⟩
      have h2 := ih m (fun i => x i.succ) (fun a => (J a).pred (hne a)) ?_ ?_
      · simpa only [Fin.succ_pred] using h2
      · intro a b hab
        exact Fin.pred_lt_pred_iff.2 (hJ hab)
      · intro b hb
        apply hx
        rintro ⟨a, ha⟩
        exact hb ⟨a, by simp only [ha, Fin.pred_succ]⟩

theorem quo_prod_last {M : Type} [Monoid M] {m : ℕ} (ξ : Fin (m + 1) → M) :
    (List.ofFn ξ).prod = (List.ofFn fun i : Fin m => ξ i.castSucc).prod * ξ (Fin.last m) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem quo_rel_map {G G' : Type} [Group G] [Group G'] (f : G →* G') {g n : ℕ}
    (α β : Fin g → G) (x : Fin n → G) :
    f (rel α β x) = rel (fun i => f (α i)) (fun i => f (β i)) (fun c => f (x c)) := by
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv]

theorem quo_rel_fill {G : Type} [Group G] {g n m : ℕ} (α β : Fin g → G) (x : Fin n → G)
    (J : Fin m → Fin n) (hJ : StrictMono J) (hx : ∀ b, b ∉ Set.range J → x b = 1) :
    rel α β x = rel α β (fun a => x (J a)) := by
  rw [rel, rel, quo_prod n m x J hJ hx]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem quo_free {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F) (h : MarkSys p α β x) :
    IsFreeProP p (⊤ : Subgroup F) := by
  classical
  obtain ⟨_, _, hrel, huniv⟩ := h
  let T := Fin g ⊕ Fin g ⊕ Fin m
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let gen : T → F := Sum.elim α (Sum.elim β fun c => x c.castSucc)
  refine ⟨Fintype.card T, fun i => ⟨gen (e.symm i), Subgroup.mem_top _⟩, ?_⟩
  intro P _ _ hP v
  set a : Fin g → P := fun j => v (e (Sum.inl j)) with ha
  set b : Fin g → P := fun j => v (e (Sum.inr (Sum.inl j))) with hb
  set ξ' : Fin m → P := fun c => v (e (Sum.inr (Sum.inr c))) with hξ'
  set C : P := (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod with hC
  set z : P := (C * (List.ofFn ξ').prod)⁻¹ with hz
  set ξ : Fin (m + 1) → P := Fin.snoc (α := fun _ => P) ξ' z with hξ
  have hξc : ∀ c : Fin m, ξ c.castSucc = ξ' c := fun c => by rw [hξ, Fin.snoc_castSucc]
  have hξl : ξ (Fin.last m) = z := by rw [hξ, Fin.snoc_last]
  have hr : rel a b ξ = 1 := by
    rw [rel, quo_prod_last, hξl, ← hC]
    simp only [hξc]
    rw [← mul_assoc, hz, mul_inv_cancel]
  obtain ⟨t, ⟨ht0, hta, htb, htx⟩, htu⟩ := huniv P hP a b ξ hr
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ?_⟩, ?_⟩
  · intro i
    show t (gen (e.symm i)) = v i
    rcases hi : e.symm i with j | j | c
    · show t (α j) = v i
      rw [hta, ha]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (β j) = v i
      rw [htb, hb]
      simp only [← hi, Equiv.apply_symm_apply]
    · show t (x c.castSucc) = v i
      rw [htx, hξc, hξ']
      simp only [← hi, Equiv.apply_symm_apply]
  · rintro t1 ⟨h10, h1v⟩
    let t2 : F →* P := t1.comp (Subgroup.topEquiv (G := F)).symm.toMonoidHom
    have ht2 : ∀ y : F, t2 y = t1 ⟨y, Subgroup.mem_top _⟩ := fun y => rfl
    have h2a : ∀ j, t2 (α j) = a j := by
      intro j
      have := h1v (e (Sum.inl j))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2b : ∀ j, t2 (β j) = b j := by
      intro j
      have := h1v (e (Sum.inr (Sum.inl j)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2c : ∀ c : Fin m, t2 (x c.castSucc) = ξ' c := by
      intro c
      have := h1v (e (Sum.inr (Sum.inr c)))
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have h2l : t2 (x (Fin.last m)) = z := by
      have h3 := quo_rel_map t2 α β x
      rw [hrel, map_one, rel, quo_prod_last] at h3
      simp only [h2a, h2b, h2c] at h3
      rw [← hC, ← mul_assoc] at h3
      rw [hz]
      exact eq_inv_of_mul_eq_one_right h3.symm
    have h2 : t2 = t := by
      apply htu
      refine ⟨h10.comp_continuous (continuous_id.subtype_mk _), h2a, h2b, fun c => ?_⟩
      refine Fin.lastCases ?_ (fun c => ?_) c
      · rw [h2l, hξl]
      · rw [h2c, hξc]
    ext y
    rw [← h2]
    rfl

end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
