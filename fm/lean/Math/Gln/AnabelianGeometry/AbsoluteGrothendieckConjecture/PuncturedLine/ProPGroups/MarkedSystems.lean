import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem lc_top {P : Type} [Group P] (t : (⊤ : Subgroup F) →* P) (ht : IsLocallyConstant t) :
    IsLocallyConstant (t.comp (Subgroup.topEquiv.symm.toMonoidHom) : F → P) :=
  (show IsLocallyConstant (fun y : F => t ⟨y, Subgroup.mem_top y⟩) from
    ht.comp_continuous (continuous_id.subtype_mk _))

theorem prod_ofFn_eq_mul_last {G : Type} [Monoid G] {m : ℕ} (x : Fin (m + 1) → G) :
    (List.ofFn x).prod = (List.ofFn fun i => x i.castSucc).prod * x (Fin.last m) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem map_prod_ofFn {G P : Type} [Monoid G] [Monoid P] (T : G →* P) {n : ℕ} (x : Fin n → G) :
    T (List.ofFn x).prod = (List.ofFn fun i => T (x i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

theorem map_eq_of_castSucc_of_prod_eq_one {G P : Type} [Group G] [Group P] (T : G →* P) {m : ℕ} (x : Fin (m + 1) → G)
    (ξ : Fin (m + 1) → P) (h1 : (List.ofFn x).prod = 1) (h2 : (List.ofFn ξ).prod = 1)
    (h : ∀ i : Fin m, T (x i.castSucc) = ξ i.castSucc) : ∀ c, T (x c) = ξ c := by
  intro c
  refine Fin.lastCases ?_ (fun i => h i) c
  have e1 := congrArg T h1
  rw [map_one, map_prod_ofFn, prod_ofFn_eq_mul_last] at e1
  rw [prod_ofFn_eq_mul_last] at h2
  have e2 : (List.ofFn fun i : Fin m => T (x i.castSucc)) = List.ofFn fun i => ξ i.castSucc := by
    congr 1
    funext i
    exact h i
  simp only [e2] at e1
  exact mul_left_cancel (e1.trans h2.symm)

variable [IsTopologicalGroup F]

theorem freeSys_and_prod_eq_one_iff_markSys {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 1) → F) (α β : Fin 0 → F) :
    (FreeSys p (⊤ : Subgroup F) m (fun i => ⟨x i.castSucc, Subgroup.mem_top _⟩) ∧ (List.ofFn x).prod = 1) ↔
      MarkSys p α β x := by
  constructor
  · rintro ⟨hf, h1⟩
    refine ⟨by omega, by omega, by simpa [rel] using h1, ?_⟩
    intro P _ _ hP a b ξ hξ
    have hξ' : (List.ofFn ξ).prod = 1 := by simpa [rel] using hξ
    obtain ⟨t, ⟨ht, htx⟩, hu⟩ := hf P hP (fun i => ξ i.castSucc)
    refine ⟨t.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom,
      ⟨lc_top t ht, fun i => i.elim0, fun i => i.elim0,
        map_eq_of_castSucc_of_prod_eq_one (t.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom) x ξ h1 hξ' fun i => htx i⟩, ?_⟩
    rintro t' ⟨ht', -, -, hx'⟩
    have e := hu (t'.comp (⊤ : Subgroup F).subtype) ⟨ht'.comp_continuous continuous_subtype_val,
      fun i => hx' i.castSucc⟩
    ext y
    rw [← e]
    rfl
  · intro hM
    have h1 : (List.ofFn x).prod = 1 := by simpa [rel] using hM.2.2.1
    refine ⟨?_, h1⟩
    intro P _ _ hP α'
    let ξ : Fin (m + 1) → P := Fin.snoc (α := fun _ => P) α' ((List.ofFn α').prod)⁻¹
    have hξc : ∀ i : Fin m, ξ i.castSucc = α' i := fun i => by simp [ξ]
    have hξ : (List.ofFn ξ).prod = 1 := by
      rw [prod_ofFn_eq_mul_last]
      simp [ξ]
    obtain ⟨t, ⟨ht, -, -, htx⟩, hu⟩ := hM.2.2.2 P hP (fun i => i.elim0) (fun i => i.elim0) ξ
      (by simpa [rel] using hξ)
    refine ⟨t.comp (⊤ : Subgroup F).subtype, ⟨ht.comp_continuous continuous_subtype_val, fun i => ?_⟩, ?_⟩
    · show t (x i.castSucc) = α' i
      rw [htx, hξc]
    · rintro t' ⟨ht', hx'⟩
      have e := hu (t'.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom) ⟨lc_top t' ht',
        fun i => i.elim0, fun i => i.elim0,
        map_eq_of_castSucc_of_prod_eq_one (t'.comp (Subgroup.topEquiv : (⊤ : Subgroup F) ≃* F).symm.toMonoidHom) x ξ h1 hξ
          fun i => (hx' i).trans (hξc i).symm⟩
      ext y
      rw [← e]
      rfl

theorem sys_freeP {m : ℕ} (hm : 2 ≤ m) (x : Fin (m + 1) → F) (α β : Fin 0 → F) (h : MarkSys p α β x) :
    IsFreeProP p (⊤ : Subgroup F) :=
  ⟨m, _, ((freeSys_and_prod_eq_one_iff_markSys p hm x α β).2 h).1⟩

end

theorem markSys_of_freeSys_of_prod_eq_one : ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (m : ℕ) (α β : Fin 0 → F)
    (x : Fin (m + 1) → F), 2 ≤ m →
    FreeSys p (⊤ : Subgroup F) m (fun i : Fin m => ⟨x i.castSucc, Subgroup.mem_top _⟩) → (List.ofFn x).prod = 1 →
    MarkSys p α β x := fun _ _ _ _ _ α β x hm hf h1 => (freeSys_and_prod_eq_one_iff_markSys p hm x α β).1 ⟨hf, h1⟩

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
