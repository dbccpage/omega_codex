import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.IntersectionForm

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem conjByPartialProd_congr {Q : Type} [Group Q] {a a' : ℕ → Q} (j : ℕ) (h : ∀ k ≤ j, a k = a' k) :
    conjByPartialProd₂ a j = conjByPartialProd₂ a' j := by
  unfold conjByPartialProd₂
  rw [dbl_P_congr j (fun k hk => h k (le_of_lt hk)), h j le_rfl]

theorem dbl_t_congr {Q : Type} [Group Q] {a a' b b' : ℕ → Q} (j : ℕ) (h : ∀ k < j, a k = a' k)
    (hb : b j = b' j) : dbl_t a b j = dbl_t a' b' j := by
  unfold dbl_t
  rw [dbl_P_congr j h, hb]

section UP
variable {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ} (α β : Fin g → F) (x : Fin (m + 1) → F)
  {D : Type} [Group D] [TopologicalSpace D] (vA vB : Fin (g + m + g) → D) (i i' : F →* D)

theorem dbl_hExists (hM : MarkSys p α β x)
    (hiα : ∀ k, i (α k) = vA (leftBlockIndex k)) (hiβ : ∀ k, i (β k) = vB (leftBlockIndex k))
    (hix : ∀ c, i (x c) = dbl_xi vA vB c)
    (hi'α : ∀ k, i' (α k) = vB (dbl_posR k)) (hi'β : ∀ k, i' (β k) = vA (dbl_posR k))
    (hi'x : ∀ c, i' (x c) = dbl_xi' vA vB c) (hic : Continuous i) (hi'c : Continuous i')
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P)
    (hlim : ∀ a b : Fin (g + m + g) → P, (List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1 →
      ∃ t : D →* P, Continuous t ∧ (∀ j, t (vA j) = a j) ∧ ∀ j, t (vB j) = b j)
    (u u' : F →* P) (τ : Fin (m + 1) → P) (hu : Continuous u) (hu' : Continuous u')
    (hτ : τ (Fin.last m) = 1) (hc : ∀ c, u (x c) = τ c * u' (x c) * (τ c)⁻¹) :
    ∃ h : D →* P, Continuous h ∧ (∀ z, h (i z) = u z) ∧ (∀ z, h (i' z) = u' z) ∧
      ∀ c, h (dbl_tt vA vB c) = τ c := by
  obtain ⟨uN, huN⟩ : ∃ f : ℕ → P, f = dbl_ext m fun j => u (x j.castSucc) := ⟨_, rfl⟩
  obtain ⟨τN, hτN⟩ : ∃ f : ℕ → P, f = dbl_ext m fun j => τ j.castSucc := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ f : Fin (g + m + g) → P,
      f = dbl_vals (fun k => u (α k)) (fun j : Fin m => conjGeneratorSeq uN j) (fun k => u' (β k)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ f : Fin (g + m + g) → P,
      f = dbl_vals (fun k => u (β k)) (fun j : Fin m => conjInverseSeq uN τN j) (fun k => u' (α k)) := ⟨_, rfl⟩
  have hRu : (List.ofFn fun k => u (α k) * u (β k) * (u (α k))⁻¹ * (u (β k))⁻¹).prod *
      ((List.ofFn fun c : Fin m => u (x c.castSucc)).prod * u (x (Fin.last m))) = 1 := by
    have h := congrArg u hM.2.2.1
    rw [dbl_rel_map, map_one, dbl_rel_last] at h
    simpa only [Function.comp_apply] using h
  have hRu' : (List.ofFn fun k => u' (α k) * u' (β k) * (u' (α k))⁻¹ * (u' (β k))⁻¹).prod *
      ((List.ofFn fun c : Fin m => u' (x c.castSucc)).prod * u' (x (Fin.last m))) = 1 := by
    have h := congrArg u' hM.2.2.1
    rw [dbl_rel_map, map_one, dbl_rel_last] at h
    simpa only [Function.comp_apply] using h
  have hlast : u (x (Fin.last m)) = u' (x (Fin.last m)) := by rw [hc, hτ]; group
  have hx' : ∀ j : Fin m, (τN j)⁻¹ * uN j * τN j = u' (x j.castSucc) := by
    intro j
    rw [hτN, huN]
    simp only [dbl_ext_lt]
    rw [hc]
    group
  have hU : (List.ofFn fun j : Fin m => uN j) = List.ofFn fun j => u (x j.castSucc) := by
    rw [huN]
    simp only [dbl_ext_lt]
  have hrel : (List.ofFn fun j => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1 := by
    rw [dbl_split]
    simp only [ha, hb, dbl_vals_L, dbl_vals_M, dbl_vals_R]
    rw [dbl_C_congr (a' := conjGeneratorSeq uN) (b' := conjInverseSeq uN τN) m (fun j hj => by simp [dbl_ext, hj])
      (fun j hj => by simp [dbl_ext, hj])]
    have hC := dbl_prod_ix' (conjGeneratorSeq uN) (conjInverseSeq uN τN) m
    simp only [dbl_ix', recover_of_conjGeneratorSeq_conjInverseSeq, conjByPartialProd_conjGeneratorSeq, hx'] at hC
    rw [partialProd_conjGeneratorSeq, ← dbl_prod_Y, hU] at hC
    have hC' : dbl_C (conjGeneratorSeq uN) (conjInverseSeq uN τN) m =
        (List.ofFn fun j : Fin m => u (x j.castSucc)).prod *
          ((List.ofFn fun j : Fin m => u' (x j.castSucc)).prod)⁻¹ := by
      rw [hC]; group
    rw [hC', eq_inv_of_mul_eq_one_left hRu, eq_inv_of_mul_eq_one_left hRu', hlast]
    group
  obtain ⟨h, hh, hA, hB⟩ := hlim a b hrel
  have haN : ∀ j < m, h (middleSequence vA j) = conjGeneratorSeq uN j := fun j hj => by
    rw [middleSequence_apply_fin vA ⟨j, hj⟩, hA, ha, dbl_vals_M]
  have hbN : ∀ j < m, h (middleSequence vB j) = conjInverseSeq uN τN j := fun j hj => by
    rw [middleSequence_apply_fin vB ⟨j, hj⟩, hB, hb, dbl_vals_M]
  have hPm : h (dbl_P (middleSequence vA) m) = dbl_Y uN m := by
    rw [dbl_P_map, dbl_P_congr m (a' := conjGeneratorSeq uN) (fun k hk => haN k hk), partialProd_conjGeneratorSeq]
  have hixj : ∀ j : Fin m, h (conjByPartialProd₂ (middleSequence vA) j) = u (x j.castSucc) := fun j => by
    rw [map_conjByPartialProd, conjByPartialProd_congr j (a' := conjGeneratorSeq uN) (fun k hk => haN k (by omega)), conjByPartialProd_conjGeneratorSeq, huN]
    simp only [dbl_ext_lt]
  have httj : ∀ j : Fin m, h (dbl_t (middleSequence vA) (middleSequence vB) j) = τ j.castSucc := fun j => by
    rw [dbl_t_map, dbl_t_congr j (a' := conjGeneratorSeq uN) (b' := conjInverseSeq uN τN) (fun k hk => haN k (by omega))
      (hbN j j.isLt), recover_of_conjGeneratorSeq_conjInverseSeq, hτN]
    simp only [dbl_ext_lt]
  have hRh : h (dbl_R vA vB) =
      (List.ofFn fun k => u (α k) * u (β k) * (u (α k))⁻¹ * (u (β k))⁻¹).prod := by
    unfold dbl_R
    rw [map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_mul, map_inv, hA, hB, ha, hb, dbl_vals_L]
  have hxi : ∀ c, h (dbl_xi vA vB c) = u (x c) := by
    intro c
    induction c using Fin.lastCases with
    | last =>
      rw [dbl_xi_last, map_inv, map_mul, hPm, hRh, ← dbl_prod_Y, hU, eq_inv_of_mul_eq_one_left hRu]
      group
    | cast j => rw [dbl_xi_cs, hixj]
  have htt : ∀ c, h (dbl_tt vA vB c) = τ c := by
    intro c
    induction c using Fin.lastCases with
    | last => rw [dbl_tt_last, map_one, hτ]
    | cast j => rw [dbl_tt_cs, httj]
  refine ⟨h, hh, fun z => ?_, fun z => ?_, htt⟩
  · have e := dbl_markUniq p α β x hM P hP (h.comp i) u (hh.comp hic) hu
      (fun k => by rw [MonoidHom.comp_apply, hiα, hA, ha, dbl_vals_L])
      (fun k => by rw [MonoidHom.comp_apply, hiβ, hB, hb, dbl_vals_L])
      (fun c => by rw [MonoidHom.comp_apply, hix, hxi])
    exact DFunLike.congr_fun e z
  · have e := dbl_markUniq p α β x hM P hP (h.comp i') u' (hh.comp hi'c) hu'
      (fun k => by rw [MonoidHom.comp_apply, hi'α, hB, hb, dbl_vals_R])
      (fun k => by rw [MonoidHom.comp_apply, hi'β, hA, ha, dbl_vals_R])
      (fun c => by
        rw [MonoidHom.comp_apply, hi'x, dbl_xi', map_mul, map_mul, map_inv, hxi, htt, hc]
        group)
    exact DFunLike.congr_fun e z

theorem dbl_hUniq (hiα : ∀ k, i (α k) = vA (leftBlockIndex k)) (hiβ : ∀ k, i (β k) = vB (leftBlockIndex k))
    (hix : ∀ c, i (x c) = dbl_xi vA vB c)
    (hi'α : ∀ k, i' (α k) = vB (dbl_posR k)) (hi'β : ∀ k, i' (β k) = vA (dbl_posR k))
    {P : Type} [Group P] [TopologicalSpace P]
    (huniq : ∀ t₁ t₂ : D →* P, Continuous t₁ → Continuous t₂ → (∀ j, t₁ (vA j) = t₂ (vA j)) →
      (∀ j, t₁ (vB j) = t₂ (vB j)) → t₁ = t₂)
    (h₁ h₂ : D →* P) (c₁ : Continuous h₁) (c₂ : Continuous h₂) (e₁ : ∀ z, h₁ (i z) = h₂ (i z))
    (e₂ : ∀ z, h₁ (i' z) = h₂ (i' z)) (e₃ : ∀ c, h₁ (dbl_tt vA vB c) = h₂ (dbl_tt vA vB c)) :
    h₁ = h₂ := by
  have hixj : ∀ j : Fin m, h₁ (conjByPartialProd₂ (middleSequence vA) j) = h₂ (conjByPartialProd₂ (middleSequence vA) j) := fun j => by
    rw [← dbl_xi_cs, ← hix, e₁]
  have hP : ∀ k ≤ m, h₁ (dbl_P (middleSequence vA) k) = h₂ (dbl_P (middleSequence vA) k) := by
    intro k
    induction k with
    | zero => intro _; simp [dbl_P]
    | succ k ih =>
      intro hk
      simp only [dbl_P, map_mul]
      rw [dbl_a_eq (middleSequence vA) k]
      simp only [map_mul, map_inv]
      rw [ih (by omega), hixj ⟨k, by omega⟩]
  apply huniq h₁ h₂ c₁ c₂
  · intro j
    refine congrFun (dbl_fun_ext (v := fun j => h₁ (vA j)) (w := fun j => h₂ (vA j))
      (fun k => ?_) (fun j => ?_) (fun k => ?_)) j
    · show h₁ (vA (leftBlockIndex k)) = h₂ (vA (leftBlockIndex k))
      rw [← hiα, e₁]
    · show h₁ (vA (dbl_posM j)) = h₂ (vA (dbl_posM j))
      rw [← middleSequence_apply_fin vA j, dbl_a_eq (middleSequence vA) j]
      simp only [map_mul, map_inv]
      rw [hP j j.isLt.le, hixj j]
    · show h₁ (vA (dbl_posR k)) = h₂ (vA (dbl_posR k))
      rw [← hi'β, e₂]
  · intro j
    refine congrFun (dbl_fun_ext (v := fun j => h₁ (vB j)) (w := fun j => h₂ (vB j))
      (fun k => ?_) (fun j => ?_) (fun k => ?_)) j
    · show h₁ (vB (leftBlockIndex k)) = h₂ (vB (leftBlockIndex k))
      rw [← hiβ, e₁]
    · show h₁ (vB (dbl_posM j)) = h₂ (vB (dbl_posM j))
      rw [← middleSequence_apply_fin vB j, dbl_b_eq (middleSequence vA) (middleSequence vB) j]
      simp only [map_mul, map_inv]
      rw [hP j j.isLt.le, ← dbl_tt_cs, e₃]
    · show h₁ (vB (dbl_posR k)) = h₂ (vB (dbl_posR k))
      rw [← hi'α, e₂]
end UP

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
