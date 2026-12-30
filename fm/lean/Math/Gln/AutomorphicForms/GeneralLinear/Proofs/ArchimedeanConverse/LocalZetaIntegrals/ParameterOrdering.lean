import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ConverseData
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open Complex MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterOrdering
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

theorem sub_refl (N : ℕ) (L : List CharacterEntry) : Sub volume N (1 : ℝ) L L := fun f hf => ⟨f, hf, rfl⟩
theorem sub_trans {N : ℕ} {L₁ L₂ L₃ : List CharacterEntry} (h₁ : Sub volume N (1 : ℝ) L₁ L₂) (h₂ : Sub volume N (1 : ℝ) L₂ L₃) : Sub volume N (1 : ℝ) L₁ L₃ := fun f hf => by
  obtain ⟨g, hg, e1⟩ := h₁ f hf
  obtain ⟨j, hj, e2⟩ := h₂ g hg
  exact ⟨j, hj, e1.trans e2⟩

theorem sub_perm (hs : ArchimedeanWhittaker.St_swap) {U U' : List CharacterEntry} (h : U.Perm U') : (∀ x ∈ U, ∀ y ∈ U, ¬ IsLinkedBelow ℝ x y) → ∀ (A B : List CharacterEntry) (N : ℕ), (A ++ U ++ B).length = N →
    Sub volume N (1 : ℝ) (A ++ U ++ B) (A ++ U' ++ B) := by
  induction h with
  | nil => intro _ A B N _; exact sub_refl _ _
  | cons x _ ih =>
    intro hU A B N hN
    have := ih (fun a ha b hb => hU a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) (A ++ [x]) B N (by simpa using hN)
    simpa using this
  | swap x y l =>
    intro hU A B N hN
    have h1 := hs ℝ volume 1 GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR one_ne_zero A (l ++ B) x y (hU x (by simp) y (by simp))
    have hl : A.length + (l ++ B).length + 2 = N := by rw [← hN]; simp; omega
    rw [hl] at h1
    simpa using h1
  | trans h₁ _ ih₁ ih₂ =>
    intro hU A B N hN
    refine sub_trans (ih₁ hU A B N hN) (ih₂ (fun a ha b hb => hU a (h₁.mem_iff.2 ha) b (h₁.mem_iff.2 hb)) A B N ?_)
    rw [← hN]; simp [h₁.length_eq]

theorem pr0 (z : ℂ) : pr ((0 : ℤ), z) = [((1 : ℤ), z), ((0 : ℤ), z)] := by simp [pr]

theorem perm_rep (a b : CharacterEntry) (j : ℕ) : (List.replicate j a ++ List.replicate j b).Perm ((List.replicate j ()).flatMap fun _ => [a, b]) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.replicate_succ, List.flatMap_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons a ?_
    exact List.perm_middle.trans (List.Perm.cons b ih)

theorem nlt (z : ℂ) (x y : CharacterEntry) (hx : x = ((1 : ℤ), z) ∨ x = ((0 : ℤ), z)) (hy : y = ((1 : ℤ), z) ∨ y = ((0 : ℤ), z)) : ¬ IsLinkedBelow ℝ x y := by
  unfold IsLinkedBelow
  have hd : dd ℝ = 1 := by simp [dd]
  have key : ∀ d : ℤ, iL ℝ (d, (1 : ℂ)) ≠ 0 := fun d => by
    simp only [iL, hd, if_true]
    refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp only [add_re, one_re, natCast_re]
    have : (0 : ℝ) ≤ (wt ℝ d : ℝ) := Nat.cast_nonneg _
    linarith
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simpa using key _

theorem main : ArchimedeanWhittaker.St_swap → WhittakerSpaceInclusion := by
  intro hs L₀ z j
  have e : bL (L₀ ++ List.replicate j ((0 : ℤ), z)) = bL L₀ ++ ((List.replicate j ()).flatMap fun _ => [((1 : ℤ), z), ((0 : ℤ), z)]) ++ [] := by
    unfold bL
    rw [List.flatMap_append, List.append_nil]
    congr 1
    induction j with
    | zero => rfl
    | succ j ih => simp only [List.replicate_succ, List.flatMap_cons, ih, pr0]
  have hlen : (bL L₀).length = 2 * L₀.length := by
    unfold bL
    induction L₀ with
    | nil => rfl
    | cons x l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [pr]; omega
  have h := sub_perm hs (perm_rep ((1 : ℤ), z) ((0 : ℤ), z) j) (fun x hx y hy => nlt z x y
      (by rcases List.mem_append.1 hx with h | h <;> simp [List.eq_of_mem_replicate h])
      (by rcases List.mem_append.1 hy with h | h <;> simp [List.eq_of_mem_replicate h]))
    (bL L₀) [] (2 * (L₀.length + j)) (by simp [hlen]; omega)
  rw [e]
  simpa [List.append_assoc] using h

end GeneralLinearForms.Proofs₂.ParameterOrdering
