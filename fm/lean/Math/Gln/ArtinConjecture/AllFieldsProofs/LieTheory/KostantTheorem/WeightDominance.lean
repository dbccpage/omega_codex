import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightDominanceStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantWeightDominance
open ArtinAllFieldsProofs.P3_11 KosA KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V] {r n : ℕ}

inductive Reach (E : Fin r → Fin n → Fin n → Module.End ℂ V) (v₀ : V) : V → Prop
  | base : Reach E v₀ v₀
  | step {w : V} (t : Fin r) (k l : Fin n) : l < k → Reach E v₀ w → Reach E v₀ (E t k l w)

def rspan (E : Fin r → Fin n → Fin n → Module.End ℂ V) (v₀ : V) : Submodule ℂ V :=
  Submodule.span ℂ {w | Reach E v₀ w}

variable {E : Fin r → Fin n → Fin n → Module.End ℂ V} {v₀ : V} {lam : Fin r → Fin n → ℤ}

theorem low_mem (t : Fin r) {k l : Fin n} (h : l < k) {u : V} (hu : u ∈ rspan E v₀) :
    E t k l u ∈ rspan E v₀ := by
  have h1 : rspan E v₀ ≤ (rspan E v₀).comap (E t k l) :=
    Submodule.span_le.2 fun w hw => Submodule.subset_span (Reach.step t k l h hw)
  exact h1 hu

theorem gen_mem (hrel : ∀ t, GlRel (E t)) (hc : BlocksCommute E)
    (hw0 : ∀ t k, E t k k v₀ = (lam t k : ℂ) • v₀) (hh0 : ∀ t k l, k < l → E t k l v₀ = 0)
    {w : V} (hw : Reach E v₀ w) : ∀ t k l, E t k l w ∈ rspan E v₀ := by
  induction hw with
  | base =>
    intro t k l
    rcases lt_trichotomy k l with h | h | h
    · rw [hh0 t k l h]; exact Submodule.zero_mem _
    · subst h
      rw [hw0 t k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span Reach.base)
    · exact low_mem t h (Submodule.subset_span Reach.base)
  | @step w t' k' l' h' hw ih =>
    intro t k l
    by_cases ht : t = t'
    · subst ht
      have e := LinearMap.congr_fun (hrel t k l k' l') w
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at e
      rw [sub_eq_iff_eq_add.1 e]
      refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (low_mem t h' (ih t k l))
      · split
        · exact ih t k l'
        · exact Submodule.zero_mem _
      · split
        · exact ih t k' l
        · exact Submodule.zero_mem _
    · have e := LinearMap.congr_fun (hc t t' ht k l k' l').eq w
      simp only [Module.End.mul_apply] at e
      rw [e]
      exact low_mem t' h' (ih t k l)

theorem rspan_top (hrel : ∀ t, GlRel (E t)) (hc : BlocksCommute E) (hne : v₀ ≠ 0)
    (hw0 : ∀ t k, E t k k v₀ = (lam t k : ℂ) • v₀) (hh0 : ∀ t k l, k < l → E t k l v₀ = 0)
    (hirr : ∀ U : Submodule ℂ V, (∀ t k l, ∀ u ∈ U, E t k l u ∈ U) → U = ⊥ ∨ U = ⊤) :
    rspan E v₀ = ⊤ := by
  have h1 : ∀ t k l, ∀ u ∈ rspan E v₀, E t k l u ∈ rspan E v₀ := by
    intro t k l u hu
    have h2 : rspan E v₀ ≤ (rspan E v₀).comap (E t k l) :=
      Submodule.span_le.2 fun w hw => gen_mem hrel hc hw0 hh0 hw t k l
    exact h2 hu
  refine (hirr _ h1).resolve_left fun h => hne ?_
  have h2 : v₀ ∈ rspan E v₀ := Submodule.subset_span Reach.base
  rw [h] at h2
  exact (Submodule.mem_bot ℂ).1 h2

theorem step_wt (hrel : ∀ t, GlRel (E t)) (hc : BlocksCommute E) {w : V} {μ : Fin r → Fin n → ℤ}
    (hμ : ∀ t p, E t p p w = (μ t p : ℂ) • w) (t : Fin r) (k l : Fin n) (t' : Fin r) (p : Fin n) :
    E t' p p (E t k l w) = ((μ t' p +
      if t' = t then (if p = k then 1 else 0) - (if p = l then 1 else 0) else 0 : ℤ) : ℂ) • E t k l w := by
  by_cases ht : t' = t
  · subst ht
    have e := LinearMap.congr_fun (hrel t' p p k l) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at e
    rw [sub_eq_iff_eq_add.1 e, hμ t' p, map_smul]
    simp only [if_true]
    have h1 : (if p = k then E t' p l else 0) w = ((if p = k then 1 else 0 : ℤ) : ℂ) • E t' k l w := by
      split_ifs with h
      · subst h; simp
      · simp
    have h2 : (if l = p then E t' k p else 0) w = ((if p = l then 1 else 0 : ℤ) : ℂ) • E t' k l w := by
      by_cases h : p = l
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h1, h2, Int.cast_add, Int.cast_sub, add_smul, sub_smul]
    exact add_comm _ _
  · have e := LinearMap.congr_fun (hc t' t ht p p k l).eq w
    simp only [Module.End.mul_apply] at e
    rw [e, hμ t' p, map_smul, if_neg ht, add_zero]

theorem reach_wt (hrel : ∀ t, GlRel (E t)) (hc : BlocksCommute E)
    (hw0 : ∀ t k, E t k k v₀ = (lam t k : ℂ) • v₀) {w : V} (hw : Reach E v₀ w) :
    ∃ μ : Fin r → Fin n → ℤ, (∀ t p, E t p p w = (μ t p : ℂ) • w) ∧
      ∀ t, (∀ m : Fin n, ∑ k ∈ Finset.Iic m, μ t k ≤ ∑ k ∈ Finset.Iic m, lam t k) ∧
        ∑ k, μ t k = ∑ k, lam t k := by
  induction hw with
  | base => exact ⟨lam, hw0, fun t => ⟨fun m => le_rfl, rfl⟩⟩
  | @step w t k l h hw ih =>
    obtain ⟨μ, hμ, hb⟩ := ih
    refine ⟨fun t' p => μ t' p +
      if t' = t then (if p = k then 1 else 0) - (if p = l then 1 else 0) else 0,
      fun t' p => step_wt hrel hc hμ t k l t' p, fun t' => ?_⟩
    by_cases ht : t' = t
    · subst ht
      simp only [if_true, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_Iic, Finset.mem_univ]
      refine ⟨fun m => ?_, by linarith [(hb t').2]⟩
      have hm := (hb t').1 m
      split_ifs with h1 h2
      · linarith
      · exact absurd (le_trans h.le h1) h2
      · linarith
      · linarith
    · simp only [if_neg ht, add_zero]
      exact hb t'

theorem eig_notin {A : Module.End ℂ V} {s : Set V} (hs : Submodule.span ℂ s = ⊤) {v : V} (hv : v ≠ 0)
    {c : ℂ} (hc : A v = c • v) : ∃ w ∈ s, ∀ d : ℂ, A w = d • w → d = c := by
  by_contra hcon
  push Not at hcon
  have h1 : (⊤ : Submodule ℂ V) ≤ ⨆ (d : ℂ) (_ : d ≠ c), A.eigenspace d := by
    rw [← hs, Submodule.span_le]
    intro w hw
    obtain ⟨d, hd, hdc⟩ := hcon w hw
    exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hdc (Module.End.mem_eigenspace_iff.2 hd))
  exact hv (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep A c) v
    (Module.End.mem_eigenspace_iff.2 hc) (h1 Submodule.mem_top))

theorem sum_apply_wt {w : V} {μ : Fin r → Fin n → ℤ} (hμ : ∀ t p, E t p p w = (μ t p : ℂ) • w)
    (t : Fin r) (s : Finset (Fin n)) :
    (∑ p ∈ s, E t p p) w = ((∑ p ∈ s, μ t p : ℤ) : ℂ) • w := by
  simp [LinearMap.sum_apply, hμ, Finset.sum_smul]

theorem compare_wt (hs : rspan E v₀ = ⊤) {v : V} (hv : v ≠ 0) {ν : Fin r → Fin n → ℤ}
    (hν : ∀ t k, E t k k v = (ν t k : ℂ) • v) (t : Fin r) (s : Finset (Fin n)) (P : ℤ → Prop)
    (hP : ∀ w, Reach E v₀ w → ∃ μ : Fin r → Fin n → ℤ, (∀ t p, E t p p w = (μ t p : ℂ) • w) ∧
      P (∑ p ∈ s, μ t p)) : P (∑ p ∈ s, ν t p) := by
  obtain ⟨w, hw, hd⟩ := eig_notin hs hv (sum_apply_wt hν t s)
  obtain ⟨μ, hμ, hPμ⟩ := hP w hw
  rw [← Int.cast_injective (hd _ (sum_apply_wt hμ t s))]
  exact hPμ

end ArtinAllFieldsLemmas.KostantWeightDominance

open ArtinAllFieldsLemmas.KostantWeightDominance in
theorem ArtinAllFieldsProofs.P3_11.kosWtDomJ_holds : ArtinAllFieldsProofs.P3_11.KosWtDomJ := by
  unfold ArtinAllFieldsProofs.P3_11.KosWtDomJ
  intro V _ _ _ r n E lam ν v hrel hc hH hv hν t
  obtain ⟨⟨v₀, hne, hw0, hh0⟩, hirr⟩ := hH
  have hs := rspan_top hrel hc hne hw0 hh0 hirr
  refine ⟨fun m => compare_wt hs hv hν t (Finset.Iic m) (· ≤ ∑ k ∈ Finset.Iic m, lam t k) fun w hw => ?_,
    compare_wt hs hv hν t Finset.univ (· = ∑ k, lam t k) fun w hw => ?_⟩
  · obtain ⟨μ, h1, h2⟩ := reach_wt hrel hc hw0 hw
    exact ⟨μ, h1, (h2 t).1 m⟩
  · obtain ⟨μ, h1, h2⟩ := reach_wt hrel hc hw0 hw
    exact ⟨μ, h1, (h2 t).2⟩
