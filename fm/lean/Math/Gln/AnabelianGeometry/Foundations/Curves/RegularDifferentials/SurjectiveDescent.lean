import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamily
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DualFamilyData

noncomputable section

open Classical

namespace PadicSections.G.Mv.DualFamilyDescent

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership

theorem desc' {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (L : Subfield Ω) {n : ℕ}
    (P : Set V) (h0 : (0 : V) ∈ P) (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hsm : ∀ a ∈ L, ∀ x ∈ P, a • x ∈ P) (hsp : Submodule.span Ω P = ⊤)
    (ev : V →ₗ[Ω] (Fin n → Ω)) (hs : Function.Surjective ev)
    (hL : ∀ x ∈ P, ∀ j, ev x j ∈ L) :
    ∃ α : Fin n → V, (∀ i, α i ∈ P) ∧ (∀ i j, ev (α i) j = if i = j then 1 else 0) := by
  have hsum : ∀ {m : ℕ} (g : Fin m → V), (∀ r, g r ∈ P) → ∑ r, g r ∈ P := by
    intro m g hg
    exact Finset.sum_induction _ (· ∈ P) (fun a b ha hb => hadd a ha b hb) h0 (fun r _ => hg r)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective L Ω))
  have hπa : ∀ a : L, π (a : Ω) = a := fun a => by
    have := LinearMap.congr_fun hπ a
    exact this
  have hπl : ∀ (c : Ω), c ∈ L → ∀ x : Ω, ((π (x * c) : L) : Ω) = (π x : Ω) * c := by
    intro c hc x
    have e : x * c = (⟨c, hc⟩ : L) • x := by
      rw [Subfield.smul_def]; simp [mul_comm]
    rw [e, map_smul, smul_eq_mul]; simp [mul_comm]
  have key : ∀ i, ∃ a ∈ P, ∀ j, ev a j = if i = j then 1 else 0 := by
    intro i
    obtain ⟨x, hx⟩ := hs (Pi.single i 1)
    have hxs : x ∈ Submodule.span Ω P := by rw [hsp]; trivial
    obtain ⟨m, f, g, hfg⟩ := (Submodule.mem_span_set' (R := Ω)).1 hxs
    refine ⟨∑ r, ((π (f r) : L) : Ω) • (g r : V), hsum _ (fun r => hsm _ (π (f r)).2 _ (g r).2), ?_⟩
    intro j
    have hxj : ev x j = ∑ r, f r * ev (g r) j := by
      rw [← hfg, map_sum]; simp
    have hδ : ev x j = if i = j then 1 else 0 := by
      rw [hx]; by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, Pi.single_apply, if_neg (Ne.symm h)]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ((π (if i = j then (1 : Ω) else 0) : L) : Ω) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · rw [if_pos h]; show ((π ((1:L):Ω)) : Ω) = ((1:L):Ω); rw [hπa]
      · rw [if_neg h]; simp
    rw [← h1, ← hδ, hxj, map_sum]
    push_cast
    refine Finset.sum_congr rfl (fun r _ => ?_)
    exact (hπl _ (hL _ (g r).2 j) _).symm
  choose α hαP hαe using key
  exact ⟨α, hαP, hαe⟩

end PadicSections.G.Mv.DualFamilyDescent
