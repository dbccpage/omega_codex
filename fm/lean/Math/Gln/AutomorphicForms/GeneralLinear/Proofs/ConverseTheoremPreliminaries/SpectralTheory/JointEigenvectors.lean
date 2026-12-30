import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

open Module

namespace GeneralLinearForms.Proofs₂.CommutingJointEigenvectors

theorem joint {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (𝒯 : Set (Module.End ℂ E))
    (hc : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, Commute S T) : ∀ (n : ℕ) (U : Submodule ℂ E), finrank ℂ U = n → U ≠ ⊥ →
      (∀ T ∈ 𝒯, ∀ x ∈ U, T x ∈ U) → ∃ x ∈ U, x ≠ 0 ∧ ∀ T ∈ 𝒯, ∃ c : ℂ, T x = c • x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hn hU hinv
    by_cases h : ∀ T ∈ 𝒯, ∃ c : ℂ, ∀ x ∈ U, T x = c • x
    · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact ⟨x, hx, hx0, fun T hT => (h T hT).imp fun c hc => hc x hx⟩
    · push Not at h
      obtain ⟨T, hT, hTc⟩ := h
      have : Nontrivial U := (Submodule.nontrivial_iff_ne_bot).mpr hU
      obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (T.restrict (hinv T hT))
      obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
      have hv1 : T (v : E) = c • (v : E) := by
        have := congrArg Subtype.val hv.apply_eq_smul
        simpa using this
      have hv0 : (v : E) ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
      obtain ⟨y, hy, hyc⟩ := hTc c
      have hlt : U ⊓ Module.End.eigenspace T c < U := by
        refine lt_of_le_of_ne inf_le_left fun he => hyc ?_
        have : y ∈ U ⊓ Module.End.eigenspace T c := by rw [he]; exact hy
        exact Module.End.mem_eigenspace_iff.mp this.2
      obtain ⟨x, hx, hx0, hxe⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) (U ⊓ Module.End.eigenspace T c) rfl
        (fun hb => hv0 ((Submodule.mem_bot ℂ).mp (hb ▸ ⟨v.2, Module.End.mem_eigenspace_iff.mpr hv1⟩)))
        (fun S hS x hx => ⟨hinv S hS x hx.1, Module.End.mem_eigenspace_iff.mpr (by
          have h1 : T (S x) = S (T x) := congrArg (fun f : Module.End ℂ E => f x) (hc T hT S hS).eq
          rw [h1, Module.End.mem_eigenspace_iff.mp hx.2, map_smul])⟩)
      exact ⟨x, hx.1, hx0, hxe⟩

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.JointEigenvectorsSpan := by
  intro E _ _ _ b 𝒯 hdef hcom hadj
  set W := Submodule.span ℂ {x | ∀ T ∈ 𝒯, ∃ c : ℂ, T x = c • x} with hW
  have hinv : ∀ T ∈ 𝒯, ∀ y ∈ W, T y ∈ W := by
    intro T hT
    have : W ≤ W.comap T := Submodule.span_le.mpr fun x hx => by
      obtain ⟨c, hc⟩ := hx T hT
      show T x ∈ W
      rw [hc]
      exact W.smul_mem c (Submodule.subset_span hx)
    exact this
  by_contra hne
  let U : Submodule ℂ E :=
    { carrier := {x | ∀ y ∈ W, b x y = 0}
      add_mem' := fun {x x'} hx hx' y hy => by rw [map_add, LinearMap.add_apply, hx y hy, hx' y hy, add_zero]
      zero_mem' := fun y _ => by rw [map_zero, LinearMap.zero_apply]
      smul_mem' := fun c x hx y hy => by rw [map_smul, LinearMap.smul_apply, hx y hy, smul_zero] }
  have hU : U ≠ ⊥ := by
    let w := Module.finBasis ℂ W
    let f : E →ₗ[ℂ] (Fin (finrank ℂ W) → ℂ) := LinearMap.pi fun i => b.flip (w i : E)
    have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_fin_fun]
      exact Submodule.finrank_lt hne)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    intro hb
    apply hx0
    rw [← Submodule.mem_bot ℂ, ← hb]
    have h0 : (b x).domRestrict W = 0 := w.ext fun i => by
      have := congrFun (LinearMap.mem_ker.mp hx) i
      simpa [f] using this
    intro y hy
    exact congrArg (fun g : W →ₗ⋆[ℂ] ℂ => g ⟨y, hy⟩) h0
  obtain ⟨x, hx, hx0, hxe⟩ := joint 𝒯 hcom _ U rfl hU (fun T hT x hx y hy => by
    obtain ⟨S, hS, S', hS', h⟩ := hadj T hT
    rw [h]
    exact hx _ (hinv S hS _ (hinv S' hS' y hy)))
  exact hx0 (hdef x (hx x (Submodule.subset_span hxe)))

end GeneralLinearForms.Proofs₂.CommutingJointEigenvectors
