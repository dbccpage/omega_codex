import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TraceQuotientSublattice

variable {O M : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M]

theorem trace_quot (P : Submodule O M) [Module.Free O (M ⧸ P)]
    (f : M →ₗ[O] M) (hf : ∀ x ∈ P, f x ∈ P) :
    LinearMap.trace O M f = LinearMap.trace O P (f.restrict hf) +
      LinearMap.trace O (M ⧸ P) (P.mapQ P f hf) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.mkQ LinearMap.id P.mkQ_surjective
  have hs' : ∀ y, P.mkQ (s y) = y := fun y => LinearMap.congr_fun hs y
  set π : M →ₗ[O] M := LinearMap.id - s ∘ₗ P.mkQ with hπ
  have hπP : ∀ x, π x ∈ P := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero]
    simp only [hπ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.Quotient.mk_sub]
    rw [← Submodule.mkQ_apply P (s _), hs']
    simp
  have hsplit : f = f ∘ₗ π + f ∘ₗ (s ∘ₗ P.mkQ) := by
    ext x; simp [hπ]
  conv_lhs => rw [hsplit]
  rw [map_add]
  congr 1
  · rw [← LinearMap.trace_restrict_eq_of_forall_mem P (f ∘ₗ π) (fun x => hf _ (hπP x))]
    congr 1
    ext ⟨x, hx⟩
    have h0 : P.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero P).2 hx
    simp [hπ, h0]
  · have := LinearMap.trace_comp_comm' (R := O) P.mkQ (f ∘ₗ s)
    rw [show f ∘ₗ (s ∘ₗ P.mkQ) = (f ∘ₗ s) ∘ₗ P.mkQ by rfl, this]
    congr 1
    ext m
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    · rw [Submodule.Quotient.eq, ← map_sub]
      apply hf
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply P (s _),
        hs']
      simp

omit [IsPrincipalIdealRing O] in
theorem trace_eq_of_finiteIndex_intertwining {N P : Type} [AddCommGroup N] [Module O N] [Module.Free O N]
    [Module.Finite O N] [AddCommGroup P] [Module O P] [Module.Free O P] [Module.Finite O P]
    (δ : N →ₗ[O] P) (hδ : Function.Injective δ) (n : O) (hn : n ≠ 0)
    (hP : ∀ z, ∃ v, δ v = n • z) (f : P →ₗ[O] P) (g : N →ₗ[O] N) (hfg : f ∘ₗ δ = δ ∘ₗ g) :
    LinearMap.trace O P f = LinearMap.trace O N g := by
  let e := LinearEquiv.ofInjective δ hδ
  let c : P →ₗ[O] LinearMap.range δ :=
    LinearMap.codRestrict (LinearMap.range δ) (n • LinearMap.id) (fun z => by
      obtain ⟨v, hv⟩ := hP z
      exact ⟨v, by simpa using hv⟩)
  let ε : P →ₗ[O] N := (e.symm : LinearMap.range δ →ₗ[O] N) ∘ₗ c
  have hε : ∀ z, δ (ε z) = n • z := by
    intro z
    calc δ (ε z) = ((e (e.symm (c z)) : LinearMap.range δ) : P) := rfl
      _ = (c z : P) := by rw [e.apply_symm_apply]
      _ = n • z := by simp [c]
  have hεδ : ∀ v, ε (δ v) = n • v := by
    intro v; apply hδ; rw [hε, map_smul]
  have h1 : δ ∘ₗ (ε ∘ₗ f) = n • f := by
    ext z; simp [hε]
  have h2 : (ε ∘ₗ f) ∘ₗ δ = n • g := by
    ext v
    have := LinearMap.congr_fun hfg v
    simp only [LinearMap.comp_apply] at this
    simp [this, hεδ]
  have h3 := LinearMap.trace_comp_comm' (R := O) (ε ∘ₗ f) δ
  rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
  exact mul_left_cancel₀ hn h3

end TraceQuotientSublattice
end G
end PadicSections
