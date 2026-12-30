import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem charpoly_eq_of_linearEquiv_conj {k M N : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [FiniteDimensional k M] [FiniteDimensional k N] (e : M ≃ₗ[k] N)
    (f : M →ₗ[k] M) (g : N →ₗ[k] N) (h : ∀ x, e (f x) = g (e x)) : g.charpoly = f.charpoly := by
  rw [← e.charpoly_conj f]
  congr 1
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [LinearEquiv.conj_apply, h]

theorem charpoly_eq_of_common_surjection {k X W U : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] [FiniteDimensional k W]
    [FiniteDimensional k U] (hdim : Module.finrank k W = Module.finrank k U)
    (π : X →ₗ[k] W) (hπ : Function.Surjective π) (ε : X →ₗ[k] U)
    (hker : LinearMap.ker ε ≤ LinearMap.ker π) (LX : X →ₗ[k] X) (AW : W →ₗ[k] W)
    (SU : U →ₗ[k] U) (h1 : ∀ x, π (LX x) = AW (π x)) (h2 : ∀ x, ε (LX x) = SU (ε x)) :
    AW.charpoly = SU.charpoly := by
  set K := LinearMap.ker ε with hKdef
  have hK : K ≤ K.comap LX := fun x hx => by
    simp only [Submodule.mem_comap, K, LinearMap.mem_ker] at hx ⊢
    rw [h2, hx, map_zero]
  let L' := K.mapQ K LX hK
  let ε' := K.liftQ ε le_rfl
  let π' := K.liftQ π hker
  have hε' : Function.Injective ε' := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have hπ' : Function.Surjective π' := by
    intro w
    obtain ⟨x, rfl⟩ := hπ w
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have : FiniteDimensional k (X ⧸ K) := FiniteDimensional.of_injective ε' hε'
  have hle1 : Module.finrank k (X ⧸ K) ≤ Module.finrank k U :=
    LinearMap.finrank_le_finrank_of_injective hε'
  have hle2 : Module.finrank k W ≤ Module.finrank k (X ⧸ K) := by
    have := LinearMap.finrank_range_le π'
    rwa [LinearMap.range_eq_top.2 hπ', finrank_top] at this
  have hεb : Function.Bijective ε' :=
    ⟨hε', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 hε'⟩
  have hπb : Function.Bijective π' :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).2 hπ', hπ'⟩
  have e1 := charpoly_eq_of_linearEquiv_conj (LinearEquiv.ofBijective ε' hεb) L' SU (fun x => by
    induction x using Submodule.Quotient.induction_on with
    | _ y => simp [L', ε', h2])
  have e2 := charpoly_eq_of_linearEquiv_conj (LinearEquiv.ofBijective π' hπb) L' AW (fun x => by
    induction x using Submodule.Quotient.induction_on with
    | _ y => simp [L', π', h1])
  rw [e1, e2]

end G
end PadicSections
