import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PthRootIsomorphism
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PlacesAndDivisors

noncomputable section

open Classical

namespace PadicSections.G.ModelMapTransport

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.DivisorTransportEquiv PadicSections.G.FrobeniusTwistPthRootIsomorphism

variable {k Ω Fk Fk₁ : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Fk] [Field Fk₁]
  [Algebra k Fk] [Algebra k Fk₁] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Fk p] [PerfectRing k p]
  (E : Fk₁ ≃+* Fk) (hE : ∀ c, E (algebraMap k Fk₁ c) = algebraMap k Fk (frobeniusEquiv k p c))

def frobeniusToTwistedAlgHom : Fk →ₐ[k] Fk₁ where
  toRingHom := E.symm.toRingHom.comp (frobenius Fk p)
  commutes' c := by
    change E.symm (frobenius Fk p (algebraMap k Fk c)) = algebraMap k Fk₁ c
    rw [frobenius_def, ← map_pow, RingEquiv.symm_apply_eq, hE, frobeniusEquiv_apply, frobenius_def]

theorem aF_apply_eq_symm_pow (x : Fk) : frobeniusToTwistedAlgHom p E hE x = E.symm (x ^ p) := by
  change E.symm (frobenius Fk p x) = _; rw [frobenius_def]

include hE in
theorem model_map (hEx2 : CurveMapExistence) (hTwA : FrobeniusTwistComposition₂) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) [CharP Ω p] [PerfectRing Ω p]
    (M : CurveModelData k Ω Fk) (M₁ : CurveModelData k Ω Fk₁) (hM : M.ok) (hM₁ : M₁.ok) [CharP M₁.C.F p] :
    ∃ Θ : M.C.F ≃+* M₁.C.F, (∀ ω, Θ (algebraMap Ω M.C.F ω) =
        algebraMap Ω M₁.C.F ((frobeniusEquiv Ω p).symm ω)) ∧
      ∀ x, Θ (M.j x) = M₁.j (E.symm x) := by
  obtain ⟨hF, hC, hL⟩ := hM
  obtain ⟨hF₁, hC₁, hL₁⟩ := hM₁
  obtain ⟨J, hJ, -⟩ := hEx2 p k Ω hp hU M.C M₁.C hC.1 hC₁.1 M.C.g M₁.C.g Fk Fk₁ hF hF₁
    M.j M.e M₁.j M₁.e hL hL₁ (frobeniusToTwistedAlgHom p E hE)
  have hJj : (J : M.C.F →+* M₁.C.F).comp M.j = M₁.j.comp (frobeniusToTwistedAlgHom p E hE : Fk →+* Fk₁) := (hJ J).2 rfl
  have hT := hTwA.1 p k Ω hp hU M.C M₁.C hC.1 hC₁.1 Fk Fk₁ hF hF₁ M.j M.e M₁.j M₁.e hL hL₁
    E.symm (frobeniusToTwistedAlgHom p E hE) (aF_apply_eq_symm_pow p E hE) J hJj
  have hJ' : ∀ x : M₁.C.F, x ∈ (J : M.C.F →+* M₁.C.F).range ↔ ∃ y : M₁.C.F, x = y ^ p ^ 1 := by
    intro x; rw [← hT.2 x]; simp [AlgHom.mem_range, RingHom.mem_range]
  refine ⟨PthRootRingEquiv p J hJ', Th_alg p J hJ', fun x => ?_⟩
  rw [Th_apply]
  apply th_eq
  have := congrArg (fun f => f x) hJj
  simp only [RingHom.coe_comp, Function.comp_apply] at this
  rw [← map_pow]
  refine Eq.trans ?_ this.symm
  congr 1
  rw [show ((frobeniusToTwistedAlgHom p E hE : Fk →+* Fk₁) x) = frobeniusToTwistedAlgHom p E hE x from rfl, aF_apply_eq_symm_pow, map_pow]

end PadicSections.G.ModelMapTransport
