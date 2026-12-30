import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.Statements
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFieldHeight.PolarDegree

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω]

theorem isPolarDegree_thetaCharacter_mul (hC0 : C0) (hS0c : S0c) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F : IntermediateField k Ω) (y : T.M)
    {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω} (hψ : IsBasePointFreeFamily k T n A ψ) (l : T.M) (hl : l ∈ T.Λ)
    (hlF : T.IsFixedOverSubfield (k0 K k Ω) l) {d : ℤ} (hd : IsPolarDegree F T y ψ d) :
    IsBasePointFreeFamily k T n (A + l) (fun j X => T.χx l X * ψ j X) ∧
      IsPolarDegree F T y (fun j X => T.χx l X * ψ j X) d := by
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (hC0 p K k Ω hp hU).1
  have hS := hS0c p K k Ω hp hU h T hT (k0 K k Ω) hCl
  have hne : ∀ X, T.χx l X ≠ 0 := by
    intro X
    have := thetaMultiplier_pow_mul_thetaCharacter_ne_zero T 0 l X hl
    simpa using this
  refine ⟨⟨hψ.1, fun σ hσ => by rw [smul_add, hψ.2.1 σ hσ, hlF σ hσ], fun j => ?_, fun X => ?_⟩, ?_⟩
  · exact (hS.1 n A A (ψ j) hψ.1 hψ.2.1 hψ.2.1 (hψ.2.2.1 j)).2.1 l hl hlF
  · obtain ⟨j, hj⟩ := hψ.2.2.2 X
    exact ⟨j, mul_ne_zero (hne X) hj⟩
  · obtain ⟨c, a, D, ha, hD, rfl⟩ := hd
    exact ⟨T.χx l y * c, a, D, fun j => by simp only [ha]; ring, hD, rfl⟩

theorem isPolarDegree_relfinrank_mul (hC0 : C0) (hS0a : S0a) (hPj : PolarDivisorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (F E : IntermediateField k Ω) (hFE : F ≤ E)
    (hF : IsFunField k F) (hE : IsFunField k E) (y : T.M)
    {n N : ℕ} {A : T.M} {ψ : Fin N → T.M → Ω} (hψ : IsBasePointFreeFamily k T n A ψ) {d : ℤ}
    (hd : IsPolarDegree F T y ψ d) :
    IsPolarDegree E T y ψ ((IntermediateField.relfinrank F E : ℤ) * d) := by
  obtain ⟨c, a, D, ha, hD, rfl⟩ := hd
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  have ha0 : a ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hψ.2.2.2 y
    exact hi (by rw [ha, h0]; simp)
  obtain ⟨Da, ⟨hDa, hu⟩, -, -, -, -, hup⟩ := hPj k Ω F E hFE (Fin N) a hF hE ha0
  have hDD : Da = D := (hu D hD).symm
  set a' : Fin N → E := fun i => IntermediateField.inclusion hFE (a i) with ha'
  have ha'0 : a' ≠ 0 := by
    intro h0; apply ha0; funext i
    have := congrFun h0 i
    apply Subtype.ext
    have h2 := congrArg (fun z : E => (z : Ω)) this
    simpa [ha'] using h2
  obtain ⟨D', ⟨hD', -⟩, -⟩ := hPj k Ω E E le_rfl (Fin N) a' hE hE ha'0
  refine ⟨c, a', D', fun j => by rw [ha j]; rfl, hD', ?_⟩
  rw [hup D' hD', hDD]

end PadicSections.G.ZarhinThetaJacobians
