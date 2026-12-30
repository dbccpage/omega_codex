import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.RationalFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.B

theorem height_eq_zero_of_constant_point (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hS0a : S0a) (hS0b : S0b) (hC0 : C0) {p : ℕ}
    {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (τ : Ω) (hτ : Transcendental k τ) (Y : T.M) (hY : T.IsFixedOverSubfield (k0 K k Ω) Y) :
    PadicSections.G.ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ Y ∧ PadicSections.G.ZarhinThetaJacobians.ht k T τ Y = 0 := by
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := baseConstantField_closed hU
  obtain ⟨_, hCL, _, _⟩ := hC0 p K k Ω hp hU
  obtain ⟨_, hfix⟩ := hCL (k0 K k Ω) hL
  have hflY : T.fl Y ≤ k0 K k Ω := PadicSections.G.FixedIntegerCombinations.pointField_le_of_isRationalPoint T _ hfix hT.o5f hY
  have hk : IsAlgClosed k := hU.2.1.isAlgClosed
  set E := IntermediateField.adjoin k {τ} with hE
  have hk0E : ∀ a ∈ k0 K k Ω, a ∈ E := by
    intro a ha
    obtain ⟨c, rfl⟩ := ha
    exact IntermediateField.algebraMap_mem E c
  have hOv : PadicSections.G.ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ Y := by
    intro a ha
    have haE := hk0E a (hflY ha)
    have : a = algebraMap E Ω ⟨a, haE⟩ := rfl
    rw [this]; exact isAlgebraic_algebraMap _
  refine ⟨hOv, ?_⟩
  have hIs := (hHt p K k Ω hp hU h T hT τ hτ Y Y hOv hOv).1
  obtain ⟨N, ψ, hBf⟩ := exists_bf_degree_two hS0a hp hU T hT
  obtain ⟨_, hA0, hψS, hbpf⟩ := hBf
  obtain ⟨j0, hj0⟩ := hbpf Y
  set c := ψ j0 Y with hc
  have hrat : ∀ j, ψ j Y / c ∈ k0 K k Ω := by
    intro j
    have hR := (hS0b p K k Ω hp hU h T hT (k0 K k Ω) hL 2 0 (ψ j) le_rfl hA0 (hψS j)).2.2.2
      (ψ j0) (hψS j0)
    have := (hR.1 Y hj0).1
    rw [sup_eq_left.2 hflY] at this
    simpa using this
  choose r hr using hrat
  let a : Fin N → E := fun j => algebraMap k E (r j)
  have ha : ∀ j, ((a j : E) : Ω) = ψ j Y / c := fun j => hr j
  have hψ : ∀ j, ψ j Y = c * ((a j : E) : Ω) := by
    intro j; rw [ha j]; field_simp
  have hPD : PadicSections.G.ZarhinThetaJacobians.IsPolarDivisorOfFamily E a 0 := by
    intro V t _
    refine ⟨fun j => ?_, j0, ?_⟩
    · simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
      exact (V.1.valuation_le_one_iff _).2 (V.2.1 (r j))
    · simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
      have : a j0 = 1 := by
        apply Subtype.ext
        rw [ha j0, ← hc, div_self hj0]; rfl
      rw [this, map_one]
  have key := hIs E (isFunField_adjoin_transcendental τ hτ) (IntermediateField.mem_adjoin_simple_self k τ)
    (fun b hb => hk0E b (hflY hb)) 2 0 N ψ c a 0 ⟨le_rfl, hA0, hψS, hbpf⟩ hψ hPD
  rw [IntermediateField.relfinrank_self] at key
  simp [HDiv.deg] at key
  exact key

end PadicSections.G.Mv
