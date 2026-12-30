import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.NilpotentBilinearMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_bilinear_nilpotent_part_atEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) {T : Module.End ℂ_[p] (c.F → ℂ_[p])}
    (hB : Bas p c.ρ T ⊤) (hS : IsSurfaceGroupQuotient p c.ρ ⊤ c.g (taAtEveryPrime c) (tbAtEveryPrime c)) (hC : QuadraticFunctionsCyclicIdentityAtEveryPrime c T) :
    ∃ N : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1,
      (∀ (n : ℕ) (φ κ : Fin n → (⊤ : Subgroup c.F) → ℂ_[p]) (hφ : ∀ i, φ i ∈ WeightHomSpan p c.ρ ⊤ 0)
        (hκ : ∀ i, κ i ∈ WeightHomSpan p c.ρ ⊤ 1) (f : c.F → ℂ_[p]), HasBilinearPart p ⊤ φ κ f →
        ∀ v : (⊤ : Subgroup c.F), NN p T f v = ∑ i, (N ⟨φ i, hφ i⟩ ⟨κ i, hκ i⟩).1 v) ∧
      ∀ (φ : WeightHomSpan p c.ρ ⊤ 0) (κ : WeightHomSpan p c.ρ ⊤ 1), om p (taAtEveryPrime c) (tbAtEveryPrime c) φ (N φ κ) = 0 := by
  obtain ⟨N, hN⟩ := exists_bilinear_nilpotent_eq_sum hB hC.1 hC.2.1
  refine ⟨N, hN, fun φ κ => ?_⟩
  have hφ := (hB.sub 0).2 _ φ.2
  obtain ⟨f2, hf2⟩ := hC.2.1 1 ![φ] ![κ] fun i => by simpa using ⟨hφ, (hB.sub 1).2 _ κ.2⟩
  obtain ⟨f, hf, -, e, hT⟩ := hB.mul 0 0 φ φ.2 φ φ.2
  have hb : HasBilinearPart p ⊤ ![φ.1] ![φ.1] ((2⁻¹ : ℂ_[p]) • f) := by
    refine ⟨(polynomialsOfDegreeLt p ⊤ 3).smul_mem _ hf, ?_, fun u v => ?_⟩
    · have := e 1
      rw [ad_hom1 hφ] at this
      simpa using this
    · have := e (u * v)
      rw [ad_hom hφ, Subgroup.coe_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul, this, e u, e v, Fin.sum_univ_one, Matrix.cons_val_fin_one]
      ring
  have h := hC.2.2 φ φ.2 φ φ.2 κ κ.2 _ f2 hb hf2
  obtain ⟨n0, h0, -, e2⟩ := sub_one_apply_eq_weightZero_add_nilpotent hB hC.1 (by simpa using φ.2) (by simpa using κ.2) hf2
  have e3 : (fun v : (⊤ : Subgroup c.F) => T f2 v - f2 v) = n0 + (N φ κ).1 := funext fun v => by
    rw [e2, hN 1 ![φ] ![κ] (by simpa using φ.2) (by simpa using κ.2) f2 hf2 v]
    simp
  have e4 : (fun v : (⊤ : Subgroup c.F) => T ((2⁻¹ : ℂ_[p]) • f) v) = 0 := funext fun v => by simp [hT v]
  rw [e3, e4, ← intersectionFormBilin_apply, ← intersectionFormBilin_apply, map_add, map_zero, intersectionFormBilin_apply,
    (hS.iso 0 (Or.inl rfl)).1 φ φ.2 n0 h0] at h
  simpa [intersectionFormBilin_apply] using h

end

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
