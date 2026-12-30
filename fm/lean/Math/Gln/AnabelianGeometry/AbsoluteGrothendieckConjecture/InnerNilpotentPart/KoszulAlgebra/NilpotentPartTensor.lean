import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.QuadraticFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.AlternatingFormMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.NilpotentBilinearMap

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.Base p} {c : ClosedSurfaceGroupGalois.L0.Cap p B} {T : Module.End ℂ_[p] (c.F → ℂ_[p])}

theorem exists_nilpotentPart_eq_intersectionForm (hB : Bas p c.ρ T ⊤) (hS : IsSurfaceGroupQuotient p c.ρ ⊤ c.g (ta c) (tb c)) (hC : QuadraticFunctionsCyclicIdentity c T) (hg : 2 ≤ c.g)
    (hL : OrthogonalWeightOneEigen p c.ρ T) : ∃ w ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f : c.F → ℂ_[p],
      HasBilinearPart p ⊤ ![φ] ![κ] f → ∀ v : (⊤ : Subgroup c.F),
        NN p T f v = om p (ta c) (tb c) φ κ * w v - om p (ta c) (tb c) φ w * κ v := by
  have := (hB.sub 0).1
  have := (hB.sub 1).1
  obtain ⟨N, hN, alt⟩ := TwistedClasses.exists_bilinear_nilpotent_part c hB hS hC
  have hN1 : ∀ (φ : WeightHomSpan p c.ρ ⊤ 0) (κ : WeightHomSpan p c.ρ ⊤ 1) (f : c.F → ℂ_[p]), HasBilinearPart p ⊤ ![φ.1] ![κ.1] f →
      ∀ v : (⊤ : Subgroup c.F), NN p T f v = (N φ κ).1 v := fun φ κ f hf v => by
    have := hN 1 ![φ.1] ![κ.1] (by simp) (by simp) f hf v
    rw [Fin.sum_univ_one] at this
    exact this
  let o : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] ℂ_[p] :=
    (intersectionFormBilin (ta c) (tb c)).compl₁₂ (WeightHomSpan p c.ρ ⊤ 0).subtype (WeightHomSpan p c.ρ ⊤ 1).subtype
  have oa : ∀ φ κ, o φ κ = om p (ta c) (tb c) φ.1 κ.1 := fun _ _ => rfl
  let t : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] ℂ_[p] :=
    LinearMap.mk₂ ℂ_[p] (fun φ ψ => (o ψ).comp (N φ)) (fun a b c => by rw [map_add, LinearMap.comp_add])
      (fun a b c => by rw [map_smul, LinearMap.comp_smul]) (fun a b c => by rw [map_add, LinearMap.add_comp])
      (fun a b c => by rw [map_smul, LinearMap.smul_comp])
  have tap : ∀ φ ψ κ, t φ ψ κ = o ψ (N φ κ) := fun _ _ _ => rfl
  obtain ⟨w, hw⟩ := exists_alternating_eq_wedge hg (hS.iso 0 (Or.inl rfl)).2 (hS.iso 1 (Or.inr rfl)).2 o
    ((injective_iff_map_eq_zero o).2 fun φ h0 => Subtype.ext (ad_nondeg0 hB hS φ.2 fun κ hκ => by
      rw [← oa φ ⟨κ, hκ⟩, h0]; rfl)) t (fun φ κ => alt φ κ) (fun φ ψ κ a b => by
      obtain ⟨f, hf, kf, -⟩ := hS.int 1 ![φ.1] ![κ.1] (fun i => by
        simpa using ⟨(hB.sub 0).2 _ φ.2, (hB.sub 1).2 _ κ.2⟩) (by rw [Fin.sum_univ_one]; exact a)
      obtain ⟨s, hs⟩ := hL _ φ.2 _ κ.2 f hf kf
      have : N φ κ = s • κ := Subtype.ext (funext fun v => (hN1 φ κ f hf v).symm.trans (hs v))
      rw [tap, this, map_smul, b, smul_zero])
  refine ⟨w, w.2, fun φ hφ κ hκ f hf v => ?_⟩
  let d : WeightHomSpan p c.ρ ⊤ 1 := N ⟨φ, hφ⟩ ⟨κ, hκ⟩ - (o ⟨φ, hφ⟩ ⟨κ, hκ⟩ • w - o ⟨φ, hφ⟩ w • ⟨κ, hκ⟩)
  have hd : d.1 = 0 := ad_nondeg1 hB hS d.2 fun ψ hψ => by
    rw [← oa ⟨ψ, hψ⟩ d]
    simp only [d, map_sub, map_smul, smul_eq_mul, ← tap, hw, sub_self]
  rw [hN1 ⟨φ, hφ⟩ ⟨κ, hκ⟩ f hf v]
  exact sub_eq_zero.1 (congrFun hd v)

open Classical in
theorem exists_finsuppEval_eq_neg_intersectionForm {G : Type} {g : ℕ} (α β : Fin g → G) (w : G → ℂ_[p]) :
    ∃ l : G →₀ ℂ_[p], ∀ φ : G → ℂ_[p], pv p l φ = -∑ i, (φ (α i) * w (β i) - φ (β i) * w (α i)) := by
  refine ⟨∑ i, (Finsupp.single (α i) (-w (β i)) + Finsupp.single (β i) (w (α i))), fun φ => ?_⟩
  have : ∀ l : G →₀ ℂ_[p], pv p l φ = Finsupp.linearCombination ℂ_[p] φ l := fun l => rfl
  rw [this, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, Finsupp.linearCombination_single, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
