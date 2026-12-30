import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.KoszulAlgebra.WeightCases
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements

namespace AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} {c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B} {T : Module.End ℂ_[p] (c.F → ℂ_[p])}

theorem fallingFactorialOperator_sub_adjoint_three_apply_atEveryPrime (hB : Bas p c.ρ T ⊤) (hS : IsSurfaceGroupQuotient p c.ρ ⊤ c.g (taAtEveryPrime c) (tbAtEveryPrime c)) (hC : QuadraticFunctionsCyclicIdentityAtEveryPrime c T)
    {w : (⊤ : Subgroup c.F) → ℂ_[p]} (hw : w ∈ WeightHomSpan p c.ρ ⊤ 1)
    (hN : ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f : c.F → ℂ_[p], HasBilinearPart p ⊤ ![φ] ![κ] f → ∀ v : (⊤ : Subgroup c.F),
      NN p T f v = om p (taAtEveryPrime c) (tbAtEveryPrime c) φ κ * w v - om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w * κ v)
    {l : (⊤ : Subgroup c.F) →₀ ℂ_[p]} (hl : ∀ φ, pv p l φ = -om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w)
    {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) {φ ψ : (⊤ : Subgroup c.F) → ℂ_[p]}
    (hφ : φ ∈ WeightHomSpan p c.ρ ⊤ a) (hψ : ψ ∈ WeightHomSpan p c.ρ ⊤ b) {f : c.F → ℂ_[p]} (hf : HasBilinearPart p ⊤ ![φ] ![ψ] f)
    (v : (⊤ : Subgroup c.F)) :
    PP (T - adjointDualOperator p (l.mapDomain Subtype.val)) 3 f v = -om p (taAtEveryPrime c) (tbAtEveryPrime c) φ ψ * w v := by
  have i0 := (hS.iso 0 (Or.inl rfl)).1
  have i1 := (hS.iso 1 (Or.inr rfl)).1
  have low : ∀ φ ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ κ ∈ WeightHomSpan p c.ρ ⊤ 1, ∀ f : c.F → ℂ_[p], HasBilinearPart p ⊤ ![φ] ![κ] f →
      ∃ n0 ∈ WeightHomSpan p c.ρ ⊤ 0, ∀ v : (⊤ : Subgroup c.F), T f v - f v =
        n0 v + (om p (taAtEveryPrime c) (tbAtEveryPrime c) φ κ * w v - om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w * κ v) := fun φ hφ κ hκ f hf => by
    obtain ⟨n0, h0, n1, h1, e⟩ := exists_weight_decomp_derivative_sub hB hC.1 0 1 hφ hκ hf
    have e' : ∀ v : (⊤ : Subgroup c.F), T f v - f v = n0 v + n1 v := fun v => by simpa using e v
    exact ⟨n0, h0, fun v => by rw [e' v, ← hN φ hφ κ hκ f hf v, nilpotentPart_eq_weightOne_part hB h0 h1 e' v]⟩
  have ad : ∀ u : (⊤ : Subgroup c.F), (T - adjointDualOperator p (l.mapDomain Subtype.val)) f u =
      T f u + om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w * ψ u - om p (taAtEveryPrime c) (tbAtEveryPrime c) ψ w * φ u := fun u => by
    have := adjointDualOperator_apply_of_hasBilinearPart hf l u
    simp only [Fin.sum_univ_one, Matrix.cons_val_fin_one, hl] at this
    simp only [LinearMap.sub_apply, Pi.sub_apply, this]
    ring
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · obtain ⟨n0, h0, n1, h1, e⟩ := exists_weight_decomp_derivative_sub hB hC.1 0 0 hφ hψ hf
    have e' : (fun v : (⊤ : Subgroup c.F) => T f v) = n0 + n1 := funext fun v => by simpa using e v
    have hm : n0 + om p (taAtEveryPrime c) (tbAtEveryPrime c) φ w • ψ - om p (taAtEveryPrime c) (tbAtEveryPrime c) ψ w • φ ∈ WeightHomSpan p c.ρ ⊤ 0 :=
      Submodule.sub_mem _ (Submodule.add_mem _ h0 (Submodule.smul_mem _ _ hψ)) (Submodule.smul_mem _ _ hφ)
    have z := ad_nondeg0 hB hS hm fun κ hκ => by
      obtain ⟨f2, b2⟩ := hC.2.1 1 ![ψ] ![κ] fun _ => by simpa using ⟨(hB.sub 0).2 _ hψ, (hB.sub 1).2 _ hκ⟩
      obtain ⟨m0, k0, e2⟩ := low ψ hψ κ hκ f2 b2
      have k := hC.2.2 φ hφ ψ hψ κ hκ f f2 hf b2
      rw [e', show (fun v : (⊤ : Subgroup c.F) => T f2 v - f2 v) =
        m0 + (om p (taAtEveryPrime c) (tbAtEveryPrime c) ψ κ • w - om p (taAtEveryPrime c) (tbAtEveryPrime c) ψ w • κ) from funext e2] at k
      have x := i0 φ hφ m0 k0
      have y := i1 n1 h1 κ hκ
      simp only [← intersectionFormBilin_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul] at k x y ⊢
      linear_combination k - x - y
    rw [pp_three_sub_adl_apply hB l 0 (Submodule.zero_mem _) h1 (fun u => by
      have x := congrFun z u
      have y := congrFun e' u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at x y ⊢
      rw [ad u]; linear_combination x + y) v, i0 φ hφ ψ hψ]
    simp only [Pi.zero_apply]; ring
  · obtain ⟨n0, h0, e⟩ := low φ hφ ψ hψ f hf
    rw [pp_three_sub_adl_apply hB l 1 h0 (Submodule.smul_mem _ (om p (taAtEveryPrime c) (tbAtEveryPrime c) φ ψ) hw) (fun u => by
      rw [ad u, i1 ψ hψ w hw, Pi.smul_apply, smul_eq_mul]; linear_combination e u) v, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨g, hg, -, e1, e2⟩ := hB.mul 1 0 φ hφ ψ hψ
    have hφ' := (hB.sub 1).2 _ hφ
    have hψ' := (hB.sub 0).2 _ hψ
    obtain ⟨n0, h0, e⟩ := low ψ hψ φ hφ (g - f) ⟨(polynomialFunctionSubmodule p ⊤ 3).sub_mem hg hf.1, by
      have := e1 1
      rw [ad_hom1 hφ'] at this
      simpa [hf.2.1] using this, fun u v => by
      have x := e1 (u * v)
      have y := hf.2.2 u v
      rw [ad_hom hφ', ad_hom hψ', Subgroup.coe_mul] at x
      simp only [Pi.sub_apply, e1, Fin.sum_univ_one, Matrix.cons_val_fin_one] at y ⊢
      linear_combination x - y⟩
    rw [pp_three_sub_adl_apply hB l 1 (Submodule.neg_mem _ h0) (Submodule.smul_mem _ (om p (taAtEveryPrime c) (tbAtEveryPrime c) φ ψ) hw) (fun u => by
      have x := e u
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, e1, e2, intersectionForm_antisymm ψ φ] at x
      rw [ad u, i1 φ hφ w hw, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      push_cast at x
      linear_combination -x) v, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨n0, h0, n1, h1, e⟩ := exists_weight_decomp_derivative_sub hB hC.1 1 1 hφ hψ hf
    rw [pp_three_sub_adl_apply hB l 2 h0 h1 (fun u => by
      have x := e u
      push_cast at x
      rw [ad u, i1 φ hφ w hw, i1 ψ hψ w hw]; linear_combination x) v, i1 φ hφ ψ hψ]
    ring

end

end AbsoluteGrothendieck.InnerNilpotentPart.KoszulAlgebra
